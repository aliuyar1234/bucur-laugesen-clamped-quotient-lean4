module

public import Dipole.Ellipsoid
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth convex truncation with slope in [0,1] and the resulting test. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Set Real Filter
open scoped ContDiff RealInnerProductSpace Topology

def cut (x : ℝ) := x * expNegInvGlue x
def φ (s x : ℝ) := s * cut (x/s)

variable {x s d : ℝ}

lemma cut_smooth : ContDiff ℝ ∞ cut := contDiff_id.mul expNegInvGlue.contDiff

private lemma cut_d (x : ℝ) : deriv cut x = (1+x⁻¹)*expNegInvGlue x := by
  have h : HasDerivAt expNegInvGlue ((x⁻¹)^2*expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have h' := ((hasDerivAt_id' x).mul h).deriv
  change deriv ((fun x => x) * expNegInvGlue) x = _
  rw [h']
  by_cases he : x = 0
  · simp [he]
  field_simp

private lemma cut_dd (x : ℝ) : deriv (deriv cut) x = (x⁻¹)^3*expNegInvGlue x := by
  rw [funext cut_d]
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 + Polynomial.X) x
  simpa [pow_succ, mul_assoc] using h.deriv

lemma φ_smooth (s : ℝ) : ContDiff ℝ ∞ (φ s) :=
  contDiff_const.mul (cut_smooth.comp (contDiff_id.div_const _))

lemma φ_zero (hs : 0 < s) (hx : x ≤ 0) : φ s x = 0 := by
  simp [φ, cut, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hs.le)]

lemma φ_nn (hs : 0 < s) (x : ℝ) : 0 ≤ φ s x := by
  rcases le_total x 0 with h | h
  · rw [φ_zero hs h]
  · exact mul_nonneg hs.le (mul_nonneg (by positivity) (expNegInvGlue.nonneg _))

lemma φ_lower (hs : 0 < s) (x : ℝ) : x-s ≤ φ s x := by
  rcases le_or_gt x 0 with h | h
  · rw [φ_zero hs h]; linarith
  have hx : 0 < x/s := div_pos h hs
  simp only [φ, cut, expNegInvGlue, ite_eq_right hx.not_ge, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x/s)⁻¹)) h.le)
  field_simp
  ring

private lemma φ_d (hs : 0 < s) (x : ℝ) : deriv (φ s) x = deriv cut (x/s) := by
  have h := ((cut_smooth.differentiable (by simp) _).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const s)).const_mul s
  convert h.deriv using 1
  · rfl
  field_simp

lemma φ_slope (hs : 0 < s) (x : ℝ) : 0 ≤ deriv (φ s) x ∧ deriv (φ s) x ≤ 1 := by
  rw [φ_d hs, cut_d]
  rcases le_or_gt (x/s) 0 with hx | hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  simp only [expNegInvGlue, ite_eq_right hx.not_ge, Real.exp_neg, ← div_eq_mul_inv]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), one_mul, add_comm]
  exact Real.add_one_le_exp _

lemma φ_convex (hs : 0 < s) (x : ℝ) : 0 ≤ deriv (deriv (φ s)) x := by
  rw [funext (φ_d hs)]
  have h := contDiff_infty_iff_deriv.mp cut_smooth
  have ha := ((h.2.differentiable (by simp) _).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const s)).deriv
  change 0 ≤ deriv (deriv cut ∘ fun y => y/s) x
  rw [ha, cut_dd]
  rcases le_or_gt (x/s) 0 with hx | hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  · exact mul_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _)) (by positivity)

def raw (s d : ℝ) (x : E) := d*height x * φ s (level s d x)
def test (s d : ℝ) (x : E) := if ‖x‖ < 101/100 then raw s d x else 0

lemma raw_smooth (hs : 0 < s) (d : ℝ) : Smooth (raw s d) :=
  (contDiff_const.mul height_smooth).mul ((φ_smooth s).comp (level_smooth hs d))

lemma test_support (hs : 0 < s) (hd : Gap d) : tsupport (test s d) ⊆ Ω := by
  intro x hx
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  by_cases hr : ‖x‖ ≤ 101/100
  · filter_upwards [((level_smooth hs d).continuous.continuousAt (x := x)).eventually_lt
      continuousAt_const (level_neg hd s hn hr)] with y hy
    simp [test, raw, φ_zero hs (le_of_lt hy)]
  · filter_upwards [continuousAt_const.eventually_lt (continuousAt_id.norm : ContinuousAt (‖·‖) x)
      (lt_of_not_ge hr)] with y hy
    exact ite_eq_right (not_lt.mpr hy.le)

lemma test_compact (hs : 0 < s) (hd : Gap d) : HasCompactSupport (test s d) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
    (((test_support hs hd).trans Ω_sub).trans ball_subset_closedBall)

lemma test_eq {x : E} (h : ‖x‖ < 101/100) (s d : ℝ) : test s d =ᶠ[𝓝 x] raw s d := by
  filter_upwards [continuousAt_id.norm.eventually_lt continuousAt_const h] with y hy
  exact ite_eq_left hy

theorem test_smooth (hs : 0 < s) (hd : Gap d) : Smooth (test s d) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (test s d)
  · have h := Ω_sub (test_support hs hd hx)
    rw [mem_ball, dist_zero_right] at h
    exact (raw_smooth hs d).contDiffAt.congr_of_eventuallyEq (test_eq h _ _)
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

end Dipole.Newton
