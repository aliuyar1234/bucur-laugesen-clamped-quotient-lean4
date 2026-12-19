module

public import Dipole.Comparison
public import Dipole.Directions
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Return from normalized energies to the actual clamped infima. We work
with zero extensions, so the norms can be taken over all of Euclidean space. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Set Metric InnerProductSpace Laplacian
open scoped ContDiff

def IsTest (U : Set E) (u : E → ℝ) : Prop :=
  Smooth u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧ u ≠ 0

def quotient (p q : ℝ) (u : E → ℝ) : ℝ :=
  lpNorm (Δ u) (ENNReal.ofReal q) volume / lpNorm u (ENNReal.ofReal p) volume

/-- Clamped quotient for finite real exponents, on the test space of Lemma 6. -/
def Γ (p q : ℝ) (U : Set E) : ℝ :=
  sInf {r | ∃ u, IsTest U u ∧ quotient p q u = r}

variable {U : Set E} {u : E → ℝ} {p q t : ℝ}

lemma Γ_le (hu : IsTest U u) : Γ p q U ≤ quotient p q u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact div_nonneg lpNorm_nonneg lpNorm_nonneg

lemma le_Γ_ball {r : ℝ} (h : ∀ v, IsTest (ball 0 1) v → r ≤ quotient p q v) :
    r ≤ Γ p q (ball 0 1) := by
  refine le_csInf ?_ (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)
  let v (x : E) := expNegInvGlue (1/4 - ‖x‖^2)
  have hs : tsupport v ⊆ closedBall 0 (1/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! hn
    exact hx (expNegInvGlue.zero_of_nonpos (by nlinarith))
  refine ⟨_, v, ⟨expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ)),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (closedBall_subset_ball (by norm_num)), ?_⟩, rfl⟩
  intro he
  exact (expNegInvGlue.pos_of_pos (show (0:ℝ) < 1/4 - ‖(0:E)‖^2 by norm_num)).ne'
    (congrFun he 0)

private lemma lp_pos (hp : 0 < p) (hu : IsTest U u) : 0 < lpNorm u (ENNReal.ofReal p) volume := by
  refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm ?_)
  rw [Ne, lpNorm_eq_zero (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1)
    (ENNReal.ofReal_pos.mpr hp).ne', Continuous.ae_eq_iff_eq _ hu.1.continuous continuous_zero]
  exact hu.2.2.2

lemma quotient_one (hu : Smooth u) :
    quotient p 1 u = massLap u / lpNorm u (ENNReal.ofReal p) volume := by
  rw [quotient, ENNReal.ofReal_one,
    lpNorm_one_eq_integral_norm (smooth_lap hu).continuous.aestronglyMeasurable]
  simp only [massLap, Real.norm_eq_abs]

private lemma quot_pos (hp : 0 < p) (hu : IsTest U u) : 0 < quotient p 1 u := by
  rw [quotient_one hu.1]
  exact div_pos (massLap_pos hu.1 hu.2.1 hu.2.2.2) (lp_pos hp hu)

private lemma convert_score (hp : 0 < p) (hk : 0 < K p) (hu : IsTest U u) :
    (K p * chargedScore p u)^p⁻¹ = 8*π / quotient p 1 u := by
  have hm := massLap_pos hu.1 hu.2.1 hu.2.2.2
  rw [chargedScore, score, ← mul_div_assoc, mul_inv_cancel_left₀ hk.ne', quotient_one hu.1,
    Real.div_rpow (integral_nonneg (fun x => by positivity)) (by positivity),
    Real.rpow_rpow_inv (by positivity) hp.ne',
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hu.1.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs, div_div_eq_mul_div, mul_comm]

theorem ball_score (ht : Small t) (hp : p = 3-t^3) (hu : IsTest (ball 0 1) u) :
    chargedScore p u ≤ upper t := by
  have hm := massLap_pos hu.1 hu.2.1 hu.2.2.2
  let c := (massLap u / (8*π))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hs : tsupport (c • u) ⊆ ball 0 1 :=
    (tsupport_smul_subset_right (fun _ => c) u).trans hu.2.2.1
  have hd : Δ (c • u) = c • Δ u := funext fun _ =>
    laplacian_smul c (hu.1.of_le (by simp)).contDiffAt
  have hn : massLap (c • u) = 8*π := by
    simp only [massLap, hd, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, integral_const_mul]
    change c * massLap u = _
    unfold c
    field_simp
  refine le_trans (le_of_eq ?_) (ball_normalized ht hp (hu.1.const_smul c) hs hn)
  simp only [chargedScore, score, smul_eq_mul, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _), integral_const_mul]
  unfold c
  rw [Real.inv_rpow (by positivity)]
  ring

/-- A single smooth test beats the ball infimum, without assuming its attainment. -/
theorem strict_test (ht : Small t) (hp : p = 3-t^3) :
    ∃ u, IsTest Ω u ∧ quotient p 1 u < Γ p 1 (ball 0 1) := by
  obtain ⟨u,hu,hc,hs,hn,h⟩ := competitor ht hp
  have htest : IsTest Ω u := ⟨hu,hc,hs,hn⟩
  obtain ⟨h5,h3⟩ := ht.exponents hp
  have hp₀ : 0 < p := by linarith
  have hk := K_pos h5 h3
  have hpos : 0 < upper t := by linarith only [ht.low_score, ht.sq]
  have htgt : 0 < (K p * upper t)^p⁻¹ := by positivity
  refine ⟨u, htest, lt_of_lt_of_le (b := 8*π / (K p * upper t)^p⁻¹) ?_ (le_Γ_ball ?_)⟩
  · have g := Real.rpow_lt_rpow (mul_pos hk hpos).le
      (mul_lt_mul_of_pos_left (ht.gap.trans_le h) hk) (inv_pos.mpr hp₀)
    rwa [convert_score hp₀ hk htest, lt_div_comm₀ htgt (quot_pos hp₀ htest)] at g
  · intro v hv
    rw [div_le_comm₀ htgt (quot_pos hp₀ hv), ← convert_score hp₀ hk hv]
    have nn : 0 ≤ chargedScore p v := by
      have hm := massLap_pos hv.1 hv.2.1 hv.2.2.2
      unfold chargedScore score
      exact div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))
        (by positivity)
    exact Real.rpow_le_rpow (mul_nonneg hk.le nn)
      (mul_le_mul_of_nonneg_left (ball_score ht hp hv) hk.le) (by positivity)

theorem counterexample (hp : 3-1/10^300 ≤ p) (hp' : p < 3) :
    1 ≤ p ∧ 1 < 1/p + 2/3 ∧ Γ p 1 Ω < Γ p 1 (ball 0 1) := by
  obtain ⟨t,ht,he⟩ := parameter hp hp'
  obtain ⟨u,hu,h⟩ := strict_test ht he
  exact ⟨(admissible ht he).1, (admissible ht he).2, (Γ_le hu).trans_lt h⟩

end Dipole.Newton
