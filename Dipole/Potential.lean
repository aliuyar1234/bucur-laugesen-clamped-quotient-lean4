module

public import Dipole.Kernel
public import Mathlib.MeasureTheory.Integral.Prod

/-! The Newtonian potential representation implies the dual identity of §4.
Continuity is from Hölder and the whole-space dipole integral. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set

def score (p : ℝ) (u : E → ℝ) := (K p)⁻¹ * ∫ x, |u x| ^ p

variable {p t : ℝ} {w u : E → ℝ}

private lemma compact {f : E → ℝ} (hw : ∀ x, 1 ≤ ‖x‖ → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (hw x h.le)

private lemma potential_bounds (hw : Continuous w) (supp : ∀ x, 1 ≤ ‖x‖ → w x = 0) :
    ∃ C : ℝ, ∀ a : E, ‖a‖ ≤ 1 → Integrable (fun x => w x*N a x) ∧
      (∫ x, ‖w x*N a x‖) ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn hw.continuousOn
  have pos : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨B * (4*π*3^(3-(1:ℝ))/(3-1)), fun a ha => ?_⟩
  have h := local_power ha (by norm_num : (1:ℝ) < 3)
  simp only [rpow_one] at h
  have hi := ((integrable_indicator_iff measurableSet_ball).2 h.1).const_mul B
  have maj (x : E) : ‖w x*N a x‖ ≤ B * (ball 0 2).indicator (N a) x := by
    by_cases hx : x ∈ ball (0:E) 2
    · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (nonneg a x)]
      exact mul_le_mul_of_nonneg_right (hB x (ball_subset_closedBall hx)) (nonneg a x)
    · rw [indicator_of_notMem hx]
      simp only [mem_ball, dist_zero_right, not_lt] at hx
      simp [supp x (by linarith)]
  have int : Integrable (fun x => w x*N a x) := hi.mono'
    (by unfold N; fun_prop) (ae_of_all _ maj)
  refine ⟨int, (integral_mono int.norm hi maj).trans ?_⟩
  rw [integral_const_mul, integral_indicator measurableSet_ball]
  exact mul_le_mul_of_nonneg_left h.2 pos

variable {S : Type*} [MetricSpace S] {y : S → E}

def potential (y : S → E) (w : E → ℝ) (i : S) := ∫ x, w x * N (y i) x

private lemma continuous_potential (iso : Isometry y) (hB : ∀ i, ‖y i‖ ≤ 1)
    (hw : Continuous w) (supp : ∀ x, 1 ≤ ‖x‖ → w x = 0) (hp : 2 < p) (hp' : p < 3) :
    Continuous (potential y w) := by
  obtain ⟨_, h⟩ := potential_bounds hw supp
  have hp0 : 0 < p := by linarith
  let q := Real.conjExponent p
  let W := (∫ x, ‖w x‖ ^ q) ^ (1/q)
  have conj : p.HolderConjugate q := HolderConjugate.conjExponent (by linarith)
  have hq : MemLp w (ENNReal.ofReal q) := hw.memLp_of_hasCompactSupport (compact supp)
  let g (r : ℝ) := (K p * r ^ (3-p)) ^ (1/p) * W
  have h0 : g 0 = 0 := by
    simp only [g, zero_rpow (by linarith : 3-p ≠ 0), mul_zero,
      zero_rpow (one_div_pos.mpr hp0).ne', zero_mul]
  have hc : Continuous g := by
    have hi : Continuous (fun r : ℝ => K p * r ^ (3-p)) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))
    exact (hi.rpow_const (fun _ => Or.inr (by positivity))).mul continuous_const
  rw [continuous_iff_continuousAt]
  intro i
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun j hj => ?_⟩
  have small := hδ' (x := dist j i) (by simpa using hj)
  rw [h0, dist_zero_right] at small
  let f := Z N (y j) (y i)
  have mf : AEStronglyMeasurable f volume := by unfold f Z N; fun_prop
  have lp : MemLp f (ENNReal.ofReal p) := by
    rw [← integrable_norm_rpow_iff mf (by simp [hp0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simpa only [Real.norm_eq_abs] using! energy_int (hB j) (hB i) hp hp'
  have hold := integral_mul_norm_le_Lp_mul_Lq conj lp hq
  have eq : (∫ x, ‖f x‖ ^ p) = K p * dist j i ^ (3-p) := by
    simp only [Real.norm_eq_abs]
    rw [← iso.dist_eq]
    exact scaling (y j) (y i) hp hp'
  rw [eq] at hold
  rw [dist_eq_norm_sub, potential, potential, ← integral_sub (h _ (hB j)).1 (h _ (hB i)).1]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have fac (x : E) : ‖w x * N (y j) x - w x * N (y i) x‖ = ‖f x‖ * ‖w x‖ := by
    rw [← mul_sub, norm_mul, mul_comm]; rfl
  simp_rw [fac]
  exact hold.trans_lt ((Real.le_norm_self _).trans_lt small)

variable [MeasurableSpace S] [BorelSpace S] [CompactSpace S]

private lemma swap (μ : Measure S) [IsProbabilityMeasure μ] (iso : Isometry y)
    (hB : ∀ i, ‖y i‖ ≤ 1) (hw : Continuous w) (supp : ∀ x, 1 ≤ ‖x‖ → w x = 0) :
    Integrable (fun x => w x * ∫ i, N (y i) x ∂μ) ∧
    (∫ i, potential y w i ∂μ) = ∫ x, w x * ∫ i, N (y i) x ∂μ := by
  obtain ⟨C, hC⟩ := potential_bounds hw supp
  let f (i : S) (x : E) := w x * N (y i) x
  have hy := iso.continuous
  have mf : StronglyMeasurable (Function.uncurry f) := by
    apply Measurable.stronglyMeasurable
    exact (hw.measurable.comp measurable_snd).mul
      (measurable_snd.dist (hy.measurable.comp measurable_fst)).inv
  have hint : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun i => (hC _ (hB i)).1), ?_⟩
    apply (integrable_const C).mono'
    · exact (StronglyMeasurable.integral_prod_right (f := fun i x => ‖f i x‖)
        mf.norm).aestronglyMeasurable
    refine ae_of_all _ fun i => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact (hC _ (hB i)).2
  have int := hint.integral_prod_right
  have he := integral_integral_swap (f := f) hint
  simp only [Function.uncurry_apply_pair, f, integral_const_mul] at int he
  exact ⟨int, he⟩

/-- Real ball bound for all continuous, supported potentials of probability
differences satisfying the two moment tests. No smoothness or density of the
source laws is required here. -/
theorem unit_bound {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : Small t) (hp : p = 3 - t^3) (iso : Isometry y) (hB : ∀ i, ‖y i‖ ≤ 1)
    (M : Moments μ ν) (hu : Continuous u) (supp : ∀ x, 1 ≤ ‖x‖ → u x = 0)
    (repr : ∀ᵐ x ∂volume, u x = (∫ i, N (y i) x ∂μ) - (∫ i, N (y i) x ∂ν)) :
    score p u ≤ upper t := by
  obtain ⟨hp5, hp3⟩ := ht.exponents hp
  have hp2 : 2 < p := by linarith
  have hk := K_pos hp5 hp3
  let w (x : E) := p * (|u x| ^ (p-2) * u x)
  have hw : Continuous w := continuous_const.mul
    ((hu.abs.rpow_const (fun _ => Or.inr (by linarith))).mul hu)
  have sw (x : E) (hx : 1 ≤ ‖x‖) : w x = 0 := by simp [w, supp x hx]
  let g (i : S) := (K p)⁻¹ * potential y w i
  have hg : Continuous g := continuous_const.mul (continuous_potential iso hB hw sw hp2 hp3)
  have hlin : Dual (dx p) (fun a => N (y a)) u g (score p u) p := by
    constructor
    · apply dx_value hk
      exact (hu.abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
        (compact (fun x hx => by simp [supp x hx, Real.zero_rpow (by linarith : p ≠ 0)]))
    · intro a
      obtain ⟨_, h⟩ := potential_bounds hw sw
      have val := dx_value hk (h _ (hB a)).1
      have point (x : E) : p * pairing p (u x) (N (y a) x) = w x * N (y a) x := by
        unfold pairing w; ring
      simp_rw [point]
      exact val
  refine ball_bound ht hp (kernel iso hB ht hp) hlin M hg ?_
  obtain ⟨im, em⟩ := swap μ iso hB hw sw
  obtain ⟨in', en⟩ := swap ν iso hB hw sw
  unfold g score
  rw [integral_const_mul, integral_const_mul, em, en, ← mul_sub, ← integral_sub im in',
    mul_left_comm p, ← integral_const_mul p]
  congr 1
  apply integral_congr_ae
  filter_upwards [repr] with x hx
  rw [← mul_sub, ← hx, ← pairing_self hp2]
  unfold w pairing
  ring

end Dipole.Newton
