module

public import Dipole.Median
public import Dipole.Exterior
public import Dipole.FirstOrder

/-! The harmonic witnesses on the ball. This discharges the `Moments`
condition in `unit_bound` for every smooth normalized ball test. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Metric Set
open scoped RealInnerProductSpace

def witness (a : Disc) (v : E) (c : ℝ) (x : Disc) :=
  ∫ η, signCut v c η * weighted a x η ∂σ

variable {a b : Disc} {v : E} {c : ℝ} {u : E → ℝ}

lemma witness_bound (a : Disc) (v : E) (c : ℝ) (x : Disc) : |witness a v c x| ≤ 1 := by
  rw [witness, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (weighted_int a x) ?_).trans (weighted_mass a x)
  exact ae_of_all _ fun η => by rw [Real.norm_eq_abs, abs_mul, sign_abs, one_mul,
    abs_of_nonneg (weighted_nn _ _ _)]

lemma witness_lip (a : Disc) (v : E) (c : ℝ) (x y : Disc) :
    |witness a v c x - witness a v c y| ≤ 10^20 * dist x y := by
  have i := weighted_int a x
  have j := weighted_int a y
  let k := 3*10^9*dist x y
  rw [witness, witness, ← integral_sub (sign_integrable i v c) (sign_integrable j v c),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i.add j).const_mul k) ?_).trans ?_
  · refine ae_of_all _ fun η => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, sign_abs, one_mul]
    exact weighted_lip _ _ _ _
  · rw [integral_const_mul, integral_add' i j]
    unfold k
    linarith only [mul_le_mul_of_nonneg_left (weighted_mass a x) (dist_nonneg (x := x) (y := y)),
      mul_le_mul_of_nonneg_left (weighted_mass a y) (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := x) (y := y)]

private lemma swap_witness (μ : Measure Disc) [IsProbabilityMeasure μ] (a : Disc) (v : E) (c : ℝ) :
    (∫ x, witness a v c x ∂μ) = ∫ η, signCut v c η * (G a η *
      ((∫ x, P (scaled x) (invDir a η) ∂μ) / P (scaled a) (invDir a η))) ∂σ := by
  let f (x : Disc) (η : S) := signCut v c η * weighted a x η
  have hf : Integrable (Function.uncurry f) (μ.prod σ) :=
    (int_cont (weighted_cont a)).bdd_mul (c := 1)
      ((sign_meas v c).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun _ => by simp)
  refine (integral_integral_swap hf).trans ?_
  simp only [f, weighted, ratio, integral_const_mul, integral_div]

lemma witness_moment (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (hm : massLap u = 8*π)
    (a : Disc) (v : E) (c : ℝ) : Moment (law u (-1)) (law u 1) (witness a v c) (10^20) := by
  refine ⟨?_, witness_bound _ _ _, witness_lip _ _ _, ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 10^20) ?_).continuous
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_pow, NNReal.coe_ofNat] using witness_lip a v c x y
  · have := law_prob hu hs hm (by norm_num : |(-1:ℝ)| ≤ 1)
    have := law_prob hu hs hm (by norm_num : |(1:ℝ)| ≤ 1)
    rw [swap_witness, swap_witness]
    simp_rw [poisson_moments hu hs hm]

lemma witness_lower (hd : dist a b ≤ 1/10^12) (hv : ‖v‖ = 1)
    (he : (b:E)-(a:E) = dist a b • v) (hc : c ∈ Icc (-1:ℝ) 1)
    (hz : (∫ η, signCut v c η * G a η ∂σ) = 0) :
    H*dist a b - 10^20*(dist a b)^2 ≤ witness a v c b := by
  let t := stepSize a b
  let m := 1 + t*(3*c + ⟪v,scaled a⟫)
  let err := 10^20*(dist a b)^2
  have i : Integrable (G a) σ := int_cont (G_cont a)
  have j : Integrable (fun η : S => |⟪(η:E),v⟫-c| * G a η) σ :=
    int_cont (Continuous.mul (by fun_prop) (G_cont a))
  have k := sign_integrable i v c
  have h := integral_mono (((k.const_mul m).add (j.const_mul (3*t))).sub (i.const_mul err))
    (sign_integrable (weighted_int a b) v c) (fun η => by
      have h₁ := first_order hd hv he η
      let T := 1+t*(3*⟪(η:E),v⟫+⟪v,scaled a⟫)
      have h₂ : signCut v c η * (T - ratio a b η) ≤ err := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, sign_abs, one_mul, abs_sub_comm]
        exact h₁
      simp only [Pi.sub_apply, Pi.add_apply, weighted, ← sign_at v c η]
      unfold m T at *
      linarith only [mul_le_mul_of_nonneg_right h₂ (G_nn a η)])
  rw [integral_sub' ((k.const_mul m).add (j.const_mul (3*t))) (i.const_mul err),
    integral_add' (k.const_mul m) (j.const_mul (3*t)), integral_const_mul, integral_const_mul,
    integral_const_mul, hz, mul_zero, zero_add] at h
  refine le_trans (sub_le_sub ?_ (mul_le_of_le_one_right (by positivity) (G_mass a))) h
  refine (mul_le_mul_of_nonneg_right (spread_lower a hv hc) dist_nonneg).trans (le_of_eq ?_)
  unfold spread t stepSize
  ring

private lemma direction (a b : Disc) : ∃ v : E, ‖v‖ = 1 ∧ (b:E)-(a:E) = dist a b • v := by
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]
  exact unit_direction _

theorem law_moments (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (hm : massLap u = 8*π) :
    Moments (law u (-1)) (law u 1) := by
  constructor
  · intro a b
    obtain ⟨v,hv,he⟩ := direction a b
    refine ⟨fun x => ⟪(x:E),v⟫, ⟨by fun_prop, ?_, ?_, coordinate hu hs v⟩, ?_⟩
    · intro x
      exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact disc_le x)
    · intro x y
      rw [← inner_sub_left, one_mul, Subtype.dist_eq, dist_eq_norm_sub]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one])
    · rw [← inner_sub_left, he, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  · intro a b
    rcases le_or_gt (dist a b) (1/10^12) with hd | hd
    · obtain ⟨v,hv,he⟩ := direction a b
      obtain ⟨c,hc,hz⟩ := balanced a hv
      exact ⟨_, witness_moment hu hs hm a v c, by rw [witness, weighted_center, hz],
        witness_lower hd hv he hc hz⟩
    · refine ⟨fun _ => 0, ⟨continuous_const, by simp, ?_, by simp⟩, rfl, ?_⟩
      · intro x y; simp only [sub_zero, abs_zero]; positivity
      · have d := dist_nonneg (x := a) (y := b)
        linarith only [mul_le_mul_of_nonneg_right H_bounds.2.le d,
          mul_le_mul_of_nonneg_right hd.le d, d]

theorem ball_normalized {t p : ℝ} (ht : Small t) (hp : p = 3-t^3)
    (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (hm : massLap u = 8*π) : score p u ≤ upper t := by
  have := law_prob hu hs hm (by norm_num : |(-1:ℝ)| ≤ 1)
  have := law_prob hu hs hm (by norm_num : |(1:ℝ)| ≤ 1)
  exact unit_bound ht hp isometry_subtypeVal disc_le (law_moments hu hs hm) hu.continuous
    (disc_zero hs) (ae_of_all _ (representation hu hs))

end Dipole.Newton
