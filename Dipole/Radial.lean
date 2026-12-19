module

public import Dipole.Source
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact integrals of powers of the Newton kernel on a ball and its complement. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set

abbrev E := EuclideanSpace ℝ (Fin 3)
def N (a x : E) := (dist x a)⁻¹

lemma nonneg (a x : E) : 0 ≤ N a x := inv_nonneg.mpr dist_nonneg

lemma by_radius (a : E) (f : ℝ → ℝ) :
    (∫ x, f (dist x a)) = 4*π * ∫ y in Ioi (0:ℝ), y^2 * f y := by
  simp_rw [dist_eq_norm_sub]
  rw [integral_sub_right_eq_self (fun x : E => f ‖x‖) a,
    integral_fun_norm_addHaar (volume : Measure E) f]
  have h : Module.finrank ℝ E = 3 := by simp [E]
  simp only [h, nsmul_eq_mul, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity),
    ENNReal.toReal_ofReal zero_le_one, Nat.reduceSub]
  push_cast
  ring

private lemma cut (s : Set ℝ) (hs : MeasurableSet s) (a : E) (p : ℝ) :
    (∫ x in {x | dist x a ∈ s}, N a x ^ p) = 4*π * ∫ y in Ioi 0 ∩ s, y ^ (2-p) := by
  let f (y : ℝ) := (y⁻¹) ^ p
  have h := by_radius a (s.indicator f)
  have hset : MeasurableSet {x | dist x a ∈ s} :=
    (continuous_id.dist continuous_const).measurable hs
  rw [← integral_indicator hset, ← setIntegral_indicator hs]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp [indicator, N, f]
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    by_cases mem : y ∈ s
    · have hy0 : 0 < y := hy
      simp only [indicator_of_mem mem, f, Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le,
        ← Real.rpow_two, ← Real.rpow_add hy0, sub_eq_add_neg]
    · simp [mem]

private lemma of_pos {s : Set E} {f : E → ℝ} {v : ℝ} (h : (∫ x in s, f x) = v) (hv : 0 < v) :
    HasValue (volume.restrict s) f v := by
  refine ⟨?_, h⟩
  by_contra hn
  exact hv.ne ((integral_undef hn).symm.trans h)

lemma inside (a : E) {r p : ℝ} (hr : 0 < r) (hp : p < 3) :
    HasValue (volume.restrict (ball a r)) (fun x => N a x ^ p) (4*π*r^(3-p)/(3-p)) := by
  have h3 : 0 < 3-p := by linarith
  apply of_pos _ (by positivity)
  have h := cut (Iio r) measurableSet_Iio a p
  rw [Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (show -1 < 2-p by linarith)), show 2-p+1 = 3-p by ring,
    Real.zero_rpow h3.ne', sub_zero] at h
  exact h.trans (by ring)

lemma outside (a : E) {r p : ℝ} (hr : 0 < r) (hp : 3 < p) :
    HasValue (volume.restrict (ball a r)ᶜ) (fun x => N a x ^ p) (4*π*r^(3-p)/(p-3)) := by
  have h3 : 0 < p-3 := by linarith
  apply of_pos _ (by positivity)
  have h := cut (Ici r) measurableSet_Ici a p
  rw [inter_eq_self_of_subset_right (Ici_subset_Ioi.mpr hr), integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith) hr, show 2-p+1 = 3-p by ring] at h
  rw [show (ball a r)ᶜ = {x | dist x a ∈ Ici r} by ext; simp]
  refine h.trans ?_
  rw [show p-3 = -(3-p) by ring, div_neg]
  ring

end Dipole.Newton
