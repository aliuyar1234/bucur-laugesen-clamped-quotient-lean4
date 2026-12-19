module

public import Dipole.Scale
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp

/-! The directional bound of §3, after inversion on the sphere. Here
`s = |A|`, `u = (1-s²/2) A · v`, and `c` can be any median in `[-1,1]`.
The remaining spherical coordinate has probability law `dz/2`. -/

@[expose] public section
noncomputable section
namespace Dipole
open MeasureTheory Set

lemma abs_affine_integral (a u : ℝ) {c : ℝ} (hc : c ∈ Icc (-1) 1) :
    (∫ z in (-1 : ℝ)..1, |z-c| * (a-u*z)) / 2 =
      a * (1+c^2)/2 - u * (c^3/6 - c/2) := by
  let f (z : ℝ) := |z-c| * (a-u*z)
  let P (z : ℝ) := (a+u*c)/2 * z^2 - a*c*z - u/3 * z^3
  have hf (x y : ℝ) : IntervalIntegrable f volume x y :=
    (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _
  have hp (z : ℝ) : HasDerivAt P ((z-c)*(a-u*z)) z := by
    have d := hasDerivAt_id' z
    convert (((d.pow 2).const_mul ((a+u*c)/2)).sub
      (d.const_mul (a*c))).sub ((d.pow 3).const_mul (u/3)) using 1
    ring
  have hleft : (∫ z in (-1 : ℝ)..c, f z) = -P c - -P (-1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => -P z) ?_ (hf _ _)
    rw [uIcc_of_le hc.1]
    intro z hz
    unfold f
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_mul]
    exact (hp z).neg
  have hright : (∫ z in c..1, f z) = P 1 - P c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hf _ _)
    rw [uIcc_of_le hc.2]
    intro z hz
    unfold f
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact hp z
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-1) c) (hf c 1), hleft, hright]
  unfold P
  ring

theorem harmonic_direction {s u c : ℝ} (hu : |u| ≤ s) (hs : s < 1)
    (hc : c ∈ Icc (-1) 1) :
    H ≤ 3 / (L * (1-s^2)) *
      ((∫ z in (-1 : ℝ)..1, |z-c| * (1-s^2/2-u*z)) / 2) := by
  have hs0 := (abs_nonneg u).trans hu
  have hs2 : 0 < 1-s^2 := by nlinarith
  have hc2 : 0 ≤ 1-c^2 := by nlinarith [hc.1, hc.2]
  have aux : u * (c^3/6 - c/2) ≤ s * |c| / 2 := by
    rw [show c^3/6 - c/2 = -c * (1/2 - c^2/6) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 1/2-c^2/6 by linarith)]
    calc
      _ ≤ s * (|c| * (1/2)) :=
        mul_le_mul hu (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg c]) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (by linarith)) hs0
      _ = _ := by ring
  rw [abs_affine_integral _ _ hc]
  have hl : 0 < L := by norm_num [L]
  calc
    H = 3 / (L * (1-s^2)) * ((1-s^2)/2) := by unfold H; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [aux, sq_nonneg (s-|c|), sq_abs c, mul_nonneg hs2.le (sq_nonneg c)]

end Dipole
