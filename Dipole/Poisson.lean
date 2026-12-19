module

public import Dipole.Sphere

/-! The unit-ball Poisson kernel reproduces the affine functions used below.
We compute this directly; no Poisson representation theorem is assumed. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Metric Set
open scoped RealInnerProductSpace

def core (x : E) := 1 - ‖x‖^2
def P (x : E) (w : S) := core x / ‖(w:E)-x‖^3
def scaled (x : Disc) := L⁻¹ • (x:E)

lemma L_gt : 1 < L := by norm_num [L]
lemma L_pos : 0 < L := by norm_num [L]

lemma scaled_norm (x : Disc) : ‖scaled x‖ ≤ 1-1/10^9 := by
  rw [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr L_pos)]
  unfold L
  linarith only [disc_le x]

lemma scaled_lt (x : Disc) : ‖scaled x‖ < 1 := (scaled_norm x).trans_lt (by norm_num)

lemma scaled_core (x : Disc) : 1/10^8 ≤ core (scaled x) := by
  rw [core, scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr L_pos)]
  unfold L
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (disc_le x) 2]

lemma core_pos {x : E} (hx : ‖x‖ < 1) : 0 < core x := by
  unfold core
  nlinarith only [hx, norm_nonneg x]

lemma P_distance (x : Disc) (w : S) : 1/10^9 ≤ ‖(w:E) - scaled x‖ ∧ ‖(w:E) - scaled x‖ ≤ 2 := by
  constructor
  · exact le_trans (by rw [unit_norm]; linarith only [scaled_norm x]) (norm_sub_norm_le _ _)
  · exact (norm_sub_le _ _).trans (by rw [unit_norm]; linarith only [scaled_lt x])

lemma P_pos (x : Disc) (w : S) : 0 < P (scaled x) w :=
  div_pos (core_pos (scaled_lt x)) (pow_pos ((by norm_num : (0:ℝ) < 1/10^9).trans_le
    (P_distance x w).1) _)

lemma P_cont : Continuous (fun p : Disc × S => P (scaled p.1) p.2) := by
  apply Continuous.div (by unfold core scaled; fun_prop) (by unfold scaled; fun_prop)
  intro p
  exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (P_distance p.1 p.2).1))

lemma unit_direction (x : E) : ∃ v : E, ‖v‖ = 1 ∧ x = ‖x‖ • v := by
  by_cases hx : x = 0
  · exact ⟨axis, norm_axis, by simp [hx]⟩
  have h := norm_pos_iff.mpr hx
  exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, h.ne'], (smul_inv_smul₀ h.ne' x).symm⟩

private def zonal (r z : ℝ) := (1-r^2)/(√(1+r^2-2*r*min z 1))^3

private lemma zonal_cont {r : ℝ} (h : 0 ≤ r) (h' : r < 1) : Continuous (zonal r) := by
  apply Continuous.div continuous_const (by fun_prop)
  intro z
  have h0 : 0 < 1+r^2-2*r*min z 1 := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_right z 1) h, sq_pos_of_ne_zero (sub_ne_zero.mpr h'.ne)]
  exact pow_ne_zero _ (Real.sqrt_pos.mpr h0).ne'

private lemma zonal_integral {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (b : ℝ) :
    (∫ z in (-1:ℝ)..1, zonal r z * (1-b*z))/2 = 1-r*b := by
  have cf : Continuous (fun z => zonal r z * (1-b*z)) :=
    (zonal_cont hr hr').mul (by fun_prop)
  rcases hr.eq_or_lt with h | h
  · subst r
    have der (z : ℝ) (_ : z ∈ uIcc (-1:ℝ) 1) :
        HasDerivAt (fun x : ℝ => x - b/2*x^2) (zonal 0 z * (1-b*z)) z := by
      have hx := hasDerivAt_id' z
      convert hx.sub ((hx.pow 2).const_mul (b/2)) using 1
      norm_num [zonal]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (cf.intervalIntegrable _ _)]
    ring
  let ρ (x : ℝ) := √(1+r^2-2*r*x)
  let F (x : ℝ) := (1-r^2)/(2*r^2)*((2*r-b*(1+r^2))*(ρ x)⁻¹ - b*ρ x)
  have der (z : ℝ) (hz : z ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (zonal r z * (1-b*z)) z := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    have h0 : 0 < 1+r^2-2*r*z := by
      linarith only [mul_le_mul_of_nonneg_left hz.2 hr, sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne)]
    have hn := Real.sqrt_pos.mpr h0
    have hx := (((hasDerivAt_id' z).const_mul (2*r)).const_sub (1+r^2)).sqrt h0.ne'
    rw [zonal, min_eq_left hz.2]
    convert ((((hx.inv hn.ne').const_mul (2*r-b*(1+r^2))).sub
      (hx.const_mul b)).const_mul ((1-r^2)/(2*r^2))) using 1
    field_simp
    rw [mul_comm r (2:ℝ), Real.sq_sqrt h0.le]
    ring
  have h1 : ρ 1 = 1-r := by
    unfold ρ
    rw [show 1+r^2-2*r*1 = (1-r)^2 by ring, Real.sqrt_sq (by linarith)]
  have h2 : ρ (-1) = 1+r := by
    unfold ρ
    rw [show 1+r^2-2*r*(-1) = (1+r)^2 by ring, Real.sqrt_sq (by linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (cf.intervalIntegrable _ _)]
  unfold F
  rw [h1, h2]
  have h0 : 0 < 1-r := by linarith
  field_simp
  ring

theorem P_affine {x : E} (hx : ‖x‖ < 1) (u : E) :
    (∫ w : S, P x w * (1-⟪(w:E),u⟫) ∂σ) = 1-⟪x,u⟫ := by
  obtain ⟨v,hv,he⟩ := unit_direction x
  have h (w : S) : P x w = zonal ‖x‖ ⟪(w:E),v⟫ := by
    have h1 := real_inner_le_norm (w:E) v
    rw [unit_norm, hv, one_mul] at h1
    have h2 : 1+‖x‖^2-2*‖x‖*⟪(w:E),v⟫ = ‖(w:E)-x‖^2 := by
      have h3 : ⟪(w:E),x⟫ = ‖x‖*⟪(w:E),v⟫ := by
        conv => lhs; rw [he, real_inner_smul_right]
      rw [norm_sub_sq_real, unit_norm, h3]; ring
    rw [P, core, zonal, min_eq_left h1, h2, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [h]
  rw [weighted_projection hv (zonal_cont (norm_nonneg _) hx), zonal_integral (norm_nonneg _) hx]
  conv => rhs; rw [he, real_inner_smul_left]

end Dipole.Newton
