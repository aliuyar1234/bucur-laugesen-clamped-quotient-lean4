module

public import Dipole.Decay
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The unit dipole is translated so that its negative pole is the origin.
The scaling law applies to all pairs, also to coincident poles. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

def axis : E := EuclideanSpace.single 2 1
@[simp] lemma norm_axis : ‖axis‖ = 1 := by simp [axis]

def energy (p : ℝ) (a b : E) := ∫ x, |Z N a b x| ^ p
def K (p : ℝ) := energy p axis 0

variable {p : ℝ}

private lemma translate (p : ℝ) (a b : E) : energy p a b = energy p (a-b) 0 := by
  unfold energy
  rw [← integral_sub_right_eq_self (fun x => |Z N (a-b) 0 x| ^ p) b]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Z, N, dist_sub_right, dist_zero_right, dist_eq_norm_sub x b]

private lemma rotate (p : ℝ) (a b : E) (h : ‖a‖ = ‖b‖) : energy p a 0 = energy p b 0 := by
  let U := (ℝ ∙ (a-b))ᗮ.reflection
  have he : U a = b := Submodule.reflection_sub h
  unfold energy
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun x => |Z N b 0 x| ^ p)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Z, N, ← he, U.dist_map, dist_zero_right, U.norm_map]

private lemma dilate {d : ℝ} (hd : 0 < d) (p : ℝ) :
    energy p (d • axis) 0 = K p * d ^ (3-p) := by
  have pt (x : E) : |Z N (d • axis) 0 (d • x)| ^ p = (d ^ p)⁻¹ * |Z N axis 0 x| ^ p := by
    have fact : Z N (d • axis) 0 (d • x) = d⁻¹ * Z N axis 0 x := by
      unfold Z N
      rw [dist_eq_norm_sub, ← smul_sub, norm_smul, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hd, dist_zero_right, dist_eq_norm_sub,
        mul_inv, mul_inv, mul_sub]
    rw [fact, abs_mul, abs_of_pos (inv_pos.mpr hd), mul_rpow (by positivity) (abs_nonneg _),
      Real.inv_rpow hd.le]
  have sub := Measure.integral_comp_smul_of_nonneg volume
    (fun x => |Z N (d • axis) 0 x| ^ p) d (hR := hd.le)
  simp_rw [pt, integral_const_mul, show Module.finrank ℝ E = 3 by simp [E], smul_eq_mul] at sub
  change (d ^ p)⁻¹ * K p = (d^3)⁻¹ * energy p (d • axis) 0 at sub
  rw [Real.rpow_sub hd, show d ^ (3:ℝ) = d^3 by norm_num]
  field_simp at sub ⊢
  linarith only [sub]

theorem scaling (a b : E) (hp : 2 < p) (hp' : p < 3) :
    energy p a b = K p * dist a b ^ (3-p) := by
  rw [translate]
  rcases eq_or_ne a b with rfl | h
  · simp [energy, Z, Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : 3-p ≠ 0)]
  have hd := dist_pos.mpr h
  rw [rotate p (a-b) (dist a b • axis) (by
    rw [norm_smul, norm_axis, mul_one, Real.norm_eq_abs, abs_of_pos hd, dist_eq_norm_sub]),
    dilate hd]

private lemma near_axis {x : E} (hx : x ∈ ball axis (1/4)) :
    2/3 * N axis x ≤ |Z N axis 0 x| := by
  rw [mem_ball] at hx
  rcases (dist_nonneg (x := x) (y := axis)).eq_or_lt with h | h
  · rw [N, ← h, inv_zero, mul_zero]
    exact abs_nonneg _
  have tri := dist_triangle axis x 0
  rw [dist_zero_right, norm_axis, dist_comm axis x] at tri
  have hx0 : 0 < dist x 0 := by linarith only [tri, hx]
  refine le_trans ?_ (le_abs_self _)
  unfold Z N
  field_simp
  linarith only [tri, hx]

theorem norm_lower (hp : 5/2 ≤ p) (hp' : p < 3) : 1/(3-p) ≤ K p := by
  have hp0 : 0 < p := by linarith
  have he : 0 < 3-p := by linarith
  have whole := energy_int norm_axis.le (by simp : ‖(0:E)‖ ≤ 1)
    (by linarith : 2 < p) hp'
  have part := (inside axis (by norm_num : (0:ℝ) < 1/4) hp').scale ((2/3:ℝ)^3)
  have lower : (2/3:ℝ)^3 * (4*π*(1/4:ℝ)^(3-p)/(3-p)) ≤ K p := by
    rw [← part.eqn]
    refine le_trans (setIntegral_mono_on part.int whole.integrableOn measurableSet_ball ?_)
      (setIntegral_le_integral whole (ae_of_all _ (fun _ => rpow_nonneg (abs_nonneg _) _)))
    intro x hx
    have h := rpow_le_rpow (mul_nonneg (by norm_num) (nonneg axis x)) (near_axis hx) hp0.le
    rw [Real.mul_rpow (by norm_num) (nonneg axis x)] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (nonneg axis x) p)) h
    exact (show (2/3:ℝ)^3 ≤ (2/3:ℝ)^(3:ℝ) by norm_num).trans
      (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp'.le)
  have pow : 1/2 ≤ (1/4:ℝ)^(3-p) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show 3-p ≤ 1/2 by linarith))
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
      show √4 = 2 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
  refine le_trans ?_ lower
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ he.le
  linarith only [mul_le_mul Real.pi_gt_three.le pow (by norm_num) Real.pi_pos.le]

lemma K_pos (hp : 5/2 ≤ p) (hp' : p < 3) : 0 < K p :=
  lt_of_lt_of_le (one_div_pos.mpr (sub_pos.mpr hp')) (norm_lower hp hp')

lemma mirror (p : ℝ) (a b : E) :
    (∫ x, pairing p (Z N a b x) (N b x)) = -∫ x, pairing p (Z N a b x) (N a x) := by
  rw [← integral_sub_left_eq_self (fun x => pairing p (Z N a b x) (N b x)) volume (a+b),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have ha : N a (a+b-x) = N b x := by
    unfold N
    rw [dist_eq_norm_sub, show a+b-x-a = b-x by abel, norm_sub_rev, dist_eq_norm_sub]
  have hb : N b (a+b-x) = N a x := by
    unfold N
    rw [dist_eq_norm_sub, show a+b-x-b = a-x by abel, norm_sub_rev, dist_eq_norm_sub]
  unfold pairing Z
  rw [ha, hb, abs_sub_comm (N b x) (N a x)]
  ring

end Dipole.Newton
