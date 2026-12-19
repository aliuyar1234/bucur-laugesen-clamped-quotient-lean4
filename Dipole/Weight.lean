module

public import Dipole.Inversion

/-! The affine weight makes every transformed kernel have mass at most one.
Ratio estimates give a Lipschitz constant uniform up to the closed ball. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Metric Set
open scoped RealInnerProductSpace

def amp (a : Disc) := 1 - ‖scaled a‖^2/2
def G (a : Disc) (η : S) := amp a * (1-⟪(η:E), scaled a⟫)
def weighted (a x : Disc) (η : S) := G a η * ratio a x η

lemma amp_pos (a : Disc) : 0 < amp a := by
  have h := core_pos (scaled_lt a)
  unfold amp core at *
  linarith only [h]

lemma G_nn (a : Disc) (η : S) : 0 ≤ G a η := by
  apply mul_nonneg (amp_pos _).le
  have h := real_inner_le_norm (η:E) (scaled a)
  rw [unit_norm, one_mul] at h
  exact sub_nonneg.mpr (h.trans (scaled_lt a).le)

lemma G_cont (a : Disc) : Continuous (G a) := by unfold G; fun_prop

lemma weighted_nn (a x : Disc) (η : S) : 0 ≤ weighted a x η :=
  mul_nonneg (G_nn a η) (ratio_pos _ _ _).le

lemma weighted_cont (a : Disc) : Continuous (fun p : Disc × S => weighted a p.1 p.2) :=
  ((G_cont a).comp continuous_snd).mul (ratio_cont a)

lemma weighted_int (a x : Disc) : Integrable (weighted a x) σ :=
  int_cont ((weighted_cont a).comp (f := fun η : S => (x,η)) (continuous_const.prodMk continuous_id))

@[simp] lemma weighted_center (a : Disc) : weighted a a = G a := by ext η; simp [weighted]

private lemma geometric {c b q : ℝ} (hc : 0 < c) (hb : 0 < b) (hq : 0 < q)
    (h : 2*c+2*b+q⁻¹ ≤ 5) : c*b / √q ≤ 1 := by
  rw [div_le_iff₀ (by positivity), one_mul, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hc.ne' hb.ne', Real.log_sqrt hq.le]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at hi
  linarith only [hi, h, Real.log_le_sub_one_of_pos hc, Real.log_le_sub_one_of_pos hb]

theorem weighted_mass (a x : Disc) : (∫ η, weighted a x η ∂σ) ≤ 1 := by
  obtain ⟨q,w,hq,hw,he,hr⟩ := ratio_transform a x
  have eq (η : S) : weighted a x η = amp a * (P w η * (1-⟪(η:E), scaled a⟫)) / √q := by
    rw [weighted, hr, G]; ring
  simp_rw [eq, integral_div, integral_const_mul, P_affine hw]
  have h : ⟪w,scaled a⟫ < 1 := (real_inner_le_norm _ _).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (scaled_lt a).le).trans_lt hw)
  apply geometric (amp_pos a) (sub_pos.mpr h) hq
  unfold amp
  linarith only [he]

lemma G_mass (a : Disc) : (∫ η, G a η ∂σ) ≤ 1 := by simpa using weighted_mass a a

private lemma ratio_scalar {r s a b d : ℝ} (hr : 0 < r) (hs : 1/10^9 ≤ s) (ha : 0 ≤ a)
    (hb : 1/10^8 ≤ b) (hd : 0 ≤ d) (hrs : s-r ≤ d) (hab : a-b ≤ 2*d) :
    a/r^3 - b/s^3 ≤ 3*10^9*d*(a/r^3 + b/s^3) := by
  have hs0 : 0 < s := by linarith only [hs]
  have h₁ : s^3-r^3 ≤ 3*10^9*d*s^3 := by
    linarith only [mul_nonneg (sq_nonneg (r-s)) (show 0 ≤ r+2*s by positivity),
      mul_le_mul_of_nonneg_left hrs (sq_nonneg s),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ d*s^2 by positivity)]
  have h₂ : a-b ≤ 3*10^9*d*b := by
    linarith only [hab, mul_le_mul_of_nonneg_left hb hd, hd]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_right h₂ (pow_nonneg hr.le 3)]

lemma scaled_dist (x y : Disc) : ‖scaled x-scaled y‖ ≤ dist x y := by
  rw [scaled, scaled, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr L_pos),
    ← dist_eq_norm_sub]
  exact mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ L_gt.le)

private lemma kernel_lip (x y : Disc) (w : S) :
    P (scaled x) w - P (scaled y) w ≤ 3*10^9*dist x y*(P (scaled x) w + P (scaled y) w) := by
  apply ratio_scalar (lt_of_lt_of_le (by norm_num) (P_distance x w).1) (P_distance y w).1
    (core_pos (scaled_lt x)).le (scaled_core y) dist_nonneg
  · have h := norm_sub_norm_le ((w:E) - scaled y) ((w:E)-scaled x)
    rw [sub_sub_sub_cancel_left] at h
    exact h.trans (scaled_dist x y)
  · have h := (norm_sub_norm_le (scaled y) (scaled x)).trans (scaled_dist y x)
    rw [dist_comm y x] at h
    unfold core
    linarith only [mul_le_mul h (show ‖scaled y‖ + ‖scaled x‖ ≤ 2 by
      linarith only [scaled_lt x, scaled_lt y]) (by positivity) dist_nonneg]

theorem weighted_lip (a x y : Disc) (η : S) :
    |weighted a x η - weighted a y η| ≤ 3*10^9*dist x y*(weighted a x η + weighted a y η) := by
  unfold weighted ratio
  rw [← mul_sub, ← mul_add, ← sub_div, ← add_div, abs_mul, abs_of_nonneg (G_nn _ _), abs_div,
    abs_of_pos (P_pos _ _), mul_left_comm (3*10^9*dist x y), ← mul_div_assoc (3*10^9*dist x y)]
  apply mul_le_mul_of_nonneg_left _ (G_nn _ _)
  apply div_le_div_of_nonneg_right _ (P_pos _ _).le
  apply abs_le.mpr
  have h := kernel_lip y x (invDir a η)
  rw [dist_comm y x, add_comm (P (scaled y) _)] at h
  exact ⟨by linarith only [h], kernel_lip x y _⟩

end Dipole.Newton
