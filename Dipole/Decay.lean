module

public import Dipole.Radial
public import Mathlib.Tactic.FunProp

/-! Pointwise decay, local bounds and absolute integrability in §2. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set

variable {a b c x : E} {p : ℝ}

lemma local_power (ha : ‖a‖ ≤ 1) (hp : p < 3) :
    IntegrableOn (fun x => N a x ^ p) (ball 0 2) ∧
    (∫ x in ball 0 2, N a x ^ p) ≤ 4*π*3^(3-p)/(3-p) := by
  have sub : ball (0:E) 2 ⊆ ball a 3 := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    exact (dist_le_norm_add_norm x a).trans_lt (by linarith)
  have h := inside a (by norm_num : (0:ℝ) < 3) hp
  have hi : IntegrableOn (fun x => N a x ^ p) (ball a 3) := h.int
  refine ⟨hi.mono_set sub, ?_⟩
  rw [← h.eqn]
  exact setIntegral_mono_set hi (ae_of_all _ (fun x => rpow_nonneg (nonneg a x) _))
    (Filter.Eventually.of_forall fun _ hx => sub hx)

lemma max_power {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℝ) :
    (max u v) ^ p ≤ u ^ p + v ^ p := by
  rcases le_total u v with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (rpow_nonneg hu _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (rpow_nonneg hv _)

lemma dipole_power (a b x : E) (hp : 0 ≤ p) :
    |Z N a b x| ^ p ≤ N a x ^ p + N b x ^ p := by
  refine (rpow_le_rpow (abs_nonneg _) ?_ hp).trans (max_power (nonneg a x) (nonneg b x) _)
  unfold Z
  apply abs_le.mpr
  constructor <;> linarith only [le_max_left (N a x) (N b x), le_max_right (N a x) (N b x),
    nonneg a x, nonneg b x]

lemma pairing_abs {u : ℝ} (hp : 2 < p) (a x : E) :
    |pairing p u (N a x)| = |u| ^ (p-1) * N a x := by
  unfold pairing
  rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (nonneg a x),
    ← rpow_add_one' (abs_nonneg u) (by linarith : p-2+1 ≠ 0), show p-2+1 = p-1 by ring]

lemma product_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 < p) :
    u ^ (p-1) * v ≤ u ^ p + v ^ p := by
  let m := max u v
  have hm : 0 ≤ m := hu.trans (le_max_left _ _)
  calc
    _ ≤ m ^ (p-1) * m := mul_le_mul (rpow_le_rpow hu (le_max_left _ _) (by linarith))
      (le_max_right _ _) hv (rpow_nonneg hm _)
    _ = m ^ p := by rw [← rpow_add_one' hm (by linarith : p-1+1 ≠ 0), sub_add_cancel]
    _ ≤ _ := max_power hu hv p

private lemma far_dist (ha : ‖a‖ ≤ ‖x‖/2) : ‖x‖/2 ≤ dist x a := by
  have h := dist_triangle x a 0
  rw [dist_zero_right, dist_zero_right] at h
  linarith

lemma far_dipole (hx : 0 < ‖x‖) (ha : ‖a‖ ≤ ‖x‖/2) (hb : ‖b‖ ≤ ‖x‖/2) :
    |Z N a b x| ≤ 4 * dist a b * N 0 x ^ 2 := by
  have hxa := lt_of_lt_of_le (half_pos hx) (far_dist ha)
  have hxb := lt_of_lt_of_le (half_pos hx) (far_dist hb)
  have e : Z N a b x = (dist x b - dist x a)/(dist x a * dist x b) := by
    unfold Z N
    field_simp
  have h := abs_dist_sub_le b a x
  rw [dist_comm b x, dist_comm a x, dist_comm b a] at h
  rw [e, abs_div, abs_of_pos (mul_pos hxa hxb)]
  refine (div_le_div₀ dist_nonneg h (by positivity)
    (mul_le_mul (far_dist ha) (far_dist hb) (half_pos hx).le hxa.le)).trans ?_
  unfold N
  rw [dist_zero_right]
  exact le_of_eq (by field_simp; ring)

lemma far_energy (hx : 0 < ‖x‖) (ha : ‖a‖ ≤ ‖x‖/2) (hb : ‖b‖ ≤ ‖x‖/2) (hp : 0 ≤ p) :
    |Z N a b x| ^ p ≤ (4 * dist a b) ^ p * N 0 x ^ (2*p) := by
  have h := rpow_le_rpow (abs_nonneg _) (far_dipole hx ha hb) hp
  rw [mul_rpow (by positivity) (sq_nonneg _), ← rpow_natCast_mul (nonneg 0 x)] at h
  simpa only [Nat.cast_ofNat] using h

lemma far_pairing (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hx : x ∈ (ball (0:E) 2)ᶜ) (hp : 2 < p) (hp' : p ≤ 3) :
    |pairing p (Z N a b x) (N c x)| ≤ 128 * N 0 x ^ (2*p-1) := by
  simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
  have h2 : 1 ≤ ‖x‖/2 := by linarith
  have hx0 : 0 < ‖x‖ := by linarith
  have hN := nonneg 0 x
  have hs : N c x ≤ 2*N 0 x := by
    unfold N
    rw [dist_zero_right, show 2*‖x‖⁻¹ = (‖x‖/2)⁻¹ by field_simp]
    exact inv_anti₀ (half_pos hx0) (far_dist (hc.trans h2))
  have h8 : (4 * dist a b) ^ (p-1) ≤ 64 := by
    have h := dist_le_norm_add_norm a b
    calc
      _ ≤ (8:ℝ) ^ (p-1) := rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ ≤ (8:ℝ) ^ (2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 64 := by norm_num
  have h := far_energy hx0 (ha.trans h2) (hb.trans h2) (show 0 ≤ p-1 by linarith)
  rw [pairing_abs hp]
  refine (mul_le_mul (h.trans (mul_le_mul_of_nonneg_right h8 (rpow_nonneg hN _))) hs
    (nonneg c x) (by positivity)).trans ?_
  rw [show 2*p-1 = 2*(p-1)+1 by ring, rpow_add_one' hN (by linarith)]
  exact le_of_eq (by ring)

private lemma both {f g h : E → ℝ} (mf : Measurable f)
    (ig : IntegrableOn g (ball (0:E) 2)) (ih : IntegrableOn h (ball (0:E) 2)ᶜ)
    (near : ∀ x ∈ ball (0:E) 2, |f x| ≤ g x) (far : ∀ x ∈ (ball (0:E) 2)ᶜ, |f x| ≤ h x) :
    Integrable f := by
  have one : IntegrableOn f (ball (0:E) 2) := by
    apply Integrable.mono' ig mf.aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
    exact (Real.norm_eq_abs _).le.trans (near x hx)
  have two : IntegrableOn f (ball (0:E) 2)ᶜ := by
    apply Integrable.mono' ih mf.aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict measurableSet_ball.compl] with x hx
    exact (Real.norm_eq_abs _).le.trans (far x hx)
  simpa using one.union two

lemma energy_int (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hp : 2 < p) (hp' : p < 3) :
    Integrable (fun x => |Z N a b x| ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  refine both (by unfold Z N; fun_prop)
    (((local_power ha hp').1).add (local_power hb hp').1)
    ((outside 0 (by norm_num : (0:ℝ) < 2) (show 3 < 2*p by linarith)).scale ((4*dist a b)^p)).int
    ?_ ?_
  · intro x _
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact dipole_power _ _ _ hp0
  · intro x hx
    simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact far_energy (by linarith) (by linarith) (by linarith) hp0

lemma cross_int (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hp : 2 < p) (hp' : p < 3) :
    Integrable (fun x => pairing p (Z N a b x) (N c x)) := by
  refine both (by unfold pairing Z N; fun_prop)
    ((energy_int ha hb hp hp').integrableOn.add (local_power hc hp').1)
    ((outside 0 (by norm_num : (0:ℝ) < 2) (show 3 < 2*p-1 by linarith)).scale 128).int
    ?_ (fun _ hx => far_pairing ha hb hc hx hp hp'.le)
  intro x _
  rw [pairing_abs hp]
  exact product_bound (abs_nonneg _) (nonneg c x) (by linarith)

end Dipole.Newton
