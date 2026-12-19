module

public import Dipole.Poisson

/-! Kelvin transformation of *ratios* of Poisson kernels. We integrate in η
from the outset and hence need no change of variables for surface area. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Metric Set
open scoped RealInnerProductSpace

variable {A u : E}

private lemma sum_pos (ha : ‖A‖ < 1) (η : S) : 0 < ‖(η:E)+A‖ := by
  simpa using lt_of_lt_of_le (by simp [ha] : 0 < ‖(η:E)‖ - ‖-A‖) (norm_sub_norm_le (η:E) (-A))

lemma invDir_unit (ha : ‖A‖ < 1) (η : S) :
    A + (core A / ‖(η:E)+A‖^2) • ((η:E)+A) ∈ sphere (0:E) 1 := by
  have h := sum_pos ha η
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
    real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm (η:E),
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, core]
  field_simp
  rw [norm_add_sq_real, unit_norm]
  ring

def invDir (a : Disc) (η : S) : S :=
  ⟨scaled a + (core (scaled a) / ‖(η:E)+scaled a‖^2) • ((η:E)+scaled a), invDir_unit (scaled_lt a) η⟩

lemma invDir_cont (a : Disc) : Continuous (invDir a) := by
  apply Continuous.subtype_mk
  fun_prop (disch := intro η; exact pow_ne_zero _ (sum_pos (scaled_lt a) η).ne')

def ratio (a x : Disc) (η : S) := P (scaled x) (invDir a η) / P (scaled a) (invDir a η)

lemma ratio_pos (a x : Disc) (η : S) : 0 < ratio a x η := div_pos (P_pos _ _) (P_pos _ _)

lemma ratio_cont (a : Disc) : Continuous (fun p : Disc × S => ratio a p.1 p.2) := by
  have hc : Continuous (fun p : Disc × S => invDir a p.2) := (invDir_cont a).comp continuous_snd
  have hn := P_cont.comp (f := fun p : Disc × S => (p.1, invDir a p.2)) (continuous_fst.prodMk hc)
  have hd := P_cont.comp (f := fun p : Disc × S => (a, invDir a p.2)) (continuous_const.prodMk hc)
  simp only [Function.comp_def] at hn hd
  exact hn.div hd (fun p => (P_pos a (invDir a p.2)).ne')

@[simp] lemma ratio_center (a : Disc) (η : S) : ratio a a η = 1 := div_self (P_pos _ _).ne'

def numerator (A u : E) := 1 - 2*⟪u,A⟫ - core A * ‖u‖^2
def denominator (A u : E) (η : S) := 1 - 2*⟪u,(η:E)+A⟫ + ‖u‖^2 * ‖(η:E)+A‖^2

private lemma num_eq (ha : ‖A‖ < 1) (u : E) :
    core (A + core A • u) / core A = numerator A u := by
  have hc := core_pos ha
  rw [div_eq_iff hc.ne', numerator]
  change 1-‖A + core A • u‖^2 = _
  rw [norm_add_sq_real, real_inner_smul_right,
    real_inner_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  unfold core
  ring

private lemma distance_eq (ha : ‖A‖ < 1) (u : E) (η : S) :
    let p := A + (core A / ‖(η:E)+A‖^2) • ((η:E)+A)
    ‖p - (A + core A • u)‖ / ‖p-A‖ = √(denominator A u η) := by
  have h := sum_pos ha η
  have hc := core_pos ha
  dsimp only
  rw [add_sub_add_left_eq_sub, add_sub_cancel_left]
  have h' : (‖(core A / ‖(η:E)+A‖^2) • ((η:E)+A) - core A • u‖ /
      ‖(core A / ‖(η:E)+A‖^2) • ((η:E)+A)‖)^2 = denominator A u η := by
    rw [div_pow, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hc, abs_of_pos (show 0 < core A / ‖(η:E)+A‖^2 by positivity), denominator]
    field_simp
  rw [← h', Real.sqrt_sq (by positivity)]

lemma ratio_eq {a x : Disc} (hu : scaled x = scaled a + core (scaled a) • u) (η : S) :
    ratio a x η = numerator (scaled a) u / (√(denominator (scaled a) u η))^3 := by
  let w := invDir a η
  have hn : core (scaled x) / core (scaled a) = numerator (scaled a) u := by
    rw [hu, num_eq (scaled_lt a)]
  have hd : ‖(w:E)-scaled x‖ / ‖(w:E)-scaled a‖ = √(denominator (scaled a) u η) := by
    rw [hu]; exact distance_eq (scaled_lt a) u η
  change P (scaled x) w / P (scaled a) w = _
  rw [← hn, ← hd, P, P, div_pow, div_div_div_comm]

private lemma new_center (hn : 0 < numerator A u) :
    ∃ (Q : ℝ) (w : E), 0 < Q ∧ ‖w‖ < 1 ∧
      Q⁻¹ ≤ 1+2*⟪w,A⟫+‖A‖^2 ∧ numerator A u = Q*core w ∧
      ∀ η : S, denominator A u η = Q*‖(η:E)-w‖^2 := by
  let Q := 1 - 2*⟪u,A⟫ + ‖u‖^2*‖A‖^2
  let w := Q⁻¹ • (u-‖u‖^2 • A)
  have eq : numerator A u = Q-‖u‖^2 := by unfold numerator Q core; ring
  have hQ : 0 < Q := by linarith only [eq, hn, sq_nonneg ‖u‖]
  have hw : Q*‖w‖^2 = ‖u‖^2 := by
    have h : ‖u-‖u‖^2 • A‖^2 = ‖u‖^2 * Q := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      unfold Q; ring
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, h]
    field_simp
  have hw' : ‖w‖ < 1 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← mul_lt_mul_iff_of_pos_left hQ, hw]
    linarith only [eq, hn]
  refine ⟨Q, w, hQ, hw', ?_, by unfold core; linarith only [hw, eq], ?_⟩
  · have h : Q⁻¹ = 1+2*⟪w,A⟫+‖w‖^2*‖A‖^2 := by
      rw [← mul_right_inj' hQ.ne', mul_inv_cancel₀ hQ.ne']
      have h' : Q*⟪w,A⟫ = ⟪u,A⟫-‖u‖^2*‖A‖^2 := by
        unfold w
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          mul_inv_cancel_left₀ hQ.ne']
      linarith only [h', congrArg (· * ‖A‖^2) hw, show Q = 1-2*⟪u,A⟫+‖u‖^2*‖A‖^2 from rfl]
    rw [h]
    exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (sub_pos.mp (core_pos hw')).le)
  · intro η
    have h : Q*⟪(η:E),w⟫ = ⟪(η:E),u⟫-‖u‖^2*⟪(η:E),A⟫ := by
      unfold w
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, mul_inv_cancel_left₀ hQ.ne']
    rw [denominator, norm_add_sq_real, norm_sub_sq_real, inner_add_right, real_inner_comm (η:E) u,
      unit_norm]
    unfold Q at *
    linarith only [hw,h]

theorem ratio_transform (a x : Disc) :
    ∃ (Q : ℝ) (w : E), 0 < Q ∧ ‖w‖ < 1 ∧ Q⁻¹ ≤ 1+2*⟪w,scaled a⟫+‖scaled a‖^2 ∧
      ∀ η : S, ratio a x η = P w η / √Q := by
  let u := (core (scaled a))⁻¹ • (scaled x-scaled a)
  have h := core_pos (scaled_lt a)
  have he : scaled x = scaled a + core (scaled a) • u := by
    unfold u; rw [smul_inv_smul₀ h.ne', add_sub_cancel]
  have hn : 0 < numerator (scaled a) u := by
    rw [← num_eq (scaled_lt a), ← he]
    exact div_pos (core_pos (scaled_lt x)) h
  obtain ⟨Q,w,hQ,hw,hq,hn',hd⟩ := new_center hn
  refine ⟨Q,w,hQ,hw,hq,fun η => ?_⟩
  rw [ratio_eq he, hn', hd, Real.sqrt_mul hQ.le, Real.sqrt_sq (norm_nonneg _), mul_pow,
    pow_succ (√Q) 2, Real.sq_sqrt hQ.le, P]
  rw [mul_assoc, mul_div_mul_left _ _ hQ.ne', mul_comm (√Q), div_mul_eq_div_div]

end Dipole.Newton
