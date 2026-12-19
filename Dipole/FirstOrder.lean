module

public import Dipole.Inversion

/-! First variation of the kernel ratio. The scalar proof uses only the
exact remainder in the expansion of b³ as a function of b² at 1. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open Real
open scoped RealInnerProductSpace

private lemma denominator_error {d B m : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/100)
    (hB : |B| ≤ 2) (hm : 0 ≤ m) (hm' : m ≤ 4) :
    let b := √(1-2*d*B+d^2*m)
    1/2 ≤ b^3 ∧ 0 ≤ b^3-(1-3*d*B) ∧ b^3-(1-3*d*B) ≤ 100*d^2 := by
  let b := √(1-2*d*B+d^2*m)
  have hq : |(1-2*d*B+d^2*m)-1| ≤ 5*d := by
    apply abs_le.mpr
    constructor <;> linarith only [hd, mul_le_mul_of_nonneg_left hd' hd,
      mul_le_mul_of_nonneg_left hm' (sq_nonneg d), mul_nonneg (sq_nonneg d) hm,
      mul_le_mul_of_nonneg_left (abs_le.mp hB).1 hd, mul_le_mul_of_nonneg_left (abs_le.mp hB).2 hd]
  have hb : 0 ≤ b := sqrt_nonneg _
  have he : b^2 = 1-2*d*B+d^2*m := sq_sqrt (by linarith only [(abs_le.mp hq).1, hd'])
  rw [← he, show b^2-1 = (b-1)*(b+1) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ b+1 by linarith)] at hq
  have herr : |b-1| ≤ 5*d := (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ b+1)).trans hq
  have hlo : 9/10 ≤ b := by linarith only [(abs_le.mp herr).1, hd']
  have hhi : b+1/2 ≤ 2 := by linarith only [(abs_le.mp herr).2, hd']
  have hi : (b-1)^2 * (b+1/2) ≤ (5*d)^2 * 2 := by
    apply mul_le_mul _ hhi (by linarith) (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) herr 2
  refine ⟨by change 1/2 ≤ b^3; linarith only [pow_le_pow_left₀ (by norm_num) hlo 3], ?_⟩
  change 0 ≤ b^3-(1-3*d*B) ∧ b^3-(1-3*d*B) ≤ _
  constructor
  · linarith only [he, mul_nonneg (sq_nonneg d) hm,
      mul_nonneg (sq_nonneg (b-1)) (show 0 ≤ b+1/2 by linarith)]
  · linarith only [he, hi, mul_le_mul_of_nonneg_left hm' (sq_nonneg d), sq_nonneg d]

private lemma expansion {d u z k m : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/100)
    (hu : |u| ≤ 1) (hz : |z| ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 4) :
    |(1-2*d*u-k*d^2)/(√(1-2*d*(z+u)+d^2*m))^3 - (1+d*(3*z+u))| ≤ 500*d^2 := by
  have hB : |z+u| ≤ 2 := by linarith only [abs_add_le z u, hz, hu]
  have hA : |3*z+u| ≤ 4 := by
    apply abs_le.mpr; constructor <;> linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2,
      (abs_le.mp hz).1, (abs_le.mp hz).2]
  have hAB : |(3*z+u)*(z+u)| ≤ 8 := by
    rw [abs_mul]; linarith only [mul_le_mul hA hB (abs_nonneg _) (by norm_num)]
  let b := √(1-2*d*(z+u)+d^2*m)
  let T := 1+d*(3*z+u)
  have ht : 0 ≤ T ∧ T ≤ 2 := by
    unfold T
    constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hA).1 hd,
      mul_le_mul_of_nonneg_left (abs_le.mp hA).2 hd, hd']
  obtain ⟨h,lo,hi⟩ := denominator_error hd hd' hB hm hm'
  have hp : 0 < b^3 := lt_of_lt_of_le (by norm_num) h
  change |(1-2*d*u-k*d^2)/b^3 - T| ≤ _
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have pos := mul_nonneg ht.1 lo
  have high := mul_le_mul ht.2 hi lo (by norm_num)
  unfold T b at *
  apply abs_le.mpr
  constructor <;> linarith only [pos, high, mul_le_mul_of_nonneg_left h (sq_nonneg d),
    mul_le_mul_of_nonneg_left (abs_le.mp hAB).1 (sq_nonneg d),
    mul_le_mul_of_nonneg_left (abs_le.mp hAB).2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left hk' (sq_nonneg d), mul_nonneg (sq_nonneg d) hk, sq_nonneg d]

def stepSize (a b : Disc) := dist a b / (L * core (scaled a))

lemma step_bounds (a b : Disc) : 0 ≤ stepSize a b ∧ stepSize a b ≤ 10^8*dist a b := by
  have hc : 1/10^8 ≤ L * core (scaled a) := (scaled_core a).trans
    (le_mul_of_one_le_left (core_pos (scaled_lt a)).le L_gt.le)
  have h0 : 0 < L * core (scaled a) := by linarith only [hc]
  unfold stepSize
  refine ⟨by positivity, (div_le_iff₀ h0).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hc (dist_nonneg (x := a) (y := b))]

theorem first_order {a b : Disc} (hd : dist a b ≤ 1/10^12) {v : E} (hv : ‖v‖ = 1)
    (he : (b:E)-(a:E) = dist a b • v) (η : S) :
    |ratio a b η - (1+stepSize a b*(3*⟪(η:E),v⟫+⟪v,scaled a⟫))| ≤ 10^20*(dist a b)^2 := by
  let d := stepSize a b
  have h := core_pos (scaled_lt a)
  have hL := L_pos
  have hs : scaled b = scaled a + core (scaled a) • (d • v) := by
    rw [← sub_eq_iff_eq_add']
    conv => lhs; unfold scaled
    rw [← smul_sub, he, smul_smul, smul_smul]
    apply congrArg (· • v)
    unfold d stepSize
    field_simp
  obtain ⟨h0,h1⟩ := step_bounds a b
  have ha : |⟪v,scaled a⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    (by rw [hv, one_mul]; exact (scaled_lt a).le)
  have hz : |⟪(η:E),v⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [hv, unit_norm, one_mul])
  have hm : ‖(η:E)+scaled a‖^2 ≤ 4 := by
    have h' : ‖(η:E)+scaled a‖ ≤ 2 := (norm_add_le _ _).trans
      (by rw [unit_norm]; linarith only [scaled_lt a])
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h' 2]
  have h' := expansion h0 (by linarith only [hd,h1]) ha hz h.le
    (by unfold core; linarith only [sq_nonneg ‖scaled a‖]) (sq_nonneg _) hm
  rw [ratio_eq hs, numerator, denominator, real_inner_smul_left, real_inner_smul_left,
    inner_add_right, real_inner_comm (η:E) v, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    hv, mul_one, ← mul_assoc, ← mul_assoc (2:ℝ)]
  exact h'.trans (by linarith only [pow_le_pow_left₀ h0 h1 2, sq_nonneg (dist a b)])

end Dipole.Newton
