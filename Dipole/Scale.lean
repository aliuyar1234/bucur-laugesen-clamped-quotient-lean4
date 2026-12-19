module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Scales in §1 and the maximization in §4.4. All powers with a real
exponent are `Real.rpow`. In particular no rounding of `3 - t^3` occurs. -/

@[expose] public section
noncomputable section
namespace Dipole

def L : ℝ := 1 + 1 / 10^8
def H : ℝ := 3 / (2 * L)
def k : ℝ := 3 * H / 2
def dStar (t : ℝ) : ℝ := t^3 / k
def W (t : ℝ) : ℝ := dStar t ^ (t^3)
def upper (t : ℝ) : ℝ := W t * (1 - t^3 + t^3 / 10^10)
def lower (t : ℝ) : ℝ := W t * (1 - t^3 + t^3 / 10^9)

structure Small (t : ℝ) : Prop where
  pos : 0 < t
  tiny : t ≤ 1 / 10^100

lemma H_bounds : 1 < H ∧ H < 3 / 2 := by norm_num [H, L]
lemma k_bounds : 2 < k ∧ k < 3 := by norm_num [k, H, L]

namespace Small

variable {t : ℝ} (h : Small t)
include h

lemma le : t ≤ 1 / 1000 := by linarith only [h.tiny]

lemma sq : t^2 ≤ 1 / 10^6 := by
  exact (pow_le_pow_left₀ h.pos.le h.le 2).trans (by norm_num)

lemma cube : t^3 ≤ 1 / 10^100 := by
  exact (pow_le_of_le_one h.pos.le (by linarith only [h.le]) (by decide : 3 ≠ 0)).trans h.tiny

lemma cube_le_sq : t^3 ≤ t^2 / 2 := by
  nlinarith only [mul_le_mul_of_nonneg_right h.le (sq_nonneg t)]

lemma d_bounds : t^4 / 2 ≤ dStar t ∧ 0 < dStar t ∧ dStar t ≤ t^3 := by
  have ht := h.pos
  have hk : 0 < k := by linarith only [k_bounds.1]
  unfold dStar
  refine ⟨(div_le_div_iff₀ (by norm_num) hk).2 ?_, by positivity, ?_⟩
  · have htk : t * k ≤ 2 := (mul_le_mul h.le k_bounds.2.le hk.le (by norm_num)).trans
      (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left htk (show 0 ≤ t^3 by positivity)]
  · rw [div_le_iff₀ hk]
    exact le_mul_of_one_le_right (by positivity) (by linarith only [k_bounds.1])

lemma cutoff : 1 - t^2 / 2 ≤ (t^4 / 2) ^ (t^3) := by
  have ht := h.pos
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 / (10 * t) by positivity)
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by norm_num) ht.ne'] at hl
  have h10 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have logBound : -(1 / 2) ≤ t * Real.log (t^4 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    have hlt := mul_le_mul_of_nonneg_left hl ht.le
    rw [mul_sub t (1 / _), show t * (1 / (10 * t)) = 1 / 10 by field_simp] at hlt
    linarith only [hlt, mul_le_mul_of_nonneg_left h10 ht.le,
      mul_le_mul_of_nonneg_left h2 ht.le, h.le, ht]
  rw [Real.rpow_def_of_pos (by positivity)]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left logBound (sq_nonneg t)]

lemma weight : 1 - t^2 / 2 ≤ W t ∧ W t ≤ 1 := by
  have ht := h.pos
  exact ⟨h.cutoff.trans (Real.rpow_le_rpow (by positivity) h.d_bounds.1 (by positivity)),
    Real.rpow_le_one h.d_bounds.2.1.le
      (h.d_bounds.2.2.trans (by linarith only [h.cube])) (by positivity)⟩

lemma weight_half : 1 / 2 ≤ W t := by linarith only [h.weight.1, h.sq]

lemma low_score : 1 - t^2 ≤ upper t := by
  have ht := h.pos
  unfold upper
  have aux := mul_le_mul_of_nonneg_left h.weight.2 (show 0 ≤ t^3 by positivity)
  linarith only [h.weight.1, aux, h.cube_le_sq,
    mul_nonneg (show 0 ≤ W t by linarith only [h.weight_half]) (show 0 ≤ t^3 by positivity)]

lemma gap : upper t < lower t := by
  have ht := h.pos
  apply mul_lt_mul_of_pos_left _ (show 0 < W t by linarith only [h.weight_half])
  linarith only [show 0 < t^3 by positivity]

lemma optimize {r : ℝ} (hr : 0 ≤ r) (hrk : k*r ≤ 1) :
    (1 - k*r) * r ^ (t^3) + 10^27 * t^4 ≤ upper t := by
  have ht := h.pos
  have hd := h.d_bounds.2.1
  have he : 0 < t^3 := by positivity
  have hk : 0 < k := by linarith only [k_bounds.1]
  have tangent := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ r / dStar t - 1 by linarith only [div_nonneg hr hd.le]) he.le
    (show t^3 ≤ 1 by linarith only [h.cube])
  rw [add_sub_cancel, Real.div_rpow hr hd.le, div_le_iff₀ (by positivity),
    show 1 + t^3 * (r / dStar t - 1) = 1 - t^3 + k*r by
      unfold dStar
      field_simp
      ring] at tangent
  have main : (1 - k*r) * r ^ (t^3) ≤ W t * (1 - t^3 + (t^3)^2 / 4) := by
    refine (mul_le_mul_of_nonneg_left tangent (sub_nonneg.mpr hrk)).trans ?_
    change (1 - k*r) * ((1 - t^3 + k*r) * W t) ≤ _
    rw [← mul_assoc, mul_comm _ (W t)]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [h.weight_half])
    nlinarith only [sq_nonneg (k*r - t^3/2)]
  have smallError : 10^27 * t^4 ≤ W t * t^3 / (2 * 10^10) := by
    linarith only [mul_le_mul_of_nonneg_right h.tiny he.le,
      mul_le_mul_of_nonneg_right h.weight_half he.le, he]
  have quadError : W t * (t^3)^2 / 4 ≤ W t * t^3 / (2 * 10^10) := by
    have hwt : 0 ≤ W t * t^3 := mul_nonneg (by linarith only [h.weight_half]) he.le
    linarith only [mul_le_mul_of_nonneg_left h.cube hwt, hwt]
  unfold upper
  linarith only [main, smallError, quadError]

end Small
end Dipole
