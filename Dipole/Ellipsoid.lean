module

public import Dipole.Laws

/-! A fixed ellipsoid of revolution. The estimates below put the support of
the smooth competitor strictly in this set, without locating a free boundary. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set
open scoped ContDiff RealInnerProductSpace Topology

def τ : ℝ := 1 / 10^6
def Gap (d : ℝ) := d ∈ Icc (0:ℝ) (1/10^18)
def shift (d : ℝ) := (d/2) • axis
def height (x : E) := ⟪x, axis⟫
def stretch : ℝ := 1 + 5*τ/18
def Ω := {x : E | ‖x‖^2 + (stretch^6-1)*(height x)^2 < stretch^2}
def factor (x : E) := 1 + τ*(7/10+(5*height x^2 - 3*‖x‖^2)/2)
def poly (d : ℝ) (x : E) := d * height x * factor x
def level (s d : ℝ) (x : E) :=
  (radius s (shift d) x * radius s (shift (-d)) x *
    ((radius s (shift d) x + radius s (shift (-d)) x)/2))⁻¹ - factor x

lemma gap_star {t : ℝ} (ht : Small t) : Gap (dStar t) :=
  ⟨ht.d_bounds.2.1.le, ht.d_bounds.2.2.trans (by linarith only [ht.cube])⟩

lemma height_le (x : E) : |height x| ≤ ‖x‖ := by
  simpa [height] using abs_real_inner_le_norm x axis

lemma norm_shift (s : ℝ) : ‖shift s‖ = |s|/2 := by simp [shift, norm_smul]

lemma pole_gap {d : ℝ} (hd : Gap d) : dist (shift d) (shift (-d)) = d := by
  rw [dist_eq_norm_sub, shift, shift, ← sub_smul, show d/2 - -d/2 = d by ring,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hd.1, norm_axis, mul_one]

lemma pole_sq (x : E) (s : ℝ) : (dist x (shift s))^2 = ‖x‖^2 - s*height x + s^2/4 := by
  rw [dist_eq_norm_sub, norm_sub_sq_real, norm_shift, div_pow, sq_abs, shift,
    real_inner_smul_right, height]
  ring

lemma stretch_pos : 0 < stretch := by norm_num [stretch, τ]
lemma height_smooth : Smooth height := contDiff_id.inner ℝ contDiff_const
lemma height_eq (x : E) : height x = x 2 := coord_e x 2

theorem Ω_open : IsOpen Ω := by unfold Ω height; apply isOpen_lt <;> fun_prop
theorem Ω_nonempty : Ω.Nonempty := ⟨0, by simp [Ω, height, stretch, τ]; norm_num⟩

lemma Ω_sub : Ω ⊆ ball 0 (101/100) := by
  intro x hx
  rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  change ‖x‖^2 + _ < _ at hx
  unfold stretch τ at hx
  linarith only [hx, sq_nonneg (height x)]

theorem Ω_bounded : Bornology.IsBounded Ω := isBounded_ball.subset Ω_sub

theorem Ω_volume : volume Ω = volume (ball (0:E) 1) := by
  let w : Fin 3 → ℝ := ![stretch⁻¹, stretch⁻¹, stretch^2]
  let A := Matrix.toEuclideanLin (Matrix.diagonal w)
  have hd : LinearMap.det A = 1 := by
    unfold A
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal,
      Fin.prod_univ_three]
    norm_num [w, stretch, τ]
  have eq : Ω = A ⁻¹' ball 0 1 := by
    ext x
    have ha (i : Fin 3) : A x i = w i * x i := Matrix.mulVec_diagonal w x.ofLp i
    have he : ‖A x‖^2 * stretch^2 = ‖x‖^2 + (stretch^6-1)*(height x)^2 := by
      have hs := stretch_pos
      simp only [← squares, Fin.sum_univ_three, ha, height_eq]
      norm_num [w]
      field_simp
      ring
    simp only [Ω, mem_ofPred_eq, mem_preimage, mem_ball, dist_zero_right, ← he]
    rw [mul_lt_iff_lt_one_left (pow_pos stretch_pos 2), ← one_pow 2 (M := ℝ),
      sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  rw [eq, Measure.addHaar_preimage_linearMap volume (hd ▸ one_ne_zero), hd]
  simp

lemma factor_smooth : Smooth factor := by
  have hn : Smooth (fun x : E => ‖x‖^2) := contDiff_id.norm_sq ℝ
  have hh := height_smooth
  unfold factor Smooth at *
  fun_prop

lemma level_smooth {s : ℝ} (hs : 0 < s) (d : ℝ) : Smooth (level s d) := by
  have a := radius_smooth hs (shift d)
  have b := radius_smooth hs (shift (-d))
  refine (((a.mul b).mul ((a.add b).div_const 2)).inv ?_).sub factor_smooth
  intro x
  have h := radius_pos hs (shift d) x
  have k := radius_pos hs (shift (-d)) x
  dsimp
  positivity

lemma level_eq {s : ℝ} (hs : 0 < s) (d : ℝ) (x : E) :
    d*height x * level s d x = Z (soft s) (shift d) (shift (-d)) x - poly d x := by
  have h := radius_pos hs (shift d) x
  have k := radius_pos hs (shift (-d)) x
  have diff : radius s (shift (-d)) x ^ 2 - radius s (shift d) x ^ 2 = 2*d*height x := by
    rw [radius_sq, radius_sq, ← dist_eq_norm_sub, ← dist_eq_norm_sub, pole_sq, pole_sq]
    ring
  unfold level Z soft poly
  rw [mul_sub, sub_left_inj]
  field_simp
  linarith only [diff]

private lemma support_scalar {q y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ q) (hq : q ≤ (101/100:ℝ)^2)
    (h : stretch^2 ≤ q + (stretch^6-1)*y) :
    99/100 ≤ q ∧ 0 < 1+τ*(7/10+(5*y-3*q)/2) ∧
    1 < (1+3/2*(q-1)-1/10^15) * (1+τ*(7/10+(5*y-3*q)/2)) := by
  have q₀ : 1 - 3*τ ≤ q := by unfold stretch τ at *; linarith only [h, hy', hq]
  let b := 7/10+(5*y-3*q)/2
  have hb : -2 ≤ b ∧ b ≤ 2 := by unfold b; constructor <;> linarith only [hy, hy', hq]
  have pos : 0 < 1+τ*b := by unfold τ; linarith only [hb.1]
  refine ⟨by unfold τ at q₀; linarith, pos, ?_⟩
  change 1 < _ * (1+τ*b)
  have lo : 1+3/2*(q-1)-1/10^15 ≥ 1 - 5*τ := by unfold τ at *; linarith only [q₀]
  by_cases hh : q ≤ 1 + 3*τ
  · have hi : 1+3/2*(q-1)-1/10^15 ≤ 1 + 5*τ := by unfold τ at *; linarith only [hh]
    have cross := neg_le_abs ((3/2*(q-1)-1/10^15)*b)
    rw [abs_mul] at cross
    have prod := mul_le_mul (show |3/2*(q-1)-1/10^15| ≤ 5*τ by
      exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩) (abs_le.mpr hb)
      (abs_nonneg _) (by norm_num [τ])
    unfold b stretch τ at *
    linarith only [h, cross, prod, hq, hy']
  · have l : 1+3*τ ≤ 1+3/2*(q-1)-1/10^15 := by unfold τ at *; linarith only [hh]
    have lb : 1-2*τ ≤ 1+τ*b := by unfold τ; linarith only [hb.1]
    exact lt_of_lt_of_le (by norm_num [τ] : 1 < (1+3*τ)*(1-2*τ))
      (mul_le_mul l lb (by norm_num [τ]) (by unfold τ at lo; linarith only [lo]))

theorem level_neg {x : E} {d : ℝ} (hd : Gap d) (s : ℝ) (hx : x ∉ Ω) (hr : ‖x‖ ≤ 101/100) :
    level s d x < 0 := by
  have hq := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hz := pow_le_pow_left₀ (abs_nonneg _) (height_le x) 2
  rw [sq_abs] at hz
  obtain ⟨hq0, hp, h⟩ := support_scalar (sq_nonneg _) hz hq (not_lt.mp hx)
  let m := ‖x‖ - d/2
  have hm : 0 < m := by unfold m; nlinarith only [hd.2, norm_nonneg x, hq0]
  have hb (c : ℝ) (hc : |c| = d) : m ≤ radius s (shift c) x := by
    have tri := dist_triangle x (shift c) 0
    rw [dist_zero_right, dist_zero_right, norm_shift, hc, dist_eq_norm_sub] at tri
    unfold m radius
    refine le_trans (by linarith only [tri] : ‖x‖ - d/2 ≤ ‖x-shift c‖) ?_
    exact Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr (by linarith only [sq_nonneg s])
  have ha := hb d (abs_of_nonneg hd.1)
  have hc := hb (-d) (by rw [abs_neg, abs_of_nonneg hd.1])
  have av : m ≤ (radius s (shift d) x + radius s (shift (-d)) x)/2 := by linarith only [ha,hc]
  have il : 1+3/2*(‖x‖^2-1)-1/10^15 ≤ m*m*m := by
    have hs : ‖x‖^2-m^2 ≤ 1/10^16 := by
      rw [sq_sub_sq, mul_comm]
      refine le_trans (mul_le_mul (show ‖x‖-m ≤ 1/10^18 by unfold m; linarith only [hd.2])
        (show ‖x‖+m ≤ 3 by unfold m; linarith only [hr, hd.1]) (by positivity) (by norm_num))
        (by norm_num)
    linarith only [hs, mul_nonneg (sq_nonneg (m-1)) (show 0 ≤ m+1/2 by linarith only [hm])]
  have den := mul_le_mul (mul_le_mul ha hc hm.le (hm.trans_le ha).le) av hm.le
    (mul_pos (hm.trans_le ha) (hm.trans_le hc)).le
  rw [level, sub_neg, inv_lt_iff_one_lt_mul₀ ((by positivity : 0 < m*m*m).trans_le den)]
  exact h.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (il.trans den) hp.le)

end Dipole.Newton
