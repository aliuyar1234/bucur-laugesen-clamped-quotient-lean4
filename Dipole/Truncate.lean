module

public import Dipole.Cut

/-! The only term in the Laplacian created by the convex cutoff has the
sign of the height. This yields an upper bound using a half-space integral. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Set Real Filter InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace Topology

variable {s d : ℝ} {f g : E → ℝ}

lemma D_height (v x : E) : D v height x = height v := D_inner axis v x

lemma D_line (d : ℝ) (hf : Smooth f) (v x : E) :
    D v (fun y => d*height y * f y) x = d*height v * f x + d*height x * D v f x := by
  rw [D_mul (show Smooth (fun y => d*height y) from contDiff_const.mul height_smooth) hf,
    D_mul contDiff_const height_smooth, D_const, D_height, zero_mul, zero_add]

private lemma second (d : ℝ) (hf : Smooth f) (v x : E) :
    D v (D v (fun y => d*height y * f y)) x =
    2*d*height v * D v f x + d*height x * D v (D v f) x := by
  have a : Smooth (fun y => d*height v * f y) := contDiff_const.mul hf
  have b : Smooth (fun y => d*height y * D v f y) := (contDiff_const.mul height_smooth).mul (smooth_D hf v)
  rw [funext (D_line d hf v), D_add a b, D_mul contDiff_const hf, D_const, D_line d (smooth_D hf v)]
  ring

private lemma D_factor (v x : E) :
    D v factor x = τ*(5*height v*height x - 3*⟪x,v⟫) := by
  have a : Smooth (fun y => 5*height y^2) := contDiff_const.mul (height_smooth.pow 2)
  have b' : Smooth (fun y : E => ‖y-0‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have b : Smooth (fun y : E => 3*‖y-0‖^2) := contDiff_const.mul b'
  have c : Smooth (fun y : E => 7/10+(5*height y^2 - 3*‖y-0‖^2)*(2:ℝ)⁻¹) :=
    contDiff_const.add ((a.sub b).mul contDiff_const)
  have eq : factor = fun y => 1+τ*(7/10+(5*height y^2 - 3*‖y-0‖^2)*(2:ℝ)⁻¹) := by
    ext y; simp [factor, div_eq_mul_inv]
  rw [eq, D_add contDiff_const (show Smooth (fun y => τ*_)
    from contDiff_const.mul c), D_mul contDiff_const c,
    D_add contDiff_const (show Smooth (fun y => (5*height y^2-3*‖y-0‖^2)*(2:ℝ)⁻¹)
    from (a.sub b).mul contDiff_const), D_mul (a.sub b) contDiff_const, D_sub a b,
    D_mul contDiff_const (height_smooth.pow 2), D_mul contDiff_const b', D_dist,
    D_pow height_smooth, D_height]
  simp only [D_const, sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma D2_factor (v x : E) :
    D v (D v factor) x = τ*(5*height v^2-3*‖v‖^2) := by
  have lin : Smooth (fun y => ⟪y,v⟫) := contDiff_id.inner ℝ contDiff_const
  have a : Smooth (fun y => 5*height v*height y) := contDiff_const.mul height_smooth
  have b : Smooth (fun y => 3*⟪y,v⟫) := contDiff_const.mul lin
  rw [funext (D_factor v), D_mul contDiff_const (a.sub b), D_sub a b,
    D_mul contDiff_const height_smooth, D_mul contDiff_const lin, D_height, D_inner,
    real_inner_self_eq_norm_sq]
  simp only [D_const]
  ring

lemma poly_smooth (d : ℝ) : Smooth (poly d) :=
  (contDiff_const.mul height_smooth).mul factor_smooth

theorem harmonic_cubic (d : ℝ) (x : E) : Δ (poly d) x = 0 := by
  rw [lap_eq (poly_smooth d)]
  change (∑ i, D (e i) (D (e i) (fun y => d*height y * factor y)) x) = 0
  simp only [second d factor_smooth, D2_factor, D_factor, nn_e, coord_e, Fin.sum_univ_three]
  norm_num [height_eq, e, EuclideanSpace.single, PiLp.single_apply]
  ring

private lemma lap_diff (hf : Smooth f) (hg : Smooth g) (x : E) :
    Δ (fun y => f y - g y) x = Δ f x - Δ g x := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
  exact (hf.of_le h2).contDiffAt.laplacian_sub (hg.of_le h2).contDiffAt

theorem lap_linear_level (hs : 0 < s) (d : ℝ) (x : E) :
    Δ (fun y => d*height y * level s d y) x = charge s (shift (-d)) x - charge s (shift d) x := by
  have a := soft_smooth hs (shift d)
  have b := soft_smooth hs (shift (-d))
  rw [funext (level_eq hs d)]
  unfold Z
  rw [lap_diff (show Smooth (fun y => soft s (shift d) y-soft s (shift (-d)) y) from a.sub b)
    (poly_smooth d), lap_diff a b, lap_soft hs, lap_soft hs, harmonic_cubic]
  ring

private lemma lap_chain (hs : 0 < s) (d : ℝ) (x : E) :
    Δ (raw s d) x = deriv (φ s) (level s d x) * (charge s (shift (-d)) x - charge s (shift d) x)
      + height x * (d * deriv (deriv (φ s)) (level s d x) * ∑ i, (D (e i) (level s d) x)^2) := by
  have hf := level_smooth hs d
  have hc := φ_smooth s
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have hcomp : Smooth (fun y => φ s (level s d y)) := hc.comp hf
  have hcomp' : Smooth (fun y => deriv (φ s) (level s d y)) := hc'.comp hf
  have hlin : Smooth (fun y => d*height y*level s d y) := (contDiff_const.mul height_smooth).mul hf
  rw [lap_eq (raw_smooth hs d), ← lap_linear_level hs d, lap_eq hlin]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold raw
  rw [second d hcomp, second d hf, funext (D_comp hf hc (e i)),
    D_mul hcomp' (smooth_D hf _), D_comp hf hc']
  ring

def side (x : E) : ℝ := if 0 < height x then 1 else -1

lemma side_abs (x : E) : |side x| = 1 := by unfold side; split <;> norm_num

private lemma scalar_abs {a b h A B : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |a*(B-A)+h*b| ≤ 2*(A+B) + (if 0 < h then 1 else -1)*(a*(B-A)+h*b) := by
  have l := mul_le_of_le_one_left hA ha'
  have r := mul_le_of_le_one_left hB ha'
  split
  · rename_i ht
    apply abs_le.mpr
    constructor <;> linarith only [hA,hB,l,mul_nonneg ha hB,mul_nonneg ht.le hb]
  · rename_i ht
    apply abs_le.mpr
    constructor <;> linarith only [hA,hB,r,mul_nonneg ha hA,mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hb]

theorem lap_estimate (hs : 0 < s) (hd : Gap d) (x : E) :
    |Δ (test s d) x| ≤ 2*(charge s (shift d) x+charge s (shift (-d)) x)+side x*Δ (test s d) x := by
  by_cases h : x ∈ tsupport (Δ (test s d))
  · have h' := Ω_sub (test_support hs hd (lap_support _ h))
    rw [mem_ball, dist_zero_right] at h'
    rw [(laplacian_congr_nhds (test_eq h' s d)).eq_of_nhds, lap_chain hs]
    exact scalar_abs (φ_slope hs _).1 (φ_slope hs _).2
      (mul_nonneg (mul_nonneg hd.1 (φ_convex hs _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (charge_nn _ _ _) (charge_nn _ _ _)
  · rw [image_eq_zero_of_notMem_tsupport h, abs_zero, mul_zero, add_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (charge_nn _ _ _) (charge_nn _ _ _))

end Dipole.Newton
