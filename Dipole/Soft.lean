module

public import Dipole.Calculus

/-! The softened point pole and its nonnegative source of mass 4π. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Set Real Laplacian Filter
open scoped ContDiff RealInnerProductSpace Topology

def radius (s : ℝ) (a x : E) := √(‖x-a‖^2+s^2)
def soft (s : ℝ) (a x : E) := (radius s a x)⁻¹
def charge (s : ℝ) (a x : E) := 3*s^2*(soft s a x)^5

variable {s : ℝ}

lemma radius_pos (hs : 0 < s) (a x : E) : 0 < radius s a x := by unfold radius; positivity

lemma radius_sq (s : ℝ) (a x : E) : radius s a x ^ 2 = ‖x-a‖^2+s^2 :=
  sq_sqrt (by positivity)

lemma radius_smooth (hs : 0 < s) (a : E) : Smooth (radius s a) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt
    (fun x => by dsimp; positivity)

lemma soft_smooth (hs : 0 < s) (a : E) : Smooth (soft s a) :=
  (radius_smooth hs a).inv fun x => (radius_pos hs a x).ne'

lemma soft_nonneg (s : ℝ) (a x : E) : 0 ≤ soft s a x := by unfold soft radius; positivity

lemma charge_nn (s : ℝ) (a x : E) : 0 ≤ charge s a x :=
  mul_nonneg (by positivity) (pow_nonneg (soft_nonneg _ _ _) _)

lemma D_soft (hs : 0 < s) (a v x : E) :
    D v (soft s a) x = -⟪x-a,v⟫ * (soft s a x)^3 := by
  apply D_eq (soft_smooth hs a)
  have h : HasDerivAt (fun t : ℝ => x + t • v - a) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).sub_const a
  have r : 0 < ‖x + (0:ℝ) • v - a‖^2+s^2 := by positivity
  have g := ((h.norm_sq.add_const (s^2)).sqrt r.ne').inv (Real.sqrt_pos.mpr r).ne'
  unfold HasLineDerivAt soft radius
  convert g using 1
  simp only [zero_smul, add_zero]
  ring

lemma D_pow {f : E → ℝ} (hf : Smooth f) (n : ℕ) (v x : E) :
    D v (fun x => (f x)^n) x = n * (f x)^(n-1) * D v f x := by
  apply D_eq (hf.pow n)
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).pow n
  simpa [HasLineDerivAt, D] using! h

private lemma D2_pole (hs : 0 < s) (a v x : E) :
    D v (D v (soft s a)) x = 3*⟪x-a,v⟫^2*(soft s a x)^5 - ‖v‖^2*(soft s a x)^3 := by
  have coord : Smooth (fun y => ⟪y,v⟫) := contDiff_id.inner ℝ contDiff_const
  have lin : Smooth (fun y => ⟪a,v⟫ - ⟪y,v⟫) :=
    contDiff_const.sub coord
  have eq : D v (soft s a) = fun y => (⟪a,v⟫ - ⟪y,v⟫)*(soft s a y)^3 := by
    ext y
    rw [D_soft hs, inner_sub_left, neg_sub]
  rw [eq, D_mul lin ((soft_smooth hs a).pow 3), D_sub contDiff_const coord,
    D_const, D_inner, D_pow (soft_smooth hs a), D_soft hs, real_inner_self_eq_norm_sq,
    inner_sub_left]
  norm_num
  ring

theorem lap_soft (hs : 0 < s) (a x : E) : Δ (soft s a) x = -charge s a x := by
  rw [lap_eq (soft_smooth hs a)]
  simp only [D2_pole hs, nn_e, coord_e, one_pow, one_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, squares, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (‖x-a‖^2+s^2)*(soft s a x)^5 = (soft s a x)^3 := by
    have h0 := radius_pos hs a x
    rw [← radius_sq, soft]
    field_simp
  unfold charge
  push_cast
  linarith only [h]

private lemma mass_radial (hs : 0 < s) :
    (∫ y in Ioi (0:ℝ), y^2 * (3*s^2*((√(y^2+s^2))⁻¹)^5)) = 1 := by
  let g (x : ℝ) := (x/√(x^2+s^2))^3
  have hder (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt g
      (x^2 * (3*s^2*((√(x^2+s^2))⁻¹)^5)) x := by
    have hr : 0 < x^2+s^2 := by positivity
    have h := hasDerivAt_id' x
    have hn := Real.sqrt_pos.mpr hr
    convert (h.div (((h.pow 2).add_const _).sqrt hr.ne') hn.ne').pow 3 using 1
    norm_num
    field_simp
    nlinarith only [Real.sq_sqrt hr.le]
  have hl : Tendsto g atTop (𝓝 1) := by
    have ta := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul s
    have hh := (((ta.pow 2).const_add 1).sqrt.inv₀ (by norm_num)).pow 3
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have aux : 1 + (s*x⁻¹)^2 = (x^2+s^2)/x^2 := by field_simp
    unfold g
    rw [aux, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le, ← inv_pow, inv_div]
  have eq := integral_Ioi_of_hasDerivAt_of_nonneg' hder (fun x _ => by positivity) hl
  simpa [g] using eq

theorem charge_mass (hs : 0 < s) (a : E) : HasValue volume (charge s a) (4*π) := by
  have h := by_radius a (fun y => 3*s^2*((√(y^2+s^2))⁻¹)^5)
  simp_rw [dist_eq_norm_sub, mass_radial hs, mul_one] at h
  change (∫ x, charge s a x) = 4*π at h
  refine ⟨?_, h⟩
  by_contra h'
  rw [integral_undef h'] at h
  exact (show (0:ℝ) < 4*π by positivity).ne h

lemma soft_le {a x : E} (s : ℝ) (hx : x ≠ a) : soft s a x ≤ N a x := by
  apply inv_anti₀ (dist_pos.mpr hx)
  rw [dist_eq_norm_sub, radius, Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma soft_lim {a x : E} (hx : x ≠ a) :
    Tendsto (fun s : ℝ => soft s a x) (𝓝[>] 0) (𝓝 (N a x)) := by
  have h : Tendsto (fun s : ℝ => radius s a x) (𝓝[>] 0) (𝓝 (dist x a)) := by
    have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h1 := ((h0.pow 2).const_add (‖x-a‖^2)).sqrt
    rw [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg _),
      ← dist_eq_norm_sub] at h1
    exact h1
  exact h.inv₀ (dist_ne_zero.mpr hx)

end Dipole.Newton
