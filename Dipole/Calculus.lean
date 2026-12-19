module

public import Dipole.Potential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Coordinate derivatives, compact support and Green's identity on ℝ³. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Set InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace Topology

abbrev Smooth (f : E → ℝ) := ContDiff ℝ ∞ f
def e (i : Fin 3) : E := EuclideanSpace.single i 1
def D (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

@[simp] lemma nn_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]
@[simp] lemma coord_e (x : E) (i : Fin 3) : ⟪x, e i⟫ = x i := by
  simp [e, EuclideanSpace.inner_single_right]

lemma squares (x : E) : ∑ i, (x i)^2 = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

variable {f g : E → ℝ} {x : E}

lemma smooth_D (hf : Smooth f) (v : E) : Smooth (D v f) :=
  (hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).clm_apply contDiff_const

lemma D_support (v : E) (f : E → ℝ) : tsupport (D v f) ⊆ tsupport f := by
  apply (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx h
  apply hx
  simp [D, h]

lemma compact_D (hs : HasCompactSupport f) (v : E) : HasCompactSupport (D v f) :=
  IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (D_support _ _)

lemma lap_eq (hf : Smooth f) (x : E) : Δ f x = ∑ i, D (e i) (D (e i) f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun _ _)]
  apply Finset.sum_congr rfl
  intro i _
  have h := (hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiable (by simp) x
  rw [iteratedFDeriv_two_apply]
  unfold D
  simp [fderiv_clm_apply h (differentiableAt_const _), e]

lemma smooth_lap (hf : Smooth f) : Smooth (Δ f) := by
  rw [show Δ f = fun x => ∑ i, D (e i) (D (e i) f) x from funext (lap_eq hf)]
  exact ContDiff.sum (fun _ _ => smooth_D (smooth_D hf _) _)

lemma lap_support (f : E → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have hh : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  apply hx
  simpa using (laplacian_congr_nhds hh).eq_of_nhds

lemma compact_lap (hs : HasCompactSupport f) : HasCompactSupport (Δ f) :=
  IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (lap_support _)

lemma int_mul (hf : Smooth f) (hs : HasCompactSupport f) (hg : Smooth g) :
    Integrable (fun x => f x * g x) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right

lemma parts (hf : Smooth f) (hs : HasCompactSupport f) (hg : Smooth g) (v : E) :
    (∫ x, f x * D v g x) = -∫ x, D v f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_mul (smooth_D hf v) (compact_D hs v) hg) (int_mul hf hs (smooth_D hg v))
    (int_mul hf hs hg) (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

theorem green (hf : Smooth f) (hs : HasCompactSupport f) (hg : Smooth g) :
    (∫ x, Δ f x * g x) = ∫ x, f x * Δ g x := by
  simp_rw [lap_eq hf, lap_eq hg, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [parts hf hs (smooth_D hg _), parts (smooth_D hf _) (compact_D hs _) hg, neg_neg]
  · exact fun i _ => int_mul hf hs (smooth_D (smooth_D hg _) _)
  · exact fun i _ => int_mul (smooth_D (smooth_D hf _) _) (compact_D (compact_D hs _) _) hg

lemma integral_lap_zero (hf : Smooth f) (hs : HasCompactSupport f) : (∫ x, Δ f x) = 0 := by
  simpa using green hf hs (g := fun _ => 1) contDiff_const

lemma D_eq (hf : Smooth f) {v : E} {d : ℝ} (h : HasLineDerivAt ℝ f d x v) :
    D v f x = d := ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).unique h

lemma D_add (hf : Smooth f) (hg : Smooth g) (v : E) (x : E) :
    D v (fun x => f x + g x) x = D v f x + D v g x := by
  simp [D, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

lemma D_sub (hf : Smooth f) (hg : Smooth g) (v : E) (x : E) :
    D v (fun x => f x - g x) x = D v f x - D v g x := by
  simp [D, fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

@[simp] lemma D_const (c : ℝ) (v x : E) : D v (fun _ => c) x = 0 := by simp [D]

lemma D_mul (hf : Smooth f) (hg : Smooth g) (v : E) (x : E) :
    D v (fun x => f x * g x) x = D v f x * g x + f x * D v g x := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).mul
    ((hg.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  apply D_eq (hf.mul hg)
  simpa [HasLineDerivAt, D] using! h

lemma D_comp (hf : Smooth f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) (x : E) :
    D v (fun x => φ (f x)) x = deriv φ (f x) * D v f x := by
  apply D_eq (hφ.comp hf)
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  change HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f x) 0 at h
  simpa [HasLineDerivAt] using! ((hφ.differentiable (by simp) _).hasDerivAt.comp 0 h)

lemma D_inner (w v x : E) : D v (fun y : E => ⟪y,w⟫) x = ⟪v,w⟫ := by
  apply D_eq (contDiff_id.inner ℝ contDiff_const)
  have h : HasDerivAt (fun t : ℝ => ⟪x,w⟫ + t*⟪v,w⟫) ⟪v,w⟫ 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪v,w⟫).const_add ⟪x,w⟫
  simpa [HasLineDerivAt, inner_add_left, real_inner_smul_left] using h

lemma D_dist (a v x : E) : D v (fun y : E => ‖y-a‖^2) x = 2*⟪x-a,v⟫ := by
  apply D_eq ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have h : HasDerivAt (fun t : ℝ => x + t • v - a) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).sub_const a
  simpa [HasLineDerivAt] using h.norm_sq

end Dipole.Newton
