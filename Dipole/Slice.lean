module

public import Dipole.Truncate

/-! Slicing Lebesgue measure by height. The two horizontal integrals vanish,
and the vertical integral is the flux across the equatorial plane. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set Filter Laplacian
open scoped Topology RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 2)
def assemble : ℝ × V ≃ᵐ E :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans (MeasurableEquiv.toLp 2 _))

theorem split_volume : MeasurePreserving assemble :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin 2))).trans
    (((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm _).trans
      (PiLp.volume_preserving_toLp (Fin 3)))

@[simp] lemma height_assemble (z : ℝ) (y : V) : height (assemble (z,y)) = z := height_eq _

lemma norm_assemble_sq (z : ℝ) (y : V) : ‖assemble (z,y)‖^2 = ‖y‖^2 + z^2 := by
  simp only [← squares, Fin.sum_univ_three]
  rw [EuclideanSpace.norm_sq_eq y, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

@[simp] lemma norm_equator (y : V) : ‖assemble (0,y)‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_assemble_sq]
  norm_num

lemma assemble_add (z : ℝ) (y : V) : assemble (z,y) = assemble (0,y) + z • e 2 := by
  ext i
  fin_cases i <;> norm_num [e, EuclideanSpace.single, PiLp.single_apply]
  · rfl
  · rfl
  · exact (zero_add z).symm

lemma assemble_cont : Continuous (fun y : V => assemble (0,y)) := by
  rw [show (fun y : V => assemble (0,y)) = fun y => WithLp.toLp 2 ![y 0,y 1,(0:ℝ)] by
    ext y i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (show Continuous (fun y : V => ![y 0,y 1,(0:ℝ)]) from ?_)
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

variable {f : E → ℝ}

lemma integrable_side (hf : Integrable f) : Integrable (fun x => side x * f x) := by
  refine hf.bdd_mul (c := 1) ?_ (ae_of_all _ fun x => by rw [norm_eq_abs, side_abs])
  exact (Measurable.ite (measurableSet_lt measurable_const height_smooth.continuous.measurable)
    measurable_const measurable_const).aestronglyMeasurable

private lemma sideways {v : E} (hv : height v = 0) (hf : Smooth f) (hs : HasCompactSupport f) :
    (∫ x, side x * D v f x) = 0 := by
  have int : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have int' : Integrable (D v f) :=
    (smooth_D hf v).continuous.integrable_of_hasCompactSupport (compact_D hs v)
  have deriv (x : E) (_ : x ∈ tsupport f) : HasLineDerivAt ℝ side 0 x v := by
    unfold HasLineDerivAt
    have eq (t : ℝ) : height (x+t • v) = height x := by
      unfold height at *
      rw [inner_add_left, real_inner_smul_left, hv, mul_zero, add_zero]
    simp only [side, eq]
    exact hasDerivAt_const _ _
  have g (x : E) (_ : x ∈ tsupport side) : HasLineDerivAt ℝ f (D v f x) x v :=
    (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f' := fun _ => 0) (μ := volume)
    (by simp) (integrable_side int') (integrable_side int) deriv g
  simpa using h

lemma upper_half (hf : Smooth f) (hs : HasCompactSupport f) :
    (∫ x in {x | 0 < height x}, D (e 2) f x) = -∫ y : V, f (assemble (0,y)) := by
  have int : Integrable (D (e 2) f) := (smooth_D hf _).continuous.integrable_of_hasCompactSupport
    (compact_D hs _)
  let half := {x | 0 < height x}
  have mh : MeasurableSet half := measurableSet_lt measurable_const height_smooth.continuous.measurable
  let u := half.indicator (D (e 2) f)
  have hi : Integrable (u ∘ assemble) (volume.prod volume) :=
    split_volume.integrable_comp_of_integrable (int.indicator mh)
  rw [← integral_indicator mh, ← split_volume.integral_comp' u, ← integral_neg]
  refine (integral_prod_symm _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with y hy
  let fy (z : ℝ) := f (assemble (z,y))
  let dy (z : ℝ) := D (e 2) f (assemble (z,y))
  have eq : (fun z => (u ∘ assemble) (z,y)) = (Ioi (0:ℝ)).indicator dy := by
    ext z; simp [u, half, dy, indicator]
  rw [eq, integral_indicator measurableSet_Ioi]
  rw [eq, integrable_indicator_iff measurableSet_Ioi] at hy
  have der (z : ℝ) (_ : z ∈ Ici (0:ℝ)) : HasDerivAt fy (dy z) z := by
    have a : HasDerivAt (fun r : ℝ => assemble (r,y)) (e 2) z := by
      rw [funext (fun r => assemble_add r y)]
      simpa using ((hasDerivAt_id' z).smul_const (e 2)).const_add (assemble (0,y))
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z a
  have lim : Tendsto fy atTop (𝓝 0) := by
    obtain ⟨r,_,sub⟩ := hs.isCompact.isBounded.subset_ball_lt 0 0
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r] with z hz
    symm
    unfold fy
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hr := sub h
    rw [mem_ball, dist_zero_right] at hr
    have h' := height_le (assemble (z,y))
    rw [height_assemble] at h'
    linarith only [hz,hr,h',le_abs_self z]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' der hy lim, zero_sub]

private lemma vertical (hf : Smooth f) (hs : HasCompactSupport f) :
    (∫ x, side x * D (e 2) f x) = -2 * ∫ y : V, f (assemble (0,y)) := by
  have int : Integrable (D (e 2) f) := (smooth_D hf _).continuous.integrable_of_hasCompactSupport
    (compact_D hs _)
  let half := {x | 0 < height x}
  have mh : MeasurableSet half := measurableSet_lt measurable_const height_smooth.continuous.measurable
  have zero : (∫ x, D (e 2) f x) = 0 := by
    simpa using parts hf hs (g := fun _ => 1) contDiff_const (e 2)
  have eq (x : E) : side x * D (e 2) f x = 2*half.indicator (D (e 2) f) x - D (e 2) f x := by
    simp only [side, indicator, half, mem_ofPred_eq]
    split <;> ring
  simp_rw [eq]
  rw [integral_sub ((int.indicator mh).const_mul _) int, zero, integral_const_mul,
    integral_indicator mh, upper_half hf hs]
  ring

theorem signed_lap (hf : Smooth f) (hs : HasCompactSupport f) :
    (∫ x, side x * Δ f x) = -2 * ∫ y : V, D (e 2) f (assemble (0,y)) := by
  simp_rw [lap_eq hf, Finset.mul_sum]
  rw [integral_finsetSum, Fin.sum_univ_three, sideways (v := e 0) _ (smooth_D hf _) (compact_D hs _),
    sideways (v := e 1) _ (smooth_D hf _) (compact_D hs _), vertical (smooth_D hf _) (compact_D hs _)]
  · ring
  · norm_num [height_eq, e, EuclideanSpace.single, PiLp.single_apply]
  · norm_num [height_eq, e, EuclideanSpace.single, PiLp.single_apply]
  · exact fun i _ => integrable_side ((smooth_D (smooth_D hf _) _).continuous.integrable_of_hasCompactSupport
      (compact_D (compact_D hs _) _))

end Dipole.Newton
