module

public import Dipole.Slice

/-! Uniform directions in dimension three. Differentiate the volume integral
over a ball with respect to the radius, first in polar coordinates, then by
horizontal slices. This proves the uniform projection law. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Metric Filter Set
open scoped RealInnerProductSpace Topology

abbrev S := ↥(sphere (0:E) 1)
def σ : Measure S := (ENNReal.ofReal (4*π))⁻¹ • (volume : Measure E).toSphere

@[simp] lemma unit_norm (w : S) : ‖(w:E)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property

private lemma to_radial (g : ℝ → ℝ) :
    (∫ r : Ioi (0:ℝ), g r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) =
    ∫ r in Ioi (0:ℝ), r^2 * g r := by
  simp only [Measure.volumeIoiPow, show Module.finrank ℝ E = 3 by simp [E], Nat.reduceSub]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  exact integral_subtype_comap measurableSet_Ioi (fun r => r^2 * g r)

private lemma int_ball {f : E → ℝ} (hf : Continuous f) (r : ℝ) :
    Integrable ((ball 0 r).indicator f) := by
  rw [integrable_indicator_iff measurableSet_ball]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private lemma polar {f : E → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball 0 r, f x) = ∫ t in (0:ℝ)..r, t^2 * ∫ w : S, f (t • (w:E)) ∂volume.toSphere := by
  let h := (homeomorphUnitSphereProd E).toMeasurableEquiv
  let F := (ball 0 r).indicator f
  let F' : ↥({0}ᶜ : Set E) → ℝ := F ∘ Subtype.val
  have hp := MeasurePreserving.symm h ((volume : Measure E).measurePreserving_homeomorphUnitSphereProd)
  have hi : Integrable F' (volume.comap Subtype.val) := by
    apply (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
    exact (int_ball hf _).integrableOn
  have he : (∫ x, F' x ∂volume.comap Subtype.val) = ∫ x in ball 0 r, f x := by
    refine (integral_subtype_comap (measurableSet_singleton (0:E)).compl F).trans ?_
    unfold F
    rw [restrict_compl_singleton, integral_indicator measurableSet_ball]
  rw [← he, ← hp.integral_comp' F']
  refine (integral_prod_symm _ (hp.integrable_comp_of_integrable hi)).trans ?_
  have eq (t : Ioi (0:ℝ)) : (∫ w : S, (F' ∘ h.symm) (w,t) ∂volume.toSphere) =
      (Iio r).indicator (fun a : ℝ => ∫ w : S, f (a • (w:E)) ∂volume.toSphere) t := by
    have ht : 0 < (t:ℝ) := t.property
    change (∫ w : S, F ((homeomorphUnitSphereProd E).symm (w,t)) ∂volume.toSphere) = _
    by_cases hg : (t:ℝ) < r <;>
      simp [F, homeomorphUnitSphereProd_symm_apply_coe, indicator, norm_smul, abs_of_pos ht, hg]
  simp_rw [eq]
  rw [to_radial, intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
    ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  simp [indicator, mul_ite]

private lemma grow {f : E → ℝ} (hf : Continuous f) :
    HasDerivAt (fun r : ℝ => ∫ x in ball 0 r, f x) (∫ w : S, f w ∂volume.toSphere) 1 := by
  let g (a : ℝ) := a^2 * ∫ w : S, f (a • (w:E)) ∂volume.toSphere
  have c : Continuous g := by
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure E).toSphere)
      (f := fun (a : ℝ) (w : S) => f (a • (w:E))) (by unfold Function.uncurry; fun_prop) isCompact_univ
    rw [Measure.restrict_univ] at h
    exact (continuous_id.pow 2).mul h
  have hg : g 1 = ∫ w : S, f w ∂volume.toSphere := by simp [g]
  rw [← hg]
  refine (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 1)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds zero_lt_one] with r hr
  exact polar hf hr

private lemma sliced {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:E) r, f (height x)) =
      π * (r^2 * (∫ z in -r..r, f z) - ∫ z in -r..r, z^2*f z) := by
  let F := (ball 0 r).indicator (fun x => f (height x))
  have hi := split_volume.integrable_comp_of_integrable (int_ball (hf.comp height_smooth.continuous) r)
  rw [← integral_indicator measurableSet_ball, ← split_volume.integral_comp' F]
  refine (integral_prod _ hi).trans ?_
  have hz : Continuous (fun z => z^2 * f z) := (continuous_id.pow 2).mul hf
  have hf' : Continuous (fun z => r^2 * f z) := continuous_const.mul hf
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hf'.intervalIntegrable _ _) (hz.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ Ioo (-r) r
  · have hlt : z^2 < r^2 := (sq_lt_sq.mpr (by rw [abs_of_pos hr]; exact abs_lt.mpr h))
    have he : (fun y : V => F (assemble (z,y))) =
        (ball 0 (√(r^2-z^2))).indicator (fun _ => f z) := by
      ext y
      have hiff : assemble (z,y) ∈ ball (0:E) r ↔ y ∈ ball 0 (√(r^2-z^2)) := by
        rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_assemble_sq,
          mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt (sub_nonneg.mpr hlt.le), lt_sub_iff_add_lt]
      simp [F, indicator, hiff]
    change (∫ y : V, F (assemble (z,y))) = _
    rw [he, integral_indicator measurableSet_ball, setIntegral_const, indicator_of_mem h]
    simp only [smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal pi_pos.le, ENNReal.toReal_ofReal (sqrt_nonneg _),
      sq_sqrt (sub_nonneg.mpr hlt.le)]
    ring
  · have hz' : r ≤ |z| := not_lt.mp (mt abs_lt.mp h)
    have hn (y : V) : assemble (z,y) ∉ ball (0:E) r := by
      rw [mem_ball, dist_zero_right, not_lt]
      exact hz'.trans (by simpa only [height_assemble] using height_le (assemble (z,y)))
    change (∫ y : V, F (assemble (z,y))) = _
    simp [F, hn, h]

private lemma ends {f : ℝ → ℝ} (hf : Continuous f) :
    HasDerivAt (fun r : ℝ => ∫ z in -r..r, f z) (f 1 + f (-1)) 1 := by
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 1)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h' := (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable (-1) 0)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).comp 1 (hasDerivAt_id' (1:ℝ)).neg
  have eq (r : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-r) 0 (μ := volume)) (hf.intervalIntegrable 0 r)
  have der := h'.add h
  simp only [neg_mul_neg, mul_one, add_comm (f (-1))] at der
  exact der.congr_of_eventuallyEq (Eventually.of_forall fun x => (eq x).symm)

lemma axis_projection {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ w : S, f (height w) ∂σ) = (∫ z in (-1:ℝ)..1, f z)/2 := by
  have h := grow (hf.comp height_smooth.continuous)
  have g : Continuous (fun z => z^2*f z) := (continuous_id.pow 2).mul hf
  have hh := ((((hasDerivAt_id' (1:ℝ)).pow 2).mul (ends hf)).sub (ends g)).const_mul π
  have hh' := h.unique (hh.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    exact sliced hf hr))
  rw [σ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp only [Function.comp_apply, Pi.pow_apply] at hh'
  rw [hh']
  push_cast
  field_simp
  ring

lemma invariant {f : E → ℝ} (hf : Continuous f) (U : E ≃ₗᵢ[ℝ] E) :
    (∫ w : S, f (U w) ∂σ) = ∫ w : S, f w ∂σ := by
  have eq (r : ℝ) : (∫ x in ball 0 r, (f ∘ U) x) = ∫ x in ball 0 r, f x := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
        ((ball 0 r).indicator f)]
    simp [indicator]
  have h := (grow (hf.comp U.continuous)).unique ((grow hf).congr_of_eventuallyEq
    (Eventually.of_forall eq))
  unfold σ
  rw [integral_smul_measure, integral_smul_measure]
  exact congrArg (_ • ·) h

lemma projection {v : E} (hv : ‖v‖ = 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ w : S, f ⟪(w:E),v⟫ ∂σ) = (∫ z in (-1:ℝ)..1, f z)/2 := by
  let U := (ℝ ∙ (v-axis))ᗮ.reflection
  have hu : U v = axis := Submodule.reflection_sub (hv.trans norm_axis.symm)
  refine Eq.trans ?_ ((invariant (hf.comp height_smooth.continuous) U).trans (axis_projection hf))
  simp only [Function.comp_apply, height, ← hu, U.inner_map_map]

instance uniform : IsProbabilityMeasure σ := by
  have h := axis_projection (f := fun _ => 1) continuous_const
  norm_num [integral_const, Measure.real] at h
  have hn : σ univ ≠ ⊤ := by intro e; simp [e] at h
  exact ⟨by rw [← ENNReal.ofReal_toReal hn, h, ENNReal.ofReal_one]⟩

lemma int_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ} (hf : Continuous f) :
    Integrable f m := integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

lemma weighted_projection {v : E} (hv : ‖v‖ = 1) {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) (u : E) :
    (∫ w : S, f ⟪(w:E),v⟫ * (a-⟪(w:E),u⟫) ∂σ) =
    (∫ z in (-1:ℝ)..1, f z * (a-⟪v,u⟫*z))/2 := by
  let U := (ℝ ∙ v).reflection
  let g (x : E) := f ⟪x,v⟫ * (a-⟪x,u⟫)
  let p (z : ℝ) := f z * (a-⟪v,u⟫*z)
  have hg : Continuous g := by unfold g; fun_prop
  have hp : Continuous p := by unfold p; fun_prop
  have inv := invariant hg U
  have sym (x : E) : g (U x) + g x = 2*p ⟪x,v⟫ := by
    have eq : U x = (2*⟪x,v⟫) • v - x := by
      simp [U, Submodule.reflection_singleton_apply, hv, real_inner_comm v x, two_smul, two_mul, add_smul]
    unfold g p
    rw [eq, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv, show 2 * ⟪x,v⟫ * (1:ℝ)^2 - ⟪x,v⟫ = ⟪x,v⟫ by ring]
    ring
  have h := integral_add (μ := σ) (f := fun w : S => g (U w)) (g := fun w : S => g w)
    (int_cont (by fun_prop)) (int_cont (by fun_prop))
  simp_rw [sym, integral_const_mul, inv, projection hv hp] at h
  change (∫ w : S, g w ∂σ) = (∫ z in (-1:ℝ)..1, p z)/2
  linarith only [h]

end Dipole.Newton
