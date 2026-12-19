module

public import Dipole.Soft

/-! Derivation of the Newton representation. The two limits in Green's
identity use the same smooth poles as the trial functions. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set Filter Laplacian
open scoped Topology

variable {f : E → ℝ} {s : ℝ}

lemma compact_bound (hf : Continuous f) (hs : HasCompactSupport f) : ∃ M, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨c,h⟩ := (show IsCompact (tsupport f) from hs).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (h x hx).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma pole_integrable (a : E) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x * N a x) := by
  obtain ⟨M,hM⟩ := compact_bound hf hs
  obtain ⟨r,hr,sub⟩ := (show IsCompact (tsupport f) from hs).isBounded.subset_ball_lt 0 a
  have hi := (inside a hr (by norm_num : (1:ℝ) < 3)).int
  simp only [Real.rpow_one] at hi
  apply Integrable.mono' (((integrable_indicator_iff measurableSet_ball).mpr hi).const_mul M)
    (by unfold N; fun_prop)
  refine ae_of_all _ (fun x => ?_)
  by_cases hx : x ∈ ball a r
  · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hM x) (nonneg _ _)
  · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (mt (@sub x) hx)]

private lemma left_lim (a : E) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun s => ∫ x, f x * soft s a x) (𝓝[>] 0) (𝓝 (∫ x, f x * N a x)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (pole_integrable a hf hs).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact (hf.mul (soft_smooth h a).continuous).aestronglyMeasurable
  · filter_upwards with s
    filter_upwards [volume.ae_ne a] with x hx
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (soft_nonneg _ _ _), Real.norm_of_nonneg (nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (soft_le s hx) (norm_nonneg _)
  · filter_upwards [volume.ae_ne a] with x hx
    exact (soft_lim hx).const_mul _

private lemma rescale (a : E) (hs : 0 < s) (f : E → ℝ) :
    (∫ y, f (a+s • y) * charge 1 0 y) = ∫ x, f x * charge s a x := by
  have eq (x : E) : charge 1 0 x = s^3 * charge s a (a+s • x) := by
    have hr : radius s a (a+s • x) = s * radius 1 0 x := by
      rw [← sq_eq_sq₀ (radius_pos hs _ _).le
        (mul_pos hs (radius_pos (by norm_num) _ _)).le, radius_sq, mul_pow, radius_sq,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, sub_zero]
      ring
    unfold charge soft
    rw [hr, mul_inv]
    field_simp
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun x => f (a+x)*charge s a (a+x)) s (hR := hs.le)
  rw [integral_add_left_eq_self (fun x => f x*charge s a x) a,
    show Module.finrank ℝ E = 3 by simp [E], smul_eq_mul] at h
  simp_rw [eq, mul_left_comm (f _) (s^3), integral_const_mul]
  rw [h, mul_inv_cancel_left₀ (by positivity)]

private lemma right_lim (a : E) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun s => ∫ x, f x * charge s a x) (𝓝[>] 0) (𝓝 (f a * (4*π))) := by
  obtain ⟨M,hM⟩ := compact_bound hf hs
  have h1 := charge_mass (by norm_num : (0:ℝ) < 1) 0
  rw [← h1.eqn, ← integral_const_mul]
  have ht : Tendsto (fun s : ℝ => ∫ x, f (a+s • x) * charge 1 0 x) (𝓝[>] 0)
      (𝓝 (∫ x, f a * charge 1 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (h1.int.const_mul M) ?_
    · filter_upwards with s
      exact (show Continuous (fun x => f (a+s • x) * charge 1 0 x) by
        unfold charge soft radius; fun_prop (disch := intros; positivity)).aestronglyMeasurable
    · filter_upwards with s
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (charge_nn _ _ _)]
      exact mul_le_mul_of_nonneg_right (hM _) (charge_nn _ _ _)
    · refine ae_of_all _ (fun x => ?_)
      have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hf.continuousAt.tendsto.comp ((h0.smul_const x).const_add a)).mul_const
        (charge 1 0 x)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  exact rescale a h f

theorem newton_formula (hf : Smooth f) (hs : HasCompactSupport f) (a : E) :
    (∫ x, Δ f x * N a x) = -(f a * (4*π)) := by
  apply tendsto_nhds_unique (left_lim a (smooth_lap hf).continuous (compact_lap hs))
  apply (right_lim a hf.continuous hs).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  change 0 < s at h
  simp_rw [green hf hs (soft_smooth h a), lap_soft h, mul_neg, integral_neg]

end Dipole.Newton
