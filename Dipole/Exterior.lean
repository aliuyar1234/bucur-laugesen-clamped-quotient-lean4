module

public import Dipole.Poisson
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The exterior Newton potential of the difference of the laws is zero.
Differentiating in the radial direction gives the Poisson moment identity. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Metric Filter Set
open scoped Topology RealInnerProductSpace

private def value (w : S) (t : ℝ) (x : Disc) := N x (t • (w:E))
private def slope (w : S) (t : ℝ) (x : Disc) :=
  -⟪t • (w:E)-(x:E),(w:E)⟫ / ‖t • (w:E)-(x:E)‖^3

variable {t : ℝ}

private lemma far_pos (w : S) (ht : 1 < t) (x : Disc) : 0 < ‖t • (w:E)-(x:E)‖ := by
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_smul, unit_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)]
  linarith only [ht, disc_le x]

private lemma value_cont (w : S) (ht : 1 < t) : Continuous (value w t) := by
  unfold value N
  simp only [dist_eq_norm_sub]
  exact Continuous.inv₀ (by fun_prop) fun x => (far_pos w ht x).ne'

private lemma value_der (w : S) (ht : 1 < t) (x : Disc) :
    HasDerivAt (fun t => value w t x) (slope w t x) t := by
  have h := far_pos w ht x
  have hx := ((hasDerivAt_id' t).smul_const (w:E)).sub_const (x:E)
  have der := (hx.norm_sq.sqrt (sq_pos_of_pos h).ne').inv (by
    rw [Real.sqrt_sq (norm_nonneg _)]; exact h.ne')
  simp only [Real.sqrt_sq (norm_nonneg _), one_smul] at der
  unfold value slope N
  simp only [dist_eq_norm_sub]
  convert der using 1
  field_simp

private lemma radial_der (w : S) (μ : Measure Disc) [IsFiniteMeasure μ] :
    Integrable (slope w L) μ ∧ HasDerivAt (fun t => ∫ x, value w t x ∂μ)
      (∫ x, slope w L x ∂μ) L := by
  let I := Icc ((1+L)/2) (L+1)
  have hI : I ∈ 𝓝 L := Icc_mem_nhds (by linarith only [L_gt]) (by linarith)
  have hg (t : ℝ) (ht : t ∈ I) : 1 < t := by linarith only [ht.1, L_gt]
  have hc : ContinuousOn (Function.uncurry (slope w)) (I ×ˢ (univ : Set Disc)) := by
    unfold Function.uncurry slope
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun p hp => pow_ne_zero _ (far_pos w (hg p.1 hp.1) p.2).ne'
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  have hc' : Continuous (slope w L) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun x => pow_ne_zero _ (far_pos w L_gt x).ne'
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := value w) (F' := slope w) hI
    (Eventually.mono hI (fun t ht => (value_cont w (hg t ht)).aestronglyMeasurable))
    (int_cont (value_cont w L_gt)) hc'.aestronglyMeasurable
    (ae_of_all _ fun x t ht => hC (t,x) ⟨ht,mem_univ _⟩) (integrable_const C)
    (ae_of_all _ fun x t ht => value_der w (hg t ht) x)

private lemma radial_identity (w : S) (x : Disc) :
    P (scaled x) w = L * ((-2*L)*slope w L x - value w L x) := by
  have hL := L_pos
  have hn := far_pos w L_gt x
  have d : ‖(w:E) - scaled x‖ = L⁻¹ * ‖L • (w:E)-(x:E)‖ := by
    rw [← show ‖L⁻¹ • (L • (w:E)-(x:E))‖ = L⁻¹ * ‖L • (w:E)-(x:E)‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)], smul_sub, inv_smul_smul₀ hL.ne']
    rfl
  have h2 : ‖L • (w:E)-(x:E)‖^2 = L^2 - 2*L*⟪(x:E),(w:E)⟫ + ‖(x:E)‖^2 := by
    rw [norm_sub_sq_real, norm_smul, unit_norm, mul_one, Real.norm_eq_abs, abs_of_pos hL,
      real_inner_smul_left, real_inner_comm (w:E)]
    ring
  rw [P, d, core, scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    slope, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_norm,
    value, N, dist_eq_norm_sub]
  field_simp
  linarith only [h2]

theorem poisson_moments {u : E → ℝ} (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1)
    (hm : massLap u = 8*π) (w : S) :
    (∫ x, P (scaled x) w ∂law u (-1)) = ∫ x, P (scaled x) w ∂law u 1 := by
  have := law_prob hu hs hm (by norm_num : |(-1:ℝ)| ≤ 1)
  have := law_prob hu hs hm (by norm_num : |(1:ℝ)| ≤ 1)
  have eq (t : ℝ) (ht : 1 < t) : (∫ x, value w t x ∂law u (-1)) = ∫ x, value w t x ∂law u 1 := by
    apply sub_eq_zero.mp
    rw [show (∫ x, value w t x ∂law u (-1)) - (∫ x, value w t x ∂law u 1) = u (t • (w:E))
      from (representation hu hs _).symm]
    apply disc_zero hs
    rw [norm_smul, unit_norm, mul_one, Real.norm_eq_abs]
    exact ht.le.trans (le_abs_self _)
  obtain ⟨i,h⟩ := radial_der w (law u (-1))
  obtain ⟨j,k⟩ := radial_der w (law u 1)
  have he := k.unique (h.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds L_gt] with t ht
    exact (eq t ht).symm))
  simp_rw [radial_identity w]
  rw [integral_const_mul, integral_const_mul, integral_sub (i.const_mul _) (int_cont (value_cont w L_gt)),
    integral_sub (j.const_mul _) (int_cont (value_cont w L_gt)), integral_const_mul, integral_const_mul,
    he, eq L L_gt]

end Dipole.Newton
