module

public import Dipole.Slice

/-! Exact disk integral and the resulting L¹ estimate for the trial Laplacian. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set Filter Laplacian
open scoped ContDiff Topology

lemma by_disk (f : ℝ → ℝ) :
    (∫ y in ball (0:V) 1, f ‖y‖) = 2*π * ∫ r in (0:ℝ)..1, r*f r := by
  have h := integral_fun_norm_addHaar (volume : Measure V) ((Iio 1).indicator f)
  have dim : Module.finrank ℝ V = 2 := by simp [V]
  simp only [dim, Measure.real, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le,
    Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at h
  rw [← integral_indicator measurableSet_ball, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine Eq.trans ?_ (h.trans ?_)
  · simp [indicator, mem_ball]
  · simp [indicator, mul_ite]

variable {s d : ℝ}

private def density0 (s d r : ℝ) :=
  ((√(r^2+(d^2/4+s^2)))⁻¹)^3 - (1+τ*7/10+s) + 3*τ/2*r^2

private lemma density_cont (hs : 0 < s) (d : ℝ) : Continuous (density0 s d) := by
  unfold density0
  fun_prop (disch := intros; positivity)

private lemma disk_integral (hs : 0 < s) (d : ℝ) :
    (∫ y in ball (0:V) 1, density0 s d ‖y‖) =
    2*π*((√(d^2/4+s^2))⁻¹ - (√(1+(d^2/4+s^2)))⁻¹ - (1+τ*7/10+s)/2 + 3*τ/8) := by
  let f (x : ℝ) := -(√(x^2+(d^2/4+s^2)))⁻¹ - (1+τ*7/10+s)/2*x^2 + 3*τ/8*x^4
  have der (x : ℝ) (_ : x ∈ uIcc (0:ℝ) 1) : HasDerivAt f (x * density0 s d x) x := by
    have hx := hasDerivAt_id' x
    have hr : 0 < x^2+(d^2/4+s^2) := by positivity
    have hh := Real.sqrt_pos.mpr hr
    unfold f density0
    convert ((((((hx.pow 2).add_const _).sqrt hr.ne').inv hh.ne').neg).sub
      ((hx.pow 2).const_mul ((1+τ*7/10+s)/2))).add ((hx.pow 4).const_mul (3*τ/8)) using 1
    norm_num
    field_simp
    ring
  rw [by_disk, intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((continuous_id.mul (density_cont hs d)).intervalIntegrable _ _)]
  norm_num [f]
  ring

def onPlane (s d : ℝ) (y : V) := D (e 2) (test s d) (assemble (0,y))

private lemma inside_plane (hs : 0 < s) (d : ℝ) {y : V} (hy : ‖y‖ < 101/100) :
    onPlane s d y = d*φ s (level s d (assemble (0,y))) := by
  rw [onPlane, D, (test_eq (by rw [norm_equator]; exact hy) s d).fderiv_eq]
  change D (e 2) (raw s d) _ = _
  have hc : Smooth (fun x => φ s (level s d x)) := (φ_smooth s).comp (level_smooth hs d)
  unfold raw
  rw [D_line d hc, height_assemble]
  simp [height_eq, e, EuclideanSpace.single]

private lemma outside_plane (hs : 0 < s) (hd : Gap d) {y : V} (hy : 101/100 ≤ ‖y‖) :
    onPlane s d y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
    (f := D (e 2) (test s d)) (x := assemble (0,y))
  intro h
  have hh := Ω_sub (test_support hs hd (D_support _ _ h))
  simp [not_lt.mpr hy] at hh

private lemma lower_plane (hs : 0 < s) (hd : Gap d) :
    2*π*d*((√(d^2/4+s^2))⁻¹ - 1 - (1+τ*7/10+s)/2 + 3*τ/8) ≤
    ∫ y, onPlane s d y := by
  have hc := (smooth_D (test_smooth hs hd) (e 2)).continuous.comp assemble_cont
  have hi : Integrable (onPlane s d) := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (101/100))
      (fun y h => mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact le_of_not_gt fun hn => h (outside_plane hs hd hn.le))))
  have hnn (y : V) : 0 ≤ onPlane s d y := by
    rcases lt_or_ge ‖y‖ (101/100) with h | h
    · rw [inside_plane hs _ h]; exact mul_nonneg hd.1 (φ_nn hs _)
    · rw [outside_plane hs hd h]
  have h0 := hd.1
  have ir : IntegrableOn (fun y : V => d*density0 s d ‖y‖) (ball 0 1) :=
    ((continuous_const.mul ((density_cont hs d).comp continuous_norm)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine le_trans ?_ (setIntegral_le_integral (s := ball 0 1) hi (ae_of_all _ hnn))
  refine le_trans ?_ (setIntegral_mono_on ir hi.integrableOn measurableSet_ball ?_)
  · rw [integral_const_mul, disk_integral hs, ← mul_assoc, mul_comm d]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hv := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
      (show 1 ≤ 1+(d^2/4+s^2) by nlinarith [sq_nonneg d, sq_nonneg s]))
    linarith only [hv]
  · intro y hy
    rw [mem_ball, dist_zero_right] at hy
    rw [inside_plane hs d (by linarith)]
    apply mul_le_mul_of_nonneg_left _ h0
    refine le_trans (le_of_eq ?_) (φ_lower hs _)
    have eq (c : ℝ) (h : c^2 = d^2) :
        radius s (shift c) (assemble (0,y)) = √(‖y‖^2+(d^2/4+s^2)) := by
      unfold radius
      rw [← dist_eq_norm_sub, pole_sq, h, height_assemble, norm_equator]
      ring_nf
    rw [level, eq d rfl, eq (-d) (neg_sq _), factor, height_assemble, norm_equator]
    unfold density0
    simp only [mul_inv]
    ring

def penalty : ℝ := 3/2 - 2/10^8

theorem test_mass (hd : Gap d) (hd' : 0 < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), massLap (test s d) ≤ 8*π*(1+penalty*d/2) := by
  let bound (s : ℝ) := 16*π - 4*π*d*((√(d^2/4+s^2))⁻¹ - 1 - (1+τ*7/10+s)/2 + 3*τ/8)
  have hc : Continuous bound := by unfold bound; fun_prop (disch := intros; positivity)
  have hlim : bound 0 < 8*π*(1+penalty*d/2) := by
    have hr : √(d^2/4+(0:ℝ)^2) = d/2 := by
      rw [show d^2/4+(0:ℝ)^2 = (d/2)^2 by ring, Real.sqrt_sq (by positivity)]
    unfold bound penalty τ
    rw [hr]
    field_simp
    linarith only [sq_pos_of_pos hd', hd']
  filter_upwards [self_mem_nhdsWithin, (hc.continuousAt.eventually_lt continuousAt_const hlim).filter_mono
    nhdsWithin_le_nhds] with s hs hb
  change 0 < s at hs
  have hu := test_smooth hs hd
  have hs' := test_compact hs hd
  have hi : Integrable (Δ (test s d)) :=
    (smooth_lap hu).continuous.integrable_of_hasCompactSupport (compact_lap hs')
  have hp := charge_mass hs (shift d)
  have hm := charge_mass hs (shift (-d))
  have hsum : Integrable (fun x => charge s (shift d) x + charge s (shift (-d)) x) :=
    hp.int.add hm.int
  have h := integral_mono hi.abs ((hsum.const_mul 2).add (integrable_side hi)) (lap_estimate hs hd)
  simp only [Pi.add_apply] at h
  rw [integral_add (hsum.const_mul 2) (integrable_side hi),
    integral_const_mul, integral_add hp.int hm.int, hp.eqn, hm.eqn, signed_lap hu hs'] at h
  refine h.trans (le_trans ?_ hb.le)
  unfold bound
  have hl := lower_plane hs hd
  unfold onPlane at hl
  linarith only [hl]

end Dipole.Newton
