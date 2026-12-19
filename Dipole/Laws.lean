module

public import Dipole.Green

/-! Construction of probability laws on the closed unit ball from a test.
The identities hold for every pole, including poles outside the ball. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set Laplacian
open scoped ContDiff RealInnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

abbrev Disc := ↥(closedBall (0:E) 1)

lemma disc_le (x : Disc) : ‖(x:E)‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using x.property
lemma disc_zero {f : E → ℝ} (hs : tsupport f ⊆ ball 0 1) (x : E) (hx : 1 ≤ ‖x‖) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => by simpa [not_lt.mpr hx] using hs h)

def massLap (f : E → ℝ) := ∫ x, |Δ f x|
def density (u : E → ℝ) (s : ℝ) (x : E) := (|Δ u x| + s*Δ u x)/(8*π)
def law (u : E → ℝ) (s : ℝ) : Measure Disc :=
  volume.withDensity fun x : Disc => ENNReal.ofReal (density u s x)

variable {u : E → ℝ} {s : ℝ}

lemma disc_compact (hs : tsupport u ⊆ ball 0 1) : HasCompactSupport u :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (hs.trans ball_subset_closedBall)

lemma massLap_pos (hu : Smooth u) (hs : HasCompactSupport u) (hne : u ≠ 0) : 0 < massLap u := by
  obtain ⟨a,ha⟩ : ∃ a, Δ u a ≠ 0 := by
    by_contra! h
    apply hne
    ext x
    have h' := newton_formula hu hs x
    simpa [h, Real.pi_ne_zero] using h'.symm
  have hc := (smooth_lap hu).continuous.abs
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (compact_lap hs).abs) (fun _ => abs_nonneg _)
    (abs_ne_zero.mpr ha)

lemma dens_cont (hu : Smooth u) (s : ℝ) : Continuous (density u s) := by
  have := (smooth_lap hu).continuous
  unfold density
  fun_prop

lemma dens_zero (hs : tsupport u ⊆ ball 0 1) (s : ℝ) (x : E) (hx : x ∉ closedBall 0 1) :
    density u s x = 0 := by
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  simp [density, disc_zero ((lap_support u).trans hs) x hx.le]

lemma dens_compact (hs : tsupport u ⊆ ball 0 1) (s : ℝ) : HasCompactSupport (density u s) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    (fun x hx => by_contra fun h => hx (dens_zero hs s x h))

lemma dens_nn (h : |s| ≤ 1) (u : E → ℝ) (x : E) : 0 ≤ density u s x := by
  apply div_nonneg _ (by positivity)
  have v := mul_le_mul_of_nonneg_right h (abs_nonneg (Δ u x))
  rw [← abs_mul, one_mul] at v
  linarith only [v, neg_le_abs (s*Δ u x)]

theorem law_prob (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (hm : massLap u = 8*π)
    (h : |s| ≤ 1) : IsProbabilityMeasure (law u s) := by
  have hc := disc_compact hs
  have hi : Integrable (Δ u) := (smooth_lap hu).continuous.integrable_of_hasCompactSupport
    (compact_lap hc)
  have he : (∫ x : Disc, density u s x) = 1 := by
    rw [integral_subtype measurableSet_closedBall (density u s),
      setIntegral_eq_integral_of_forall_compl_eq_zero (dens_zero hs s)]
    unfold density
    rw [integral_div, integral_add hi.abs (hi.const_mul s), integral_const_mul, integral_lap_zero hu hc,
      show (∫ x, |Δ u x|) = 8*π from hm, mul_zero, add_zero]
    field_simp
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ (fun x : Disc => dens_nn h u x)), he,
    ENNReal.ofReal_one]
  by_contra hh
  exact zero_ne_one ((integral_undef hh).symm.trans he)

lemma law_integral (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (h : |s| ≤ 1)
    (g : E → ℝ) : (∫ x : Disc, g x ∂law u s) = ∫ x, density u s x * g x := by
  have hc : Measurable (fun x : Disc => density u s x) :=
    ((dens_cont hu s).comp continuous_subtypeVal).measurable
  rw [law, integral_withDensity_eq_integral_toReal_smul hc.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (dens_nn h u _), smul_eq_mul]
  rw [integral_subtype measurableSet_closedBall (fun x => density u s x*g x)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [dens_zero hs s x hx, zero_mul])

private lemma law_sub (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (g : E → ℝ)
    (hi : ∀ s, Integrable (fun x => density u s x * g x)) :
    (∫ y : Disc, g y ∂law u (-1)) - (∫ y : Disc, g y ∂law u 1) =
      -(∫ x, Δ u x * g x)/(4*π) := by
  rw [law_integral hu hs (by norm_num : |(-1:ℝ)| ≤ 1), law_integral hu hs (by norm_num : |(1:ℝ)| ≤ 1),
    ← integral_sub (hi _) (hi _), ← integral_neg, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  unfold density
  ring

theorem representation (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (x : E) :
    u x = (∫ y : Disc, N y x ∂law u (-1)) - ∫ y : Disc, N y x ∂law u 1 := by
  have h := law_sub hu hs (N x) (fun s => pole_integrable x (dens_cont hu s) (dens_compact hs s))
  rw [newton_formula hu (disc_compact hs), neg_neg, mul_div_cancel_right₀ _ (by positivity)] at h
  simpa only [N, dist_comm x] using! h.symm

lemma lap_linear (w : E) (x : E) : Δ (fun y : E => ⟪y,w⟫) x = 0 := by
  have hl : Smooth (fun y => ⟪y,w⟫) := contDiff_id.inner ℝ contDiff_const
  rw [lap_eq hl]
  exact Finset.sum_eq_zero fun i _ => by rw [funext (D_inner w (e i)), D_const]

theorem coordinate (hu : Smooth u) (hs : tsupport u ⊆ ball 0 1) (w : E) :
    (∫ y : Disc, ⟪(y:E), w⟫ ∂law u (-1)) = ∫ y : Disc, ⟪(y:E), w⟫ ∂law u 1 := by
  have hl : Smooth (fun y => ⟪y,w⟫) := contDiff_id.inner ℝ contDiff_const
  have h := law_sub hu hs _ (fun s => ((dens_cont hu s).mul hl.continuous).integrable_of_hasCompactSupport
    (dens_compact hs s).mul_right)
  rw [green hu (disc_compact hs) hl] at h
  exact sub_eq_zero.mp (by simpa [lap_linear] using h)

end Dipole.Newton
