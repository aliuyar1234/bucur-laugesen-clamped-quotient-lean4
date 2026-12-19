module

public import Dipole.Quotient
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Conjecture 3 fails in dimension three, even with both exponents strictly
between one and infinity. The same ellipsoid works for all the pairs below. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Set Real Metric Laplacian Filter
open scoped Topology

variable {U : Set E} {u : E → ℝ} {p q : ℝ}

private lemma continuous_quotient (hu : IsTest U u) (p : ℝ) :
    ContinuousAt (fun q => quotient p q u) 1 := by
  let F (q : ℝ) (x : E) := ‖Δ u x‖ ^ q
  have hc := (smooth_lap hu.1).continuous
  have hF {q : ℝ} (hq : 0 < q) : Continuous (F q) :=
    hc.norm.rpow_const fun _ => .inr hq.le
  have hi {q : ℝ} (hq : 0 < q) : Integrable (F q) :=
    (hF hq).integrable_of_hasCompactSupport ((compact_lap hu.2.1).comp_left
      (g := fun z : ℝ => ‖z‖^q) (by simp [Real.zero_rpow hq.ne']))
  have near : ∀ᶠ q : ℝ in 𝓝 1, q ∈ Ioo (1/2) 2 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h : ContinuousAt (fun q => ∫ x, F q x) 1 := by
    refine continuousAt_of_dominated ?_ ?_ ((hi (by norm_num : (0:ℝ) < 1/2)).add
      (hi (by norm_num : (0:ℝ) < 2))) ?_
    · filter_upwards [near] with q hq
      exact (hF (by linarith only [hq.1])).aestronglyMeasurable
    · filter_upwards [near] with q hq
      refine ae_of_all _ fun x => ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rcases le_total ‖Δ u x‖ 1 with h | h
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h (by norm_num) hq.1.le) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le h hq.2.le)
    · exact ae_of_all _ fun _ => continuousAt_const.rpow continuousAt_id (.inr zero_lt_one)
  refine ((h.rpow (continuousAt_id.inv₀ one_ne_zero) (.inr (by simp))).div_const
    (lpNorm u (ENNReal.ofReal p) volume)).congr_of_eventuallyEq ?_
  filter_upwards [near] with q hq
  have hq₀ : 0 < q := by linarith only [hq.1]
  rw [quotient, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq₀).ne'
    ENNReal.ofReal_ne_top hc.aestronglyMeasurable, ENNReal.toReal_ofReal hq₀.le]
  rfl

private def cost (q : ℝ) := (volume (ball (0:E) 1)).toReal ^ (1 - 1/q)

private lemma vol_pos : 0 < (volume (ball (0:E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

private lemma holder (hq : 1 ≤ q) (hu : IsTest (ball 0 1) u) :
    quotient p 1 u ≤ cost q * quotient p q u := by
  have h : AEStronglyMeasurable (Δ u) volume := (smooth_lap hu.1).continuous.aestronglyMeasurable
  have hs : Function.support (Δ u) ⊆ ball 0 1 := subset_closure.trans ((lap_support u).trans hu.2.2.1)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hq)
    (h.restrict (s := ball 0 1))
  rw [eLpNorm_restrict_eq_of_support_subset h hs, eLpNorm_restrict_eq_of_support_subset h hs,
    Measure.restrict_apply_univ, ENNReal.ofReal_one, ENNReal.toReal_one, div_one,
    ENNReal.toReal_ofReal (zero_le_one.trans hq)] at he
  have ht : MemLp (Δ u) (ENNReal.ofReal q) volume :=
    (smooth_lap hu.1).continuous.memLp_of_hasCompactSupport (compact_lap hu.2.1)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ht.eLpNorm_lt_top.ne
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)) he
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  rw [quotient, quotient, ENNReal.ofReal_one, ← mul_div_assoc, mul_comm (cost q)]
  exact div_le_div_of_nonneg_right hreal lpNorm_nonneg

/-- One fixed, bounded open set of the same volume as the unit ball.
The interval in q includes 1, with its right endpoint allowed to depend on p. -/
theorem counterexamples :
    Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ volume Ω = volume (ball (0:E) 1) ∧
    ∀ p ∈ Ico (3-1/10^300 : ℝ) 3, 1 < p ∧
      ∃ δ > (0:ℝ), ∀ q ∈ Ico 1 (1+δ), 1/q < 1/p + 2/3 ∧ Γ p q Ω < Γ p q (ball 0 1) := by
  refine ⟨Ω_nonempty, Ω_open, Ω_bounded, Ω_volume, ?_⟩
  intro p hp
  obtain ⟨t,ht,he⟩ := parameter hp.1 hp.2
  obtain ⟨u,hu,h⟩ := strict_test ht he
  have hc : ContinuousAt cost 1 := continuousAt_const.rpow
    (continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)) (.inl vol_pos.ne')
  have hh : ∀ᶠ q in 𝓝 (1:ℝ), cost q * quotient p q u < Γ p 1 (ball 0 1) :=
    (hc.mul (continuous_quotient hu p)).eventually_lt continuousAt_const (by simpa [cost] using h)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨by linarith only [(ht.exponents he).1], δ, hδ, ?_⟩
  intro q hq
  have hdist : dist q 1 < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
    linarith only [hq.2]
  have pos := Real.rpow_pos_of_pos vol_pos (1 - 1/q)
  refine ⟨lt_of_le_of_lt (one_div_le_one_div_of_le zero_lt_one hq.1)
    (by simpa using (admissible ht he).2), (Γ_le hu).trans_lt ?_⟩
  refine lt_of_lt_of_le ((lt_div_iff₀' pos).mpr (hd hdist)) (le_Γ_ball ?_)
  exact fun v hv => (div_le_iff₀' pos).mpr ((Γ_le hv).trans (holder hq.1 hv))

/-- Explicit quantifier-level negation on the finite-exponent, n = 3 subfamily. -/
theorem disproof :
    ¬ ∀ (G : Set (EuclideanSpace ℝ (Fin 3))) (p q : ℝ), G.Nonempty → IsOpen G →
      Bornology.IsBounded G → volume G = volume (ball (0:E) 1) →
      1 < p → 1 < q → 1/q < 1/p + 2/3 → Γ p q (ball 0 1) ≤ Γ p q G := by
  intro h
  obtain ⟨hne,ho,hb,hv,H⟩ := counterexamples
  obtain ⟨hp,δ,hδ,hq⟩ := H (3-1/10^300) ⟨le_rfl, by norm_num⟩
  obtain ⟨ha,hr⟩ := hq (1+δ/2) ⟨by linarith, by linarith⟩
  exact hr.not_ge (h Ω _ _ hne ho hb hv hp (by linarith) ha)

end Dipole.Newton
