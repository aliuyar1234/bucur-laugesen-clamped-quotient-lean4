module

public import Dipole.Scale
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §4.1–2 on a compact metric space of possible poles. The two laws
need not be atomic. Only two moment tests are used for a pair of centers. -/

@[expose] public section
noncomputable section
namespace Dipole
open MeasureTheory Set

variable {S : Type*} [MetricSpace S] [MeasurableSpace S]

def mass (μ : Measure S) (a : S) (t : ℝ) : ℝ := μ.real {x | t^4 ≤ dist a x}

structure Moment (μ ν : Measure S) (f : S → ℝ) (C : ℝ) : Prop where
  cont : Continuous f
  bound : ∀ x, |f x| ≤ 1
  lip : ∀ x y, |f x - f y| ≤ C * dist x y
  equal : (∫ x, f x ∂μ) = ∫ x, f x ∂ν

/-- In ℝ³ use a linear coordinate, then the directional test of §3. -/
structure Moments (μ ν : Measure S) : Prop where
  coord : ∀ a b : S, ∃ f, Moment μ ν f 1 ∧ f b - f a = dist a b
  test : ∀ a b : S, ∃ h, Moment μ ν h (10^20) ∧ h a = 0 ∧
    H * dist a b - 10^20 * (dist a b)^2 ≤ h b

variable [BorelSpace S] [CompactSpace S] {μ ν : Measure S}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ}

private lemma split_mean (μ : Measure S) [IsProbabilityMeasure μ] {a : S} {f : S → ℝ}
    {c d : ℝ} (hf : Continuous f) (near : ∀ x, dist a x < t^4 → f x ≤ c)
    (far : ∀ x, t^4 ≤ dist a x → f x ≤ d) :
    (∫ x, f x ∂μ) ≤ (1-mass μ a t)*c + mass μ a t*d := by
  let s := {x | t^4 ≤ dist a x}
  have hs : MeasurableSet s := (isClosed_le continuous_const
    (continuous_const.dist continuous_id)).measurableSet
  have hi : Integrable f μ := integrableOn_univ.mp (hf.continuousOn.integrableOn_compact
    isCompact_univ)
  have left : (∫ x in sᶜ, f x ∂μ) ≤ ∫ _ in sᶜ, c ∂μ :=
    setIntegral_mono_on hi.integrableOn (integrable_const _) hs.compl
      (fun x hx => near x (lt_of_not_ge hx))
  have right : (∫ x in s, f x ∂μ) ≤ ∫ _ in s, d ∂μ :=
    setIntegral_mono_on hi.integrableOn (integrable_const _) hs far
  rw [← integral_add_compl hs hi, add_comm]
  simpa only [mass, setIntegral_const, probReal_compl_eq_one_sub hs, smul_eq_mul] using!
    add_le_add left right

/-- Choose a core and a tail pole. An empty tail is allowed. -/
lemma extremal_pair (μ : Measure S) [IsProbabilityMeasure μ] (t : ℝ)
    {g : S → ℝ} (hg : Continuous g) :
    ∃ a P : S, (∀ x, g x ≤ g a) ∧ (0 < mass μ a t → t^4 ≤ dist a P) ∧
      (∫ x, g x ∂μ) ≤ g a + mass μ a t * (g P - g a) := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
  have ma (x : S) : g x ≤ g a := ha (mem_univ x)
  let s := {x | t^4 ≤ dist a x}
  have hs : IsClosed s := isClosed_le continuous_const (continuous_const.dist continuous_id)
  obtain ⟨P, hP, hmax⟩ : ∃ P, (0 < mass μ a t → P ∈ s) ∧ (∀ x ∈ s, g x ≤ g P) := by
    rcases s.eq_empty_or_nonempty with hem | hne
    · refine ⟨a, ?_, fun x _ => ma x⟩
      change 0 < μ.real s → _
      simp [hem]
    · obtain ⟨P, hP, hmax⟩ := hs.isCompact.exists_isMaxOn hne hg.continuousOn
      exact ⟨P, fun _ => hP, fun _ hx => hmax hx⟩
  refine ⟨a, P, ma, hP, ?_⟩
  have h := split_mean μ (a := a) (t := t) hg (fun x _ => ma x) hmax
  linarith only [h]

lemma Moment.cost {f : S → ℝ} {C : ℝ} (hf : Moment μ ν f C) (hC : 0 ≤ C)
    (a b : S) (t : ℝ) :
    (1-mass ν b t)*f b - (1-mass μ a t)*f a ≤ mass μ a t + mass ν b t + 2*C*t^4 := by
  have left := split_mean μ (a := a) (t := t) (c := f a + C*t^4) hf.cont
    (fun x hx => by linarith only [(abs_le.mp (hf.lip a x)).1, mul_le_mul_of_nonneg_left hx.le hC])
    (fun x _ => (abs_le.mp (hf.bound x)).2)
  have right := split_mean ν (a := b) (t := t) (c := -f b + C*t^4) (f := fun x => -f x)
    hf.cont.neg
    (fun x hx => by linarith only [(abs_le.mp (hf.lip b x)).2, mul_le_mul_of_nonneg_left hx.le hC])
    (d := 1) (fun x _ => by linarith only [(abs_le.mp (hf.bound x)).1])
  rw [integral_neg] at right
  have pos : 0 ≤ (mass μ a t + mass ν b t)*C*t^4 := by unfold mass; positivity
  linarith only [hf.equal, left, right, pos]

lemma Moments.loss (M : Moments μ ν) (ht : Small t) (a b : S)
    (hm : mass μ a t + mass ν b t ≤ 32*t^2) :
    dist a b ≤ 66*t^2 ∧ H * dist a b - 10^25*t^4 ≤ mass μ a t + mass ν b t := by
  have hα : 0 ≤ mass μ a t := measureReal_nonneg
  have hβ : 0 ≤ mass ν b t := measureReal_nonneg
  have hd : dist a b ≤ 66*t^2 := by
    obtain ⟨f, hf, h⟩ := M.coord a b
    have h4 : t^4 ≤ t^2 := by nlinarith only [ht.sq, sq_nonneg t]
    linarith only [hf.cost zero_le_one a b t, h, hm, h4,
      mul_le_mul_of_nonneg_left (abs_le.mp (hf.bound b)).2 hβ,
      mul_le_mul_of_nonneg_left (abs_le.mp (hf.bound a)).1 hα]
  refine ⟨hd, ?_⟩
  obtain ⟨f, hf, ha, hb⟩ := M.test a b
  have hc := hf.cost (by norm_num) a b t
  rw [ha, mul_zero, sub_zero] at hc
  have hl := mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr (show mass ν b t ≤ 1 from measureReal_le_one))
  have aux := mul_le_mul (show mass ν b t ≤ 32*t^2 by linarith only [hm, hα])
    (mul_le_mul H_bounds.2.le hd dist_nonneg (by norm_num))
    (mul_nonneg (show 0 ≤ H by linarith only [H_bounds.1]) dist_nonneg) (by positivity)
  linarith only [hc, hl, aux, pow_le_pow_left₀ dist_nonneg hd 2,
    mul_nonneg hβ (sq_nonneg (dist a b)), show 0 ≤ t^4 by positivity]

end Dipole
