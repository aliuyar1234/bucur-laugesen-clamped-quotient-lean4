module

public import Dipole.Source
public import Dipole.Moments

/-! The ball bound, conditional on the kernel, moment and representation
facts. No concentration of the original laws is assumed. -/

@[expose] public section
noncomputable section
namespace Dipole
open MeasureTheory

variable {t A p : ℝ}

lemma Small.exponents (ht : Small t) (hp : p = 3 - t^3) : 5/2 ≤ p ∧ p < 3 := by
  have h0 := ht.pos
  constructor <;> linarith only [hp, ht.cube, show 0 < t^3 by positivity]

private lemma tail_cost (ht : Small t) {w d base drop : ℝ} (hw : 0 ≤ w)
    (sep : 0 < w → t^4 ≤ d) (hb : 1 - t^2 ≤ base)
    (mid : base - drop/2 + d ^ (t^3) / 8 ≤ 1 + t^3) : w/16 ≤ w * drop := by
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  have h0 := ht.pos
  have hd := ht.cutoff.trans (Real.rpow_le_rpow (by positivity)
    (show t^4/2 ≤ d by linarith only [sep h, show 0 ≤ t^4 by positivity]) (by positivity))
  have loss : 1/16 ≤ drop := by linarith only [mid, hb, hd, ht.cube_le_sq, ht.sq]
  linarith only [mul_le_mul_of_nonneg_left loss hw]

private lemma finish_ball (ht : Small t) (hp : p = 3 - t^3) {m d : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 32*t^2) (hd : 0 ≤ d) (hd' : d ≤ 66*t^2)
    (hc : H*d - 10^25*t^4 ≤ m)
    (energy : A ≤ (1 - p*m/2) * d ^ (t^3) + 3*m*10^4*t^2 + 30*m^2) : A ≤ upper t := by
  have h0 := ht.pos
  have hr : k*d ≤ 1 := (mul_le_mul k_bounds.2.le hd' hd (by norm_num)).trans
    (by linarith only [ht.sq])
  have small : t^3 * m ≤ 32*t^4 := by
    linarith only [mul_le_mul ht.cube_le_sq hm' hm (by positivity), show 0 ≤ t^4 by positivity]
  have lin : k*d - p*m/2 ≤ 10^26 * t^4 := by
    rw [hp, k]
    linarith only [hc, small, show 0 ≤ t^4 by positivity]
  have hpow : d ^ (t^3) ≤ 2 :=
    (ht.power_le hd (by linarith only [hd', ht.sq])).trans (by linarith only [ht.cube])
  refine le_trans ?_ (ht.optimize hd hr)
  linarith only [energy, mul_le_mul lin hpow (Real.rpow_nonneg hd _) (by positivity),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg t), pow_le_pow_left₀ hm hm' 2,
    show 0 ≤ t^4 by positivity]

variable {X : Type*} [MeasurableSpace X] {dx : Measure X}
  {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N : S → X → ℝ} {J : S → S → S → ℝ} {u : X → ℝ} {g : S → ℝ}

/-- `S` contains both source supports. `repr` is Fubini applied to
the representation by potentials, paired against `p |u|^(p-2) u`. -/
theorem ball_bound (ht : Small t) (hp : p = 3 - t^3)
    (K : Kernel dx N J p t) (D : Dual dx N u g A p) (M : Moments μ ν)
    (hg : Continuous g) (repr : (∫ x, g x ∂μ) - (∫ x, g x ∂ν) = p*A) : A ≤ upper t := by
  rcases le_total A (1-t^2) with hlow | hhigh
  · exact hlow.trans ht.low_score
  have hp2 : 2 < p := by linarith only [(ht.exponents hp).1]
  have hp3 := (ht.exponents hp).2.le
  obtain ⟨a, P, ha, hP, hμ⟩ := extremal_pair μ t hg
  obtain ⟨b, T, hb, hT, hν⟩ := extremal_pair ν t (g := fun x => -g x) hg.neg
  rw [integral_neg] at hν
  let α := mass μ a t
  let β := mass ν b t
  have hα : 0 ≤ α := measureReal_nonneg
  have hβ : 0 ≤ β := measureReal_nonneg
  have support : A ≤ g a - g b + (α * (g P - g a) + β * (g b - g T)) - (p-1)*A := by
    unfold α β
    linarith only [repr, hμ, hν]
  have base : 1 - t^2 ≤ g a - g b - (p-1)*A := by
    linarith only [hhigh, support, mul_le_mul_of_nonneg_left (ha P) hα,
      mul_le_mul_of_nonneg_left (hb T) hβ]
  have left : α/16 ≤ α * (g a - g P) := by
    apply tail_cost ht hα hP base
    linarith only [K.midpoint D ht hp2 hp3 a b P b a P (by intro x; unfold Z; ring)]
  have right : β/16 ≤ β * (g T - g b) := by
    apply tail_cost ht hβ hT base
    rw [dist_comm b T]
    linarith only [K.midpoint D ht hp2 hp3 a b a T T b (by intro x; unfold Z; ring)]
  have hm : α + β ≤ 32*t^2 := by
    linarith only [left, right, support, hhigh, K.support D hp2 a b,
      K.power ht a b, ht.cube_le_sq, sq_nonneg t]
  obtain ⟨hd, hc⟩ := M.loss ht a b hm
  exact finish_ball ht hp (add_nonneg hα hβ) hm dist_nonneg hd hc
    (support.trans (K.four D ht hp2 hp3 a b P T hα hβ (by linarith only [hm, ht.sq]) hP hT))

end Dipole
