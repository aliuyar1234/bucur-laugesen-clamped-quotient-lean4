module

public import Dipole.Powers
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The integral estimates behind §4. The measure `dx` in the application is
Lebesgue measure divided by Kₚ. `Kernel` records the required facts from §2,
and `Dual` records the integrals against one compactly supported test `u`.
Individual poles need not belong to Lᵖ. -/

@[expose] public section
noncomputable section
namespace Dipole
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {dx : Measure X}

/-- We always carry integrability with a claimed integral value. -/
structure HasValue (dx : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  int : Integrable f dx
  eqn : (∫ x, f x ∂dx) = a

namespace HasValue
variable {f g : X → ℝ} {a b : ℝ}

lemma add (h : HasValue dx f a) (k : HasValue dx g b) :
    HasValue dx (fun x => f x + g x) (a+b) :=
  ⟨h.int.add k.int, by rw [integral_add h.int k.int, h.eqn, k.eqn]⟩

lemma sub (h : HasValue dx f a) (k : HasValue dx g b) :
    HasValue dx (fun x => f x - g x) (a-b) :=
  ⟨h.int.sub k.int, by rw [integral_sub h.int k.int, h.eqn, k.eqn]⟩

lemma scale (h : HasValue dx f a) (c : ℝ) :
    HasValue dx (fun x => c * f x) (c*a) :=
  ⟨h.int.const_mul c, by rw [integral_const_mul, h.eqn]⟩

lemma div (h : HasValue dx f a) (c : ℝ) :
    HasValue dx (fun x => f x / c) (a/c) :=
  ⟨h.int.div_const c, by rw [integral_div, h.eqn]⟩

lemma mono (h : HasValue dx f a) (k : HasValue dx g b) (hfg : ∀ x, f x ≤ g x) : a ≤ b := by
  rw [← h.eqn, ← k.eqn]
  exact integral_mono h.int k.int hfg

end HasValue

variable {S : Type*} [MetricSpace S] {N : S → X → ℝ} {g : S → ℝ}
  {u : X → ℝ} {J : S → S → S → ℝ} {p t A : ℝ}

def Z (N : S → X → ℝ) (a b : S) (x : X) := N a x - N b x

structure Kernel (dx : Measure X) (N : S → X → ℝ) (J : S → S → S → ℝ) (p t : ℝ) : Prop where
  diam : ∀ a b : S, dist a b ≤ 2
  energy : ∀ a b, HasValue dx (fun x => |Z N a b x| ^ p) (dist a b ^ (t^3))
  cross : ∀ a b c, HasValue dx (fun x => pairing p (Z N a b x) (N c x)) (J a b c)
  mirror : ∀ a b, J a b b = -J a b a
  separated : ∀ a b c, t^4 ≤ dist a c → J a b c ≤ 10^4 * t^2

structure Dual (dx : Measure X) (N : S → X → ℝ) (u : X → ℝ) (g : S → ℝ) (A p : ℝ) : Prop where
  score : HasValue dx (fun x => |u x| ^ p) A
  linear : ∀ a, HasValue dx (fun x => p * pairing p (u x) (N a x)) (g a)

lemma Small.power_le (ht : Small t) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) :
    d ^ (t^3) ≤ 1 + t^3 := by
  have h0 := ht.pos
  refine (Real.rpow_le_rpow hd hd' (by positivity)).trans ?_
  simpa only [one_add_one_eq_two, mul_one] using
    rpow_one_add_le_one_add_mul_self (by norm_num : (-1:ℝ) ≤ 1)
    (show 0 ≤ t^3 by positivity) (show t^3 ≤ 1 by linarith only [ht.cube])

namespace Kernel
variable (K : Kernel dx N J p t)
include K

lemma power (ht : Small t) (a b : S) : dist a b ^ (t^3) ≤ 1+t^3 :=
  ht.power_le dist_nonneg (K.diam a b)

lemma half (hp : 2 < p) (a b : S) : J a b a = dist a b ^ (t^3) / 2 := by
  have h := ((K.cross a b a).sub (K.cross a b b)).eqn
  have aux (x : X) : pairing p (Z N a b x) (N a x) - pairing p (Z N a b x) (N b x) =
      |Z N a b x| ^ p := by
    rw [← pairing_self hp]
    unfold pairing Z
    ring
  simp_rw [aux] at h
  rw [(K.energy a b).eqn, K.mirror] at h
  linarith

lemma support (D : Dual dx N u g A p) (hp : 2 < p) (a b : S) :
    g a - g b - (p-1)*A ≤ dist a b ^ (t^3) := by
  apply (((D.linear a).sub (D.linear b)).sub (D.score.scale (p-1))).mono (K.energy a b)
  intro x
  convert tangent hp (u x) (Z N a b x) using 1
  unfold pairing Z
  ring

/-- One of the two poles of the base dipole may move. -/
lemma midpoint (D : Dual dx N u g A p) (ht : Small t) (hp : 2 < p) (hp' : p ≤ 3)
    (a b c d i j : S) (move : ∀ x, Z N a b x - Z N c d x = Z N i j x) :
    (g a - g b + (g c - g d))/2 - (p-1)*A + dist i j ^ (t^3) / 8 ≤ 1 + t^3 := by
  have lhs := (((((D.linear a).sub (D.linear b)).add
    ((D.linear c).sub (D.linear d))).div 2).sub (D.score.scale (p-1))).add ((K.energy i j).div 8)
  have rhs := ((K.energy a b).add (K.energy c d)).div 2
  refine (lhs.mono rhs ?_).trans (by linarith only [K.power ht a b, K.power ht c d])
  intro x
  refine le_trans ?_ (clarkson (Z N a b x) (Z N c d x) hp.le)
  refine add_le_add ?_ ?_
  · convert tangent hp (u x) ((Z N a b x + Z N c d x)/2) using 1
    unfold pairing Z
    ring
  · rw [move x, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
      Real.div_rpow (abs_nonneg _) (by norm_num)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp').trans (by norm_num)

private lemma cross_cost (hp : 2 < p) (a b c : S) {w : ℝ} (hw : 0 ≤ w)
    (hc : 0 < w → t^4 ≤ dist a c) :
    w * (J a b c - J a b a) ≤ w * (10^4 * t^2 - dist a b ^ (t^3)/2) := by
  rcases hw.eq_or_lt with hw0 | hw0
  · simp [← hw0]
  rw [K.half hp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (K.separated a b c (hc hw0)) le_rfl) hw

/-- The affine lower support at `u`, evaluated on the four-pole replacement,
is bounded above by the Taylor estimate at the base dipole. -/
theorem four (D : Dual dx N u g A p) (ht : Small t) (hp : 2 < p) (hp' : p ≤ 3)
    (a b P T : S) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hm : α+β ≤ 1)
    (hP : 0 < α → t^4 ≤ dist a P) (hT : 0 < β → t^4 ≤ dist b T) :
    g a - g b + (α * (g P - g a) + β * (g b - g T)) - (p-1)*A ≤
      (1 - p*(α+β)/2) * dist a b ^ (t^3) + 3*(α+β)*10^4*t^2 + 30*(α+β)^2 := by
  have lhs := (((D.linear a).sub (D.linear b)).add
    ((((D.linear P).sub (D.linear a)).scale α).add
      (((D.linear b).sub (D.linear T)).scale β))).sub (D.score.scale (p-1))
  have crossTerms := ((((K.cross a b P).sub (K.cross a b a)).scale α).add
    (((K.cross b a T).sub (K.cross b a b)).scale β)).scale p
  have err := ((K.energy a b).add (((K.energy P a).add (K.energy b T)).scale 2)).scale
    (3 * (α+β)^2)
  have rhs := ((K.energy a b).add crossTerms).add err
  refine (lhs.mono rhs ?_).trans ?_
  · intro x
    refine le_trans ?_ (le_trans (tangent hp (u x) (Z N a b x + (α*Z N P a x + β*Z N b T x)))
      ((taylor_mix hp hp' hα hβ hm (Z N a b x) (Z N P a x) (Z N b T x)).trans ?_))
    · unfold pairing Z
      exact le_of_eq (by ring)
    · unfold pairing Z
      rw [abs_sub_comm (N b x) (N a x)]
      exact le_of_eq (by ring)
  · have hT' := K.cross_cost hp b a T hβ hT
    rw [dist_comm b a] at hT'
    have lin := mul_le_mul_of_nonneg_left (add_le_add (K.cross_cost hp a b P hα hP) hT')
      (show 0 ≤ p by linarith)
    have sum : dist a b ^ (t^3) + 2*(dist P a ^ (t^3) + dist b T ^ (t^3)) ≤ 10 := by
      linarith only [K.power ht a b, K.power ht P a, K.power ht b T, ht.cube]
    linarith only [lin, mul_le_mul_of_nonneg_left sum (sq_nonneg (α+β)),
      mul_le_mul_of_nonneg_right hp' (mul_nonneg (add_nonneg hα hβ) (sq_nonneg t))]

end Kernel
end Dipole
