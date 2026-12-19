module

public import Dipole.Normalization
public import Dipole.Ball

/-! The one-sided cross estimate and the concrete Newton kernel on ℝ³. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set

variable {a b c : E} {p t : ℝ}

private lemma quarter (ht : 0 < t) (hac : t^4 ≤ dist a c) (x : E) :
    (min (N a x) (N c x)) ^ (1/4:ℝ) ≤ 2/t := by
  have aux (y : E) (hy : t^4/2 ≤ dist x y) : N y x ≤ (2/t)^4 := by
    refine (inv_anti₀ (by positivity) hy).trans ?_
    field_simp
    norm_num
  have h : min (N a x) (N c x) ≤ (2/t)^4 := by
    have tr := dist_triangle a x c
    rw [dist_comm a x] at tr
    rcases le_total (t^4/2) (dist x a) with h | h
    · exact (min_le_left _ _).trans (aux a h)
    · exact (min_le_right _ _).trans (aux c (by linarith))
  refine (rpow_le_rpow (le_min (nonneg _ _) (nonneg _ _)) h (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [← rpow_natCast_mul (by positivity)]
  norm_num

private lemma separated_point (ht : 0 < t) (hp : 2 < p) (hac : t^4 ≤ dist a c) (b x : E) :
    pairing p (Z N a b x) (N c x) ≤ 2/t * (N a x ^ (p-1/4) + N c x ^ (p-1/4)) := by
  let m := min (N a x) (N c x)
  let M := max (N a x) (N c x)
  have hm : 0 ≤ m := le_min (nonneg _ _) (nonneg _ _)
  have hM : 0 ≤ M := (nonneg a x).trans (le_max_left _ _)
  have hi : pairing p (Z N a b x) (N c x) ≤ M ^ (p-2) * (m*M) := by
    rcases le_total (Z N a b x) 0 with h | h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg (abs_nonneg _) _) h) (nonneg _ _))
        (by positivity)
    have hz : Z N a b x ≤ N a x := sub_le_self _ (nonneg b x)
    have eq : m*M = N a x * N c x := min_mul_max _ _
    unfold pairing
    rw [abs_of_nonneg h, mul_assoc, eq]
    exact mul_le_mul (rpow_le_rpow h (hz.trans (le_max_left _ _)) (by linarith))
      (mul_le_mul_of_nonneg_right hz (nonneg c x)) (mul_nonneg h (nonneg c x)) (rpow_nonneg hM _)
  have split : m ^ (1/4:ℝ) * m ^ (3/4:ℝ) = m := by
    rw [← rpow_add_of_nonneg hm (by norm_num) (by norm_num),
      show (1/4:ℝ)+3/4 = 1 by norm_num, rpow_one]
  calc
    _ ≤ M ^ (p-2) * (m*M) := hi
    _ = M ^ (p-2) * ((m ^ (1/4:ℝ) * m ^ (3/4:ℝ))*M) := by rw [split]
    _ ≤ M ^ (p-2) * ((2/t * M ^ (3/4:ℝ))*M) := by
      have hq : m ^ (1/4:ℝ) ≤ 2/t := quarter ht hac x
      have mm : m ≤ M := min_le_max
      gcongr
    _ = 2/t * M ^ (p-1/4) := by
      rw [show p-1/4 = (p-2+3/4)+1 by ring, rpow_add_one' hM (by linarith),
        rpow_add_of_nonneg hM (by linarith) (by norm_num)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_power (nonneg a x) (nonneg c x) _) (by positivity)

private lemma inner_bound (ha : ‖a‖ ≤ 1) (hp : 5/2 ≤ p) (hp' : p < 3) :
    (∫ x in ball 0 2, N a x ^ (p-1/4)) ≤ 192 := by
  refine (local_power ha (show p-1/4 < 3 by linarith)).2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have pow : (3:ℝ) ^ (3-(p-1/4)) ≤ 3 := rpow_le_self_of_one_le (by norm_num) (by linarith)
  linarith only [hp', mul_le_mul Real.pi_lt_four.le pow (by positivity) (by norm_num)]

lemma separated_raw (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (ht : Small t) (hp : 5/2 ≤ p) (hp' : p < 3) (hac : t^4 ≤ dist a c) :
    (∫ x, pairing p (Z N a b x) (N c x)) ≤ 10^4/t := by
  have hp2 : 2 < p := by linarith
  have ht0 := ht.pos
  let f (x : E) := pairing p (Z N a b x) (N c x)
  have hi : Integrable f := cross_int ha hb hc hp2 hp'
  have near : (∫ x in ball 0 2, f x) ≤ 768/t := by
    have hq : p-1/4 < 3 := by linarith
    have ia := (local_power ha hq).1
    have ic := (local_power hc hq).1
    have bound := setIntegral_mono_on hi.integrableOn
      (Integrable.const_mul (Integrable.add ia ic) (2/t)) measurableSet_ball
      (fun x _ => separated_point ht0 hp2 hac b x)
    simp only [Pi.add_apply, integral_const_mul, integral_add ia ic] at bound
    exact bound.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (inner_bound ha hp hp') (inner_bound hc hp hp')) (by positivity)).trans
      (le_of_eq (by ring)))
  have far : (∫ x in (ball 0 2)ᶜ, f x) ≤ 1024 := by
    have rad := (outside 0 (by norm_num : (0:ℝ) < 2)
      (show 3 < 2*p-1 by linarith)).scale 128
    refine (setIntegral_mono_on hi.integrableOn rad.int measurableSet_ball.compl
      (fun x hx => (le_abs_self _).trans (far_pairing ha hb hc hx hp2 hp'.le))).trans ?_
    rw [rad.eqn, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    have pow : (2:ℝ) ^ (3-(2*p-1)) ≤ 1/2 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show 3-(2*p-1) ≤ -1 by linarith)).trans ?_
      rw [rpow_neg_one]; norm_num
    linarith only [hp, mul_le_mul Real.pi_lt_four.le pow (by positivity) (by norm_num)]
  rw [← integral_add_compl measurableSet_ball hi]
  refine (add_le_add near far).trans ?_
  field_simp
  linarith only [ht.le]

def dx (p : ℝ) : Measure E := ENNReal.ofReal (K p)⁻¹ • volume
def J (p : ℝ) (a b c : E) := (K p)⁻¹ * ∫ x, pairing p (Z N a b x) (N c x)

lemma dx_value (hp : 0 < K p) {f : E → ℝ} (hf : Integrable f) :
    HasValue (dx p) f ((K p)⁻¹ * ∫ x, f x) := by
  unfold dx
  exact ⟨hf.smul_measure ENNReal.ofReal_ne_top, by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]⟩

theorem kernel {S : Type*} [MetricSpace S] {y : S → E} (iso : Isometry y)
    (ball : ∀ a, ‖y a‖ ≤ 1) (ht : Small t) (hp : p = 3 - t^3) :
    Kernel (dx p) (fun a => N (y a)) (fun a b c => J p (y a) (y b) (y c)) p t := by
  obtain ⟨hp5, hp3⟩ := ht.exponents hp
  have hp2 : 2 < p := by linarith
  have hk := K_pos hp5 hp3
  have he : 3-p = t^3 := by linarith
  constructor
  · intro a b
    rw [← iso.dist_eq]
    linarith only [dist_le_norm_add_norm (y a) (y b), ball a, ball b]
  · intro a b
    have h := dx_value hk (energy_int (ball a) (ball b) hp2 hp3)
    have eq : (K p)⁻¹ * energy p (y a) (y b) = dist a b ^ (t^3) := by
      rw [scaling _ _ hp2 hp3, iso.dist_eq, he, inv_mul_cancel_left₀ hk.ne']
    rw [← eq]
    exact h
  · intro a b c
    exact dx_value hk (cross_int (ball a) (ball b) (ball c) hp2 hp3)
  · intro a b
    unfold J
    rw [mirror, mul_neg]
  · intro a b c hac
    have hk' : (K p)⁻¹ ≤ t^3 := by
      rw [← he]
      have h := inv_anti₀ (one_div_pos.mpr (sub_pos.mpr hp3)) (norm_lower hp5 hp3)
      simpa using h
    rw [← iso.dist_eq] at hac
    have h := separated_raw (ball a) (ball b) (ball c) ht hp5 hp3 hac
    have ht0 := ht.pos
    unfold J
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hk.le)).trans
      ((mul_le_mul_of_nonneg_right hk' (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)

end Dipole.Newton
