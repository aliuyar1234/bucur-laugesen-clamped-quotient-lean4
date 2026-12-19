module

public import Dipole.Plane

/-! The omitted exterior and the interior correction in §6. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Metric Real Set Filter
open scoped Topology

variable {s d p : ℝ}

def base (d : ℝ) := Z N (shift d) (shift (-d))

private lemma poles_small (hd : Gap d) : ‖shift d‖ ≤ 1/4 ∧ ‖shift (-d)‖ ≤ 1/4 := by
  simp only [norm_shift, abs_neg, abs_of_nonneg hd.1]
  constructor <;> linarith only [hd.2]

lemma base_int (hd : Gap d) (hp : 5/2 ≤ p) (hp' : p < 3) :
    Integrable (fun x => |base d x| ^ p) := by
  obtain ⟨h1, h2⟩ := poles_small hd
  exact energy_int (h1.trans (by norm_num)) (h2.trans (by norm_num)) (by linarith) hp'

private lemma exterior (hd : Gap d) (hp : 5/2 ≤ p) (hp' : p < 3) :
    (∫ x in (ball 0 (1/2))ᶜ, |base d x| ^ p) ≤ 4096*d := by
  have h0 := hd.1
  have rad := (outside 0 (by norm_num : (0:ℝ) < 1/2) (show 3 < 2*p by linarith)).scale
    ((4*d)^p)
  refine (setIntegral_mono_on (base_int hd hp hp').integrableOn rad.int
    measurableSet_ball.compl ?_).trans ?_
  · intro x hx
    simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
    have h : 1/4 ≤ ‖x‖/2 := by linarith
    obtain ⟨h1, h2⟩ := poles_small hd
    have e := far_energy (by linarith : 0 < ‖x‖) (h1.trans h) (h2.trans h)
      (show 0 ≤ p by linarith)
    rw [pole_gap hd] at e
    exact e
  rw [rad.eqn, Real.mul_rpow (by norm_num) h0]
  have k4 : (4:ℝ) ^ p ≤ 64 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hp'.le).trans (by norm_num)
  have kd := rpow_le_self_of_le_one h0 (by linarith only [hd.2]) (show 1 ≤ p by linarith)
  have k2 : (1/2:ℝ) ^ (3-2*p) ≤ 8 := by
    refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show -3 ≤ 3-2*p by linarith)).trans ?_
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have factor : 4*π*(1/2:ℝ)^(3-2*p)/(2*p-3) ≤ 64 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hp, mul_le_mul Real.pi_lt_four.le k2 (by positivity) (by norm_num)]
  have hp0 : 0 < 2*p-3 := by linarith
  exact (mul_le_mul (mul_le_mul k4 kd (by positivity) (by norm_num)) factor
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

private lemma moment_bound {a : E} (ha : ‖a‖ ≤ 1) (hp : 5/2 ≤ p) (hp' : p < 3) :
    (∫ x in ball 0 2, N a x ^ (p-1)) ≤ 144 := by
  refine (local_power ha (by linarith : p-1 < 3)).2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have pow : (3:ℝ)^(3-(p-1)) ≤ 9 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (show 3-(p-1) ≤ 2 by linarith)).trans (by norm_num)
  linarith only [hp', mul_le_mul Real.pi_lt_four.le pow (by positivity) (by norm_num)]

private lemma interior_moment (hd : Gap d) (hp : 5/2 ≤ p) (hp' : p < 3) :
    IntegrableOn (fun x => |base d x| ^ (p-1)) (ball 0 (1/2)) ∧
    (∫ x in ball 0 (1/2), |base d x| ^ (p-1)) ≤ 288 := by
  obtain ⟨h1, h2⟩ := poles_small hd
  have a := h1.trans (by norm_num : (1/4:ℝ) ≤ 1)
  have b := h2.trans (by norm_num : (1/4:ℝ) ≤ 1)
  have hr : p-1 < 3 := by linarith
  have hr0 : 0 ≤ p-1 := by linarith
  have ia := (local_power a hr).1
  have ib := (local_power b hr).1
  have hi : IntegrableOn (fun x => |base d x| ^ (p-1)) (ball 0 2) := by
    apply Integrable.mono' (Integrable.add ia ib) (by unfold base Z N; fun_prop)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact dipole_power _ _ _ hr0
  have sub : ball (0:E) (1/2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  refine ⟨hi.mono_set sub, (setIntegral_mono_set hi (ae_of_all _ (fun x => by dsimp; positivity))
    (Filter.Eventually.of_forall fun _ hx => sub hx)).trans ?_⟩
  have ineq := integral_mono hi (Integrable.add ia ib)
    (fun x => dipole_power (shift d) (shift (-d)) x hr0)
  simp only [Pi.add_apply, integral_add ia ib] at ineq
  linarith only [ineq, moment_bound a hp hp', moment_bound b hp hp']

private def retained (d p z : ℝ) := (max (|z|-3*d) 0)^p

private lemma retained_nn (d p z : ℝ) : 0 ≤ retained d p z := rpow_nonneg (le_max_right _ _) _

private lemma retained_le (hd : Gap d) (hp : 0 ≤ p) (z : ℝ) : retained d p z ≤ |z| ^ p :=
  rpow_le_rpow (le_max_right _ _) (max_le (by linarith only [hd.1]) (abs_nonneg _)) hp

private lemma retained_cont (d : ℝ) (hp : 0 ≤ p) : Continuous (retained d p) :=
  ((continuous_id.abs.sub continuous_const).max continuous_const).rpow_const (fun _ => Or.inr hp)

private lemma kept (hd : Gap d) (hp : 0 ≤ p) (hp' : p < 3) :
    Tendsto (fun s => ∫ x in ball 0 (1/2), retained d p (Z (soft s) (shift d) (shift (-d)) x))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in ball 0 (1/2), retained d p (base d x))) := by
  obtain ⟨h1, h2⟩ := poles_small hd
  have sub : ball (0:E) (1/2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have ia := (local_power (h1.trans (by norm_num)) hp').1.mono_set sub
  have ib := (local_power (h2.trans (by norm_num)) hp').1.mono_set sub
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (ia.add ib) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((retained_cont d hp).comp ((soft_smooth hs _).continuous.sub
      (soft_smooth hs _).continuous)).aestronglyMeasurable
  · filter_upwards with s
    apply ae_restrict_of_ae
    filter_upwards [volume.ae_ne (shift d), volume.ae_ne (shift (-d))] with x hx hy
    rw [Real.norm_of_nonneg (retained_nn _ _ _)]
    refine (retained_le hd hp _).trans ((rpow_le_rpow (abs_nonneg _) ?_ hp).trans
      (max_power (nonneg _ _) (nonneg _ _) _))
    unfold Z
    apply abs_le.mpr
    constructor <;> linarith only [soft_le s hx, soft_le s hy, soft_nonneg s (shift d) x,
      soft_nonneg s (shift (-d)) x, le_max_left (N (shift d) x) (N (shift (-d)) x),
      le_max_right (N (shift d) x) (N (shift (-d)) x)]
  · apply ae_restrict_of_ae
    filter_upwards [volume.ae_ne (shift d), volume.ae_ne (shift (-d))] with x hx hy
    exact (retained_cont d hp).continuousAt.tendsto.comp ((soft_lim hx).sub (soft_lim hy))

private lemma tangent_loss {z c : ℝ} (hc : |c| ≤ 3*d) (hp : 2 < p) (hp' : p < 3) :
    |z| ^ p - 9*d*|z| ^ (p-1) ≤ |z-c| ^ p := by
  have h : p * pairing p z c ≤ 9*d*|z| ^ (p-1) := by
    refine (le_abs_self _).trans ?_
    unfold pairing
    rw [abs_mul, abs_of_pos (by linarith : 0 < p), abs_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg (abs_nonneg z) _),
      ← rpow_add_one' (abs_nonneg z) (by linarith : p-2+1 ≠ 0), show p-2+1 = p-1 by ring]
    refine (mul_le_mul hp'.le (mul_le_mul_of_nonneg_left hc (by positivity))
      (by positivity) (by norm_num)).trans (le_of_eq (by ring))
  have l := tangent hp z (z-c)
  have e : pairing p z (z-c) = |z| ^ p - pairing p z c := by
    rw [← pairing_self hp]
    unfold pairing; ring
  rw [e] at l
  linarith

private lemma kept_lower (hd : Gap d) (hd' : 0 < d) (hp : 5/2 ≤ p) (hp' : p < 3) :
    K p * d ^ (3-p) - 10^4*d < ∫ x in ball 0 (1/2), retained d p (base d x) := by
  obtain ⟨hi, hm⟩ := interior_moment hd hp hp'
  have hv := base_int hd hp hp'
  have hp0 : 0 ≤ p := by linarith
  have i : Integrable (fun x => retained d p (base d x)) := by
    have hc := retained_cont d hp0
    apply hv.mono' (by unfold base Z N; fun_prop)
    refine ae_of_all _ (fun x => ?_)
    rw [Real.norm_of_nonneg (retained_nn _ _ _)]
    exact retained_le hd hp0 _
  have low := setIntegral_mono_on (Integrable.sub hv.integrableOn (Integrable.const_mul hi (9*d)))
    i.integrableOn measurableSet_ball (fun x _ => by
      let z := |base d x|
      let c := z - max (z-3*d) 0
      have hz : 0 ≤ z := abs_nonneg _
      have hc : |c| ≤ 3*d := by
        unfold c; apply abs_le.mpr; constructor <;> cases max_choice (z-3*d) 0 <;>
          linarith [le_max_left (z-3*d) 0]
      have h := tangent_loss (z := z) hc (by linarith) hp'
      rw [abs_of_nonneg hz, show z-c = max (z-3*d) 0 by unfold c; ring,
        abs_of_nonneg (le_max_right _ _)] at h
      exact h)
  rw [integral_sub' hv.integrableOn (Integrable.const_mul hi (9*d)), integral_const_mul] at low
  have total := integral_add_compl (s := ball 0 (1/2)) measurableSet_ball hv
  have scaling' : (∫ x, |base d x| ^ p) = K p*d^(3-p) := by
    change energy p (shift d) (shift (-d)) = _
    rw [scaling _ _ (by linarith) hp', pole_gap hd]
  linarith only [low, total, scaling', exterior hd hp hp', hd', mul_le_mul_of_nonneg_left hm hd.1]

private lemma test_pointwise (hs : 0 < s) (hs' : s < 1) (hd : Gap d) {x : E}
    (hx : x ∈ ball 0 (1/2)) :
    |Z (soft s) (shift d) (shift (-d)) x| - 3*d ≤ |test s d x| := by
  rw [mem_ball, dist_zero_right] at hx
  have hn := (height_le x).trans hx.le
  have hb : 0 ≤ factor x ∧ factor x ≤ 2 := by
    unfold factor τ
    constructor <;> linarith only [pow_le_pow_left₀ (abs_nonneg _) hn 2, sq_abs (height x),
      pow_le_pow_left₀ (norm_nonneg _) hx.le 2, sq_nonneg (height x), sq_nonneg ‖x‖]
  have h0 := hd.1
  have he : 0 ≤ level s d x + factor x := by
    have h := radius_pos hs (shift d) x
    have k := radius_pos hs (shift (-d)) x
    rw [level, sub_add_cancel]
    positivity
  rw [test, ite_eq_left (by linarith : ‖x‖ < 101/100), raw,
    ← sub_add_cancel (Z (soft s) _ _ x) (poly d x), ← level_eq hs]
  change |d*height x*level s d x + d*height x*factor x| - _ ≤ _
  rw [← mul_add]
  simp only [abs_mul, abs_of_nonneg he, abs_of_nonneg (φ_nn hs _), abs_of_nonneg h0]
  linarith only [mul_le_mul_of_nonneg_left (φ_lower hs (level s d x)) (mul_nonneg h0 (abs_nonneg (height x))),
    mul_le_mul_of_nonneg_left (show factor x + s ≤ 3 by linarith) (mul_nonneg h0 (abs_nonneg (height x))),
    mul_le_mul_of_nonneg_left hn h0, h0]

lemma power_int {u : E → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) (hp : 0 < p) :
    Integrable (fun x => |u x|^p) :=
  (hu.abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
    (hc.abs.comp_left (g := fun r : ℝ => r^p) (Real.zero_rpow hp.ne'))

theorem trial_energy (hd : Gap d) (hd' : 0 < d) (hp : 5/2 ≤ p) (hp' : p < 3) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), K p * d ^ (3-p) - 10^4*d ≤ ∫ x, |test s d x| ^ p := by
  have hp0 : 0 < p := by linarith
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ) < 1) : Iio (1:ℝ) ∈ 𝓝 0)
    |> mem_nhdsWithin_of_mem_nhds, (kept hd hp0.le hp').eventually_const_lt
      (kept_lower hd hd' hp hp')] with s hs hs' hl
  have i := power_int (test_smooth hs hd).continuous (test_compact hs hd) hp0
  refine hl.le.trans (le_trans ?_ (setIntegral_le_integral (s := ball 0 (1/2)) i
    (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)))
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ => retained_nn _ _ _)) i.integrableOn ?_
  filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
  exact rpow_le_rpow (le_max_right _ _) (max_le (test_pointwise hs hs' hd hx) (abs_nonneg _)) hp0.le

end Dipole.Newton
