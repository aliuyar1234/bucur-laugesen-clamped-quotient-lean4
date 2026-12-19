module

public import Dipole.Energy

/-! §6: applying the boundary cost, and comparison with the unit ball. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Filter
open scoped Topology

variable {p t : ℝ}

private lemma normalize (ht : Small t) (hp : p = 3-t^3) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), W t - 10^4 * (t^3)^2 ≤ score p (test s (dStar t)) := by
  obtain ⟨hp5, hp3⟩ := ht.exponents hp
  have hk := K_pos hp5 hp3
  have hn := norm_lower hp5 hp3
  have he : 3-p = t^3 := by linarith only [hp]
  rw [one_div, inv_le_comm₀ (by linarith) hk, he] at hn
  filter_upwards [trial_energy (gap_star ht) ht.d_bounds.2.1 hp5 hp3] with s e
  rw [he] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr hk.le))
  rw [mul_sub, inv_mul_cancel_left₀ hk.ne']
  unfold W
  linarith only [mul_le_mul hn ht.d_bounds.2.2 ht.d_bounds.2.1.le
    (by rw [← he]; linarith only [hp3])]

private lemma discount {x : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) (hp' : p ≤ 3) :
    1 - 3*x ≤ ((1+x)^p)⁻¹ ∧ ((1+x)^p)⁻¹ ≤ 1 := by
  have hpos : 0 < 1+x := by linarith
  refine ⟨?_, inv_le_one_of_one_le₀ (one_le_rpow (by linarith) (by linarith))⟩
  have b := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (1+x)⁻¹-1 by linarith only [inv_nonneg.mpr hpos.le]) hp
  rw [add_sub_cancel, Real.inv_rpow hpos.le] at b
  have sub : 1-x ≤ (1+x)⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos]
    nlinarith only [sq_nonneg x]
  linarith only [b, mul_le_mul_of_nonneg_left sub (show 0 ≤ p by linarith),
    mul_le_mul_of_nonneg_right hp' hx]

def chargedScore (p : ℝ) (u : E → ℝ) := score p u / (massLap u / (8*π))^p

theorem competitor (ht : Small t) (hp : p = 3-t^3) :
    ∃ u, Smooth u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧ u ≠ 0 ∧ lower t ≤ chargedScore p u := by
  have he : 0 < t^3 := pow_pos ht.pos _
  have hw : 0 ≤ W t := by linarith only [ht.weight_half]
  have hd := ht.d_bounds.2.1
  obtain ⟨hp5, hp3⟩ := ht.exponents hp
  have h0 : 0 < penalty := by norm_num [penalty]
  obtain ⟨lo, hi⟩ := discount (show 0 ≤ penalty * dStar t/2 by positivity)
    (by linarith : 1 ≤ p) hp3.le
  have diff : 3 * (penalty * dStar t/2) ≤ (1 - 3/10^9)*t^3 := by
    have ratio : 3 * penalty / (2*k) ≤ 1 - 3/10^9 := by norm_num [penalty, k, H, L]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ratio he.le)
    unfold dStar
    ring
  have err : 10^4*(t^3)^2 ≤ W t*t^3*2/10^9 := by
    linarith only [mul_le_mul_of_nonneg_right ht.cube he.le,
      mul_le_mul_of_nonneg_right ht.weight_half he.le, he]
  obtain ⟨s, hs, hm, hn⟩ := ((eventually_mem_nhdsWithin.and (test_mass (gap_star ht) hd)).and
    (normalize ht hp) |>.mono (fun s h => ⟨h.1.1, h.1.2, h.2⟩) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ massLap (test s (dStar t)) ≤ 8*π*(1+penalty*dStar t/2) ∧
        W t - 10^4 * (t^3)^2 ≤ score p (test s (dStar t))).exists
  have hu := test_smooth hs (gap_star ht)
  have hc := test_compact hs (gap_star ht)
  have pos : 0 < score p (test s (dStar t)) := by
    linarith only [hn, ht.weight_half, pow_le_pow_left₀ he.le ht.cube 2]
  have ne : test s (dStar t) ≠ 0 := by
    intro hh
    simp [hh, score, Real.zero_rpow (by linarith : p ≠ 0)] at pos
  refine ⟨_, hu, hc, test_support hs (gap_star ht), ne, ?_⟩
  have hm' := massLap_pos hu hc ne
  have le := (div_le_iff₀ (show 0 < 8*π by positivity)).mpr (by rw [mul_comm]; exact hm :
    massLap (test s (dStar t)) ≤ (1+penalty*dStar t/2)*(8*π))
  rw [chargedScore]
  refine le_trans ?_ (div_le_div_of_nonneg_left pos.le (by positivity)
    (rpow_le_rpow (by positivity) le (by linarith : 0 ≤ p)))
  rw [div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  unfold lower
  linarith only [mul_le_mul_of_nonneg_left lo hw, mul_le_mul_of_nonneg_left diff hw, err,
    mul_le_mul_of_nonneg_left hi (sq_nonneg (t^3))]

theorem admissible (ht : Small t) (hp : p = 3-t^3) : 1 ≤ p ∧ 1 < 1/p + 2/3 := by
  obtain ⟨hp5, hp3⟩ := ht.exponents hp
  exact ⟨by linarith, by linarith only [one_div_lt_one_div_of_lt (by linarith : 0 < p) hp3]⟩

theorem parameter (hp : 3-1/10^300 ≤ p) (hp' : p < 3) : ∃ t, Small t ∧ p = 3-t^3 := by
  have pos := sub_pos.mpr hp'
  let t := (3-p) ^ (1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : t^3 = 3-p := by
    unfold t
    rw [← Real.rpow_mul_natCast pos.le]
    norm_num
  refine ⟨t, ⟨ht, ?_⟩, by linarith only [he]⟩
  rw [← pow_le_pow_iff_left₀ ht.le (by norm_num) (by decide : 3 ≠ 0), he]
  rw [div_pow, one_pow, ← pow_mul]
  exact sub_le_comm.mp hp

end Dipole.Newton
