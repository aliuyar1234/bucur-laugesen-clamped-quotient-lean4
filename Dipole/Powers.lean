module

public import Dipole.Scale
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-! Scalar inequalities for the four-pole reduction in §4. We prove the Taylor
estimate using a Lipschitz bound on the first derivative, including at zero. -/

@[expose] public section
noncomputable section
namespace Dipole

def pairing (p u v : ℝ) : ℝ := |u| ^ (p-2) * u * v

lemma pow_split {p x : ℝ} (hp : 2 < p) (hx : 0 ≤ x) :
    x ^ (p-2) * x^2 = x ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hx (by linarith) (by norm_num), sub_add_cancel]

lemma pairing_self {p : ℝ} (hp : 2 < p) (x : ℝ) : pairing p x x = |x| ^ p := by
  unfold pairing
  rw [mul_assoc, ← sq, ← sq_abs, pow_split hp (abs_nonneg _)]

lemma tangent {p : ℝ} (hp : 2 < p) (u v : ℝ) :
    p * pairing p u v - (p-1) * |u| ^ p ≤ |v| ^ p := by
  have hp0 : 0 < p := by linarith
  rcases (abs_nonneg u).eq_or_lt with hz | hu
  · rw [show u = 0 by simpa using hz.symm]
    simp only [pairing, abs_zero, mul_zero, zero_mul, sub_zero, Real.zero_rpow hp0.ne']
    positivity
  have aux := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ |v| / |u| - 1 by linarith [div_nonneg (abs_nonneg v) hu.le])
    (show 1 ≤ p by linarith)
  rw [add_sub_cancel, Real.div_rpow (abs_nonneg _) hu.le,
    le_div_iff₀ (by positivity)] at aux
  have hconv : |v| / |u| * |u| ^ p = |u| ^ (p-2) * |u| * |v| := by
    rw [← pow_split hp hu.le]
    field_simp
  have ht := le_abs_self (pairing p u v)
  unfold pairing at ht ⊢
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)] at ht
  linarith only [aux, mul_le_mul_of_nonneg_left ht hp0.le, congrArg (p * ·) hconv]

lemma clarkson (x y : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |(x+y)/2| ^ p + |(x-y)/2| ^ p ≤ (|x| ^ p + |y| ^ p)/2 := by
  have hp2 : 1 ≤ p/2 := by linarith
  have sq (x : ℝ) : (x^2) ^ (p/2) = |x| ^ p := by
    rw [Real.rpow_div_two_eq_sqrt p (sq_nonneg x), Real.sqrt_sq_eq_abs]
  simp only [← sq]
  refine (Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) hp2).trans ?_
  have cv := (convexOn_rpow hp2).2
    (Set.mem_Ici.mpr (sq_nonneg x)) (Set.mem_Ici.mpr (sq_nonneg y))
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at cv
  rw [show ((x+y)/2)^2 + ((x-y)/2)^2 = 1/2*x^2 + 1/2*y^2 by ring]
  linarith only [cv]

private lemma grad_ordered {x y r M : ℝ} (hxy : |y| ≤ |x|) (hx : |x| ≤ M)
    (hr : 0 < r) (hr' : r ≤ 1) :
    abs (|x| ^ r * x - |y| ^ r * y) ≤ 2 * M ^ r * |x-y| := by
  have hpow : |x| ^ r * |y| ≤ |y| ^ r * |x| := by
    rcases (abs_nonneg y).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hr.ne', zero_mul, mul_zero]
    have hdiv := Real.rpow_le_self_of_one_le (one_le_div h |>.mpr hxy) hr'
    rw [Real.div_rpow (abs_nonneg x) h.le, div_le_div_iff₀ (by positivity) h,
      mul_comm |x|] at hdiv
    exact hdiv
  have hstep : |(|x| ^ r - |y| ^ r) * y| ≤ |x| ^ r * |x-y| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg y) hxy hr.le))]
    have htri := abs_sub_abs_le_abs_sub x y
    linarith only [hpow, mul_le_mul (Real.rpow_le_rpow (abs_nonneg y) hxy hr.le) htri
      (sub_nonneg.mpr hxy) (Real.rpow_nonneg (abs_nonneg x) r)]
  rw [show |x| ^ r * x - |y| ^ r * y = |x| ^ r * (x-y) + (|x| ^ r - |y| ^ r) * y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  linarith only [hstep, mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg x) hx hr.le) (abs_nonneg (x-y))]

private lemma grad_bound {x y r M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hr : 0 < r) (hr' : r ≤ 1) :
    abs (|x| ^ r * x - |y| ^ r * y) ≤ 2 * M ^ r * |x-y| := by
  rcases le_total |y| |x| with h | h
  · exact grad_ordered h hx hr hr'
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact grad_ordered h hy hr hr'

lemma taylor (z g : ℝ) {p : ℝ} (hp : 2 < p) (hp' : p ≤ 3) :
    |z+g| ^ p ≤ |z| ^ p + p * |z| ^ (p-2) * z * g +
      3 * (|z| ^ (p-2) * g^2 + |g| ^ p) := by
  let D (x : ℝ) := |x| ^ (p-2) * x
  let M := |z| + |g|
  have ha : 0 < p-2 := by linarith
  have hb : p-2 ≤ 1 := by linarith
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let F (s : ℝ) := |z+s*g| ^ p - p * D z * g * s - 3 * M ^ (p-2) * g^2 * s^2
  let F' (s : ℝ) := p * (D (z+s*g) - D z) * g - 6 * M ^ (p-2) * g^2 * s
  have derivF (s : ℝ) : HasDerivAt F (F' s) s := by
    have d : HasDerivAt (fun x : ℝ => z+x*g) g s := by
      simpa using ((hasDerivAt_id' s).mul_const g).const_add z
    have d₁ := (hasDerivAt_abs_rpow (z+s*g) (show 1 < p by linarith)).comp s d
    have d₂ := (hasDerivAt_id' s).const_mul (p * D z * g)
    have d₃ := ((hasDerivAt_id' s).pow 2).const_mul (3 * M ^ (p-2) * g^2)
    convert (d₁.sub d₂).sub d₃ using 1
    · rfl
    unfold F' D
    ring
  have dec : AntitoneOn F (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Icc _ _)
      (fun s _ => (derivF s).continuousAt.continuousWithinAt)
      (fun s _ => (derivF s).hasDerivWithinAt)
    intro s hs
    obtain ⟨hs0, hs1⟩ := Set.mem_Icc.mp (interior_subset hs)
    have hx : |z+s*g| ≤ M := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg hs0]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hs1) _
    have hy : |z| ≤ M := le_add_of_nonneg_right (abs_nonneg _)
    have bound : |D (z+s*g) - D z| ≤ 2 * M ^ (p-2) * (s*|g|) := by
      simpa [D, abs_mul, abs_of_nonneg hs0] using grad_bound hx hy ha hb
    have aux := mul_le_mul (mul_le_mul hp' bound (abs_nonneg _) (by norm_num))
      (le_refl |g|) (abs_nonneg _) (by positivity)
    have ab := le_abs_self (p * (D (z+s*g) - D z) * g)
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < p by linarith)] at ab
    unfold F'
    linarith only [ab, aux, congrArg (fun x : ℝ => 6 * M ^ (p-2) * s * x) (sq_abs g)]
  have step := dec (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [F, D, mul_one, one_pow, one_mul, mul_zero, zero_mul, add_zero, sub_zero,
    zero_pow (by decide : 2 ≠ 0)] at step
  have haux : |g| ^ (p-2) * g^2 = |g| ^ p := by
    rw [← sq_abs g, ← Real.rpow_two,
      ← Real.rpow_add_of_nonneg (abs_nonneg _) ha.le (by norm_num), sub_add_cancel]
  have hsum := mul_le_mul_of_nonneg_right
    (Real.rpow_add_le_add_rpow (abs_nonneg z) (abs_nonneg g) ha.le hb) (sq_nonneg g)
  unfold M at step
  linarith only [step, hsum, haux]

lemma taylor_mix {p α β : ℝ} (hp : 2 < p) (hp' : p ≤ 3) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hm : α+β ≤ 1) (z x y : ℝ) :
    |z + (α*x + β*y)| ^ p ≤ |z| ^ p + p * (α * pairing p z x + β * pairing p z y) +
      3 * (α+β)^2 * (|z| ^ p + 2 * (|x| ^ p + |y| ^ p)) := by
  let M := max |x| |y|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmp : M ^ p ≤ |x| ^ p + |y| ^ p := by
    rcases le_total |x| |y| with h | h
    · rw [show M = |y| from max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [show M = |x| from max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have hm0 := add_nonneg hα hβ
  have hg : |α*x+β*y| ≤ (α+β)*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
  have hgp := Real.rpow_le_rpow (abs_nonneg _) hg (show 0 ≤ p by linarith)
  rw [Real.mul_rpow hm0 hM] at hgp
  have hsmall := Real.rpow_le_rpow_of_exponent_ge' hm0 hm (by norm_num) hp.le
  rw [Real.rpow_two] at hsmall
  have h2 : |z| ^ (p-2) * M^2 ≤ |z| ^ p + M ^ p := by
    rcases le_total |z| M with h | h
    · refine le_trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) h (by linarith)) (sq_nonneg M)) ?_
      rw [pow_split hp hM]
      exact le_add_of_nonneg_left (by positivity)
    · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM h 2) (by positivity)) ?_
      rw [pow_split hp (abs_nonneg _)]
      exact le_add_of_nonneg_right (by positivity)
  have hg2 := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs, mul_pow] at hg2
  refine (taylor z (α*x+β*y) hp hp').trans ?_
  unfold pairing
  linarith only [hgp, mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hM p),
    mul_le_mul_of_nonneg_left hg2 (Real.rpow_nonneg (abs_nonneg z) (p-2)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (α+β)),
    mul_le_mul_of_nonneg_left hmp (sq_nonneg (α+β))]

end Dipole
