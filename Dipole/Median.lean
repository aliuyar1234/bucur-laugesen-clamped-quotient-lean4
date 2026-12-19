module

public import Dipole.Weight
public import Dipole.Harmonic

/-! A balanced sign function. To handle the cut without assuming that its
boundary is null, we differentiate the polynomial for the absolute moment. -/

@[expose] public section
noncomputable section
namespace Dipole.Newton
open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

def signCut (v : E) (c : ℝ) (η : S) : ℝ := if c ≤ ⟪(η:E),v⟫ then 1 else -1

lemma sign_meas (v : E) (c : ℝ) : Measurable (signCut v c) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const

@[simp] lemma sign_abs (v : E) (c : ℝ) (η : S) : |signCut v c η| = 1 := by
  unfold signCut; split <;> norm_num

lemma sign_at (v : E) (c : ℝ) (η : S) :
    signCut v c η * (⟪(η:E),v⟫ - c) = |⟪(η:E),v⟫ - c| := by
  unfold signCut
  split
  · rename_i h; rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  · rename_i h; rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]

def spread (a : Disc) (v : E) (c : ℝ) := ∫ η : S, |⟪(η:E),v⟫ - c| * G a η ∂σ

variable {v : E} {c : ℝ}

private lemma reduce (a : Disc) (hv : ‖v‖ = 1) (c : ℝ) :
    spread a v c = (∫ z in (-1:ℝ)..1, |z-c| * (amp a - ⟪v,amp a • scaled a⟫*z))/2 := by
  have eq (η : S) : G a η = amp a - ⟪(η:E), amp a • scaled a⟫ := by
    rw [G, real_inner_smul_right]; ring
  unfold spread
  simp_rw [eq]
  exact weighted_projection hv (f := fun z => |z-c|) (by fun_prop) _ _

theorem spread_lower (a : Disc) (hv : ‖v‖ = 1) (hc : c ∈ Icc (-1:ℝ) 1) :
    H ≤ 3 / (L * core (scaled a)) * spread a v c := by
  rw [reduce a hv]
  apply harmonic_direction _ (scaled_lt a) hc
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (amp_pos a)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by unfold amp; linarith only [sq_nonneg ‖scaled a‖])

lemma sign_integrable {g : S → ℝ} (hg : Integrable g σ) (v : E) (c : ℝ) :
    Integrable (fun η => signCut v c η * g η) σ :=
  hg.bdd_mul (c := 1) (sign_meas _ _).aestronglyMeasurable (ae_of_all _ fun _ => by simp)

private lemma support_line (a : Disc) (v : E) (c r : ℝ) :
    spread a v c - (r-c)*(∫ η, signCut v c η * G a η ∂σ) ≤ spread a v r := by
  have i (t : ℝ) : Integrable (fun η : S => |⟪(η:E),v⟫-t| * G a η) σ :=
    int_cont (Continuous.mul (by fun_prop) (G_cont a))
  have j := sign_integrable (int_cont (G_cont a)) v c
  rw [spread, spread, ← integral_const_mul, ← integral_sub (i c) (j.const_mul (r-c))]
  refine integral_mono ((i c).sub (j.const_mul _)) (i r) (fun η => ?_)
  have h := le_abs_self (signCut v c η * (⟪(η:E),v⟫-r))
  rw [abs_mul, sign_abs, one_mul] at h
  rw [← sign_at v c η]
  linarith only [mul_le_mul_of_nonneg_right h (G_nn a η)]

theorem balanced (a : Disc) (hv : ‖v‖ = 1) :
    ∃ c ∈ Icc (-1:ℝ) 1, (∫ η, signCut v c η * G a η ∂σ) = 0 := by
  let b := ⟪v,amp a • scaled a⟫
  let f (z : ℝ) := amp a * (1+z^2)/2 - b*(z^3/6-z/2)
  let g (z : ℝ) := amp a*z + b*(1-z^2)/2
  have cf : Continuous g := by unfold g; fun_prop
  have h : 0 ∈ Ioo (g (-1)) (g 1) := by
    unfold g; constructor <;> linarith only [amp_pos a]
  obtain ⟨c,hc,hzero⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 1) cf.continuousOn h
  refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
  have eq (r : ℝ) (hr : r ∈ Ioo (-1:ℝ) 1) : f r = spread a v r := by
    rw [reduce a hv, abs_affine_integral _ _ (Ioo_subset_Icc_self hr)]
  let m := ∫ η, signCut v c η * G a η ∂σ
  have hmin : IsLocalMin (fun r => f r + (r-c)*m) c := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with r hr
    change f c + (c-c)*m ≤ f r + (r-c)*m
    rw [eq _ hc, eq _ hr]
    unfold m
    linarith only [support_line a v c r]
  apply hmin.hasDerivAt_eq_zero
  have x := hasDerivAt_id' c
  have d : HasDerivAt f (g c) c := by
    convert (((((x.pow 2).const_add 1).const_mul (amp a)).div_const 2).sub
      ((((x.pow 3).div_const 6).sub (x.div_const 2)).const_mul b)) using 1
    unfold g
    push_cast
    ring
  rw [hzero] at d
  simpa [m] using! d.add ((x.sub_const c).mul_const m)

end Dipole.Newton
