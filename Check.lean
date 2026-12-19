import Dipole

/-! Reader's check: state the result without any project definitions, taking
both norms with respect to volume restricted to the open set as in (8). -/

set_option autoImplicit false
noncomputable section
namespace Check
open MeasureTheory Metric Laplacian Set
open scoped ContDiff

abbrev X := EuclideanSpace ℝ (Fin 3)

def clamped (p q : ℝ) (U : Set X) : ℝ :=
  sInf {r : ℝ | ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧ IsCompact (tsupport u) ∧ tsupport u ⊆ U ∧
    u ≠ 0 ∧ lpNorm (Δ u) (ENNReal.ofReal q) (volume.restrict U) /
      lpNorm u (ENNReal.ofReal p) (volume.restrict U) = r}

open Dipole.Newton in
private lemma agrees (p q : ℝ) (U : Set X) : clamped p q U = Γ p q U := by
  have eq (u : X → ℝ) (hu : Smooth u) (hs : tsupport u ⊆ U) :
      lpNorm (Δ u) (ENNReal.ofReal q) (volume.restrict U) /
      lpNorm u (ENNReal.ofReal p) (volume.restrict U) = quotient p q u := by
    unfold quotient lpNorm
    rw [eLpNorm_restrict_eq_of_support_subset (smooth_lap hu).continuous.aestronglyMeasurable
      (subset_closure.trans ((lap_support u).trans hs)),
      eLpNorm_restrict_eq_of_support_subset hu.continuous.aestronglyMeasurable (subset_closure.trans hs)]
  unfold clamped Γ
  congr 1
  ext r
  constructor
  · rintro ⟨u,hu,hk,hs,hn,h⟩
    exact ⟨u, ⟨hu,hk,hs,hn⟩, (eq u hu hs).symm.trans h⟩
  · rintro ⟨u,⟨hu,hk,hs,hn⟩,h⟩
    exact ⟨u,hu,hk,hs,hn,(eq u hu hs).trans h⟩

theorem result :
    let a : ℝ := 1 + 1/3600000
    let G := {x : X | ‖x‖^2 + (a^6-1)*(x 2)^2 < a^2}
    let B := ball (0:X) 1
    G.Nonempty ∧ IsOpen G ∧ Bornology.IsBounded G ∧ volume G = volume B ∧
    ∀ p ∈ Ico (3-1/10^300 : ℝ) 3, 1 < p ∧ ∃ δ > (0:ℝ), ∀ q ∈ Ico 1 (1+δ),
      1/q < 1/p + 2/3 ∧ clamped p q G < clamped p q B := by
  intro a G B
  have eg : G = Dipole.Newton.Ω := by
    ext x
    simp only [G, Dipole.Newton.Ω, mem_ofPred_eq, Dipole.Newton.height_eq]
    norm_num [a, Dipole.Newton.stretch, Dipole.Newton.τ]
  rw [eg]
  simp_rw [agrees]
  exact Dipole.Newton.counterexamples

#print clamped
#check result
#print axioms result
#print axioms Dipole.Newton.counterexample
#print axioms Dipole.Newton.disproof

end Check
