import DoubleArcRigidity.Lemma9
import DoubleArcRigidity.Distribution
import DoubleArcRigidity.Rotation
import DoubleArcRigidity.Corners
import DoubleArcRigidity.Slabs
import DoubleArcRigidity.Projection

/-!
# The alternatives for `F`

Steps T6 and TF: `Ω` is open and connected, and alternative (i) or (ii)
holds for `F = Fset E`.

Route.
* `conclusion_of_standing`. The assumed Proposition 6 for `A` gives two cases.
  Slab: `slab_conclusion`. Otherwise `frontier A \ {0}` is preconnected. If it is
  empty, `A` is open (assumed Theorem 2) with `frontier A ⊆ {0}`, so `A = ∅` or
  `A = univ` by `eq_empty_or_univ`, and `alternativeI_of_eq_empty_or_univ`. If it is not
  empty, `quadrant_frontier_nonempty` and `quadrant_frontier_preconnected` (T3), then
  `jacobi_cases` (T6) gives `RotZero A` or `RotPos A`. `RotZero`:
  `rot_image_eq_of_rotZero` (T7) and `alternativeI_of_rot`. `RotPos`:
  `alternativeII_of_rotPos` (T8), with `hord` from `quadSection_ordConnected` and
  `frontier_subset_closure_ext`, and `hend` from `quadSection_endpoint`.
  When alternative (i) holds, `Omega A = ∅` is open and preconnected.
* `conclusion_Fset`: apply it to `A = Fset E`, with `standing_Fset`,
  `fibreStructure_Fset`, `lemma8_cases` for `Fset E` and `rotNonneg_Fset` (T4), and
  rewrite `Omega (Fset E) = Omega E` (`Omega_Fset`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

theorem alternativeI_of_rot {A : Set (Space k)} (hrot : ∀ t : ℝ, rot t '' A = A) :
    AlternativeI A := by
  exact ⟨hrot, Omega_eq_empty_of_rot hrot⟩

theorem alternativeI_of_eq_empty_or_univ {A : Set (Space k)} (h : A = ∅ ∨ A = univ) :
    AlternativeI A := by
  refine alternativeI_of_rot fun t => ?_
  rcases h with rfl | rfl
  · exact Set.image_empty _
  · obtain ⟨L, hL⟩ := exists_cle_rot (k := k) t
    have hLr : rot t = ⇑L := funext fun z => (hL z).symm
    rw [hLr]
    exact Set.image_univ_of_surjective L.surjective

/-- The conclusions of Step 3 for a set with the standing hypotheses, the
almost-everywhere fibre structure, the alternatives of Lemma 8 and `u ≥ 0`. -/
theorem conclusion_of_standing (h2 : Assumed_Theorem_2) (h6 : Assumed_Proposition_6)
    (hJ : Assumed_Jacobi_dichotomy) {A : Set (Space k)} (hA : Standing A)
    (hfs : FibreStructure A) (h₁ : SignCases A e₁ (fun z => z.1.re))
    (h₂ : SignCases A e₂ (fun z => z.1.im)) (hnn : RotNonneg A) :
    IsOpen (Omega A) ∧ IsPreconnected (Omega A) ∧ (AlternativeI A ∨ AlternativeII A) := by
  have hAo : IsOpen A := (h2 k A hA.isMin hA.precise).1
  have hI : AlternativeI A →
      IsOpen (Omega A) ∧ IsPreconnected (Omega A) ∧ (AlternativeI A ∨ AlternativeII A) :=
    fun h => by
      refine ⟨?_, ?_, Or.inl h⟩
      · rw [h.2]
        exact isOpen_empty
      · rw [h.2]
        exact isPreconnected_empty
  rcases h6 k A hA.isMin hA.precise with hconn | hslab
  · rcases (frontier A \ {0}).eq_empty_or_nonempty with he | hne
    · exact hI (alternativeI_of_eq_empty_or_univ
        (eq_empty_or_univ hAo hA.precise (Set.sdiff_eq_empty.1 he)))
    · have hqne := quadrant_frontier_nonempty h2 hA hne
      have hqc := quadrant_frontier_preconnected h2 hA hconn
      rcases jacobi_cases hJ hA hqc hnn with hz | hp
      · exact hI (alternativeI_of_rot (rot_image_eq_of_rotZero h2 hA hz))
      · have hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection A r y).OrdConnected :=
          fun r hr y => quadSection_ordConnected hAo hfs (frontier_subset_closure_ext h2 hA) hr y
        have hend : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection A r y).Nonempty →
            pt r 0 y ∈ A ∨ pt r (π / 2) y ∈ A :=
          fun r hr y hne' => quadSection_endpoint hAo hA.precise hA.isMin.2.1 hfs h₁ h₂ hr y hne'
        obtain ⟨ho, hc, hII⟩ := alternativeII_of_rotPos h2 hA hp hqne hqc hord hend
        exact ⟨ho, hc, Or.inr hII⟩
  · exact slab_conclusion hslab

/-- TF: `Ω_μ` is open and connected, and alternative (i) or (ii) holds for `F`. -/
theorem conclusion_Fset (h1 : Assumed_Theorem_1) (h2 : Assumed_Theorem_2)
    (h8 : Assumed_Lemma_8) (h6 : Assumed_Proposition_6) (hJ : Assumed_Jacobi_dichotomy)
    {E : Set (Space k)} (hE : Standing E) :
    IsOpen (Omega E) ∧ IsPreconnected (Omega E) ∧
      (AlternativeI (Fset E) ∨ AlternativeII (Fset E)) := by
  obtain ⟨hF, -, -, -⟩ := standing_Fset h1 hE
  obtain ⟨h₁, h₂⟩ := lemma8_cases h8 hF
  have key := conclusion_of_standing h2 h6 hJ hF (fibreStructure_Fset h1 hE) h₁ h₂
    (rotNonneg_Fset E)
  rw [Omega_Fset h1 h2 h8 hE] at key
  exact key

end DoubleArc
