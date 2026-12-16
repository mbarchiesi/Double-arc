import DoubleArcRigidity.Alternatives
import DoubleArcRigidity.Equality

/-!
# Theorem 3: assembly

Route for `rigidity`. Put `hE : Standing E := ⟨hmin, hprec⟩`.
* First assertion and the alternatives for `F`: `conclusion_Fset`.
* Second assertion: `E` is open (assumed Theorem 2), Borel and `n`-symmetric
  (`hmin`); `hord` from `quadSection_ordConnected` with `fibreStructure` and
  `frontier_subset_closure_ext`; `hend` from `quadSection_endpoint` with `lemma8_cases`;
  then `axis_alternative`, and `eq_Fset_of_axis_re` or `eq_quarterTurn_Fset_of_axis_im`.
  `Fset E` is `density1 (Fmu E)` by definition.
* Third assertion: if `E = Fset E`, rewrite the alternatives of `conclusion_Fset`. If
  `E = quarterTurn '' Fset E`, carry them with `alternativeI_quarterTurn` and
  `alternativeII_quarterTurn` (`Fset E` is Borel and `n`-symmetric by `standing_Fset`).
  Exactly one holds by `alternatives_exclusive`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-- Theorem 3 for one minimizer, from the five assumed results. -/
theorem rigidity (h1 : Assumed_Theorem_1) (h2 : Assumed_Theorem_2) (h8 : Assumed_Lemma_8)
    (h6 : Assumed_Proposition_6) (hJ : Assumed_Jacobi_dichotomy) {E : Set (Space k)}
    (hmin : IsMinimizer E) (hprec : E = density1 E) :
    (IsOpen (Omega E) ∧ IsPreconnected (Omega E)) ∧
      (E = density1 (Fmu E) ∨ E = quarterTurn '' density1 (Fmu E)) ∧
      ((AlternativeI E ∧ ¬AlternativeII E) ∨ (AlternativeII E ∧ ¬AlternativeI E)) := by
  have hE : Standing E := ⟨hmin, hprec⟩
  obtain ⟨hΩo, hΩc, hFalt⟩ := conclusion_Fset h1 h2 h8 h6 hJ hE
  have hopen : IsOpen E := (h2 k E hmin hprec).1
  have hmeas : MeasurableSet E := hmin.1
  have hsymm : IsNSymm E := hmin.2.1
  have hfs : FibreStructure E := fibreStructure h1 hE
  obtain ⟨h₁, h₂⟩ := lemma8_cases h8 hE
  have hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected :=
    fun r hr y => quadSection_ordConnected hopen hfs (frontier_subset_closure_ext h2 hE) hr y
  have hend : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).Nonempty →
      pt r 0 y ∈ E ∨ pt r (π / 2) y ∈ E :=
    fun r hr y hne => quadSection_endpoint hopen hprec hsymm hfs h₁ h₂ hr y hne
  have heq : E = Fset E ∨ E = quarterTurn '' Fset E := by
    rcases axis_alternative hopen hmeas hsymm hord hend hΩc with h | h
    · exact Or.inl (eq_Fset_of_axis_re hopen hmeas hprec hsymm hord h)
    · exact Or.inr (eq_quarterTurn_Fset_of_axis_im hopen hmeas hprec hsymm hord h)
  obtain ⟨hFst, -, -, -⟩ := standing_Fset h1 hE
  have hFm : MeasurableSet (Fset E) := hFst.isMin.1
  have hFs : IsNSymm (Fset E) := hFst.isMin.2.1
  have halt : AlternativeI E ∨ AlternativeII E := by
    rcases heq with hE' | hE'
    · rw [hE']
      exact hFalt
    · have hR : AlternativeI (quarterTurn '' Fset E) ∨ AlternativeII (quarterTurn '' Fset E) := by
        rcases hFalt with h | h
        · exact Or.inl (alternativeI_quarterTurn hFm h)
        · exact Or.inr (alternativeII_quarterTurn hFm hFs h)
      rw [hE']
      exact hR
  refine ⟨⟨hΩo, hΩc⟩, heq, ?_⟩
  rcases halt with h | h
  · exact Or.inl ⟨h, fun h' => alternatives_exclusive E ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' => alternatives_exclusive E ⟨h', h⟩⟩

/-- The goal of `Statements.lean`. -/
theorem main_goal : MainGoal := by
  intro h1 h2 h8 h6 hJ
  exact ⟨fun _ _ hmin hprec => (rigidity h1 h2 h8 h6 hJ hmin hprec).1,
    fun _ _ hmin hprec => (rigidity h1 h2 h8 h6 hJ hmin hprec).2.1,
    fun _ _ hmin hprec => (rigidity h1 h2 h8 h6 hJ hmin hprec).2.2⟩

end DoubleArc
