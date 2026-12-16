import DoubleArcRigidity.Statements

/-!
# Internal definitions

Notation used in the proof. Nothing here is part of the statement of Theorem 3, whose
definitions are in `Statements.lean`. The labels `R1`, `L2`, `T3`, … in the comments of
these files are the steps of the proof listed in the table of `README.md`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-- The standing hypotheses (S): `A` is a minimizer and `A = A^(1)`. -/
structure Standing (A : Set (Space k)) : Prop where
  isMin : IsMinimizer A
  precise : A = density1 A

/-- `F = F_μ^(1)`, the precise representative of the rearrangement of `E`. -/
def Fset (E : Set (Space k)) : Set (Space k) := density1 (Fmu E)

/-- `G_A = ℝ^n ∖ closure A`, the exterior of `A`. -/
def ext (A : Set (Space k)) : Set (Space k) := (closure A)ᶜ

/-- The quadrant section `T_A(r, y) = {θ ∈ [0, π/2] : (r ω_θ, y) ∈ A}`. -/
def quadSection (A : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) : Set ℝ :=
  {θ | θ ∈ Icc 0 (π / 2) ∧ pt r θ y ∈ A}

/-- `e₁`. -/
def e₁ : Space k := ((1 : ℂ), 0)

/-- `e₂`. -/
def e₂ : Space k := (Complex.I, 0)

/-- The `j`-th coordinate vector of `ℝ^{n-2}`. -/
def eY (j : Fin k) : Space k := (0, Pi.single j 1)

/-- `A₁`: the reflection `x₁ ↦ -x₁`. -/
def refl₁ (z : Space k) : Space k := (-(conj z.1), z.2)

/-- `A₂`: the reflection `x₂ ↦ -x₂`. -/
def refl₂ (z : Space k) : Space k := (conj z.1, z.2)

/-- The reflection `y_j ↦ -y_j`. -/
def reflY (j : Fin k) (z : Space k) : Space k := (z.1, flip j z.2)

/-- `S = R A₁`: the exchange of the first two coordinates, `(x₁, x₂, y) ↦ (x₂, x₁, y)`. -/
def swap (z : Space k) : Space k := (Complex.I * conj z.1, z.2)

/-- `A` is invariant under all translations in the direction `e`. -/
def TransInv (A : Set (Space k)) (e : Space k) : Prop :=
  ∀ t : ℝ, (fun z : Space k => z + t • e) '' A = A

end DoubleArc
