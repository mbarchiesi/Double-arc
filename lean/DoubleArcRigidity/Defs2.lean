import DoubleArcRigidity.Defs

/-!
# Internal definitions, second part

Abbreviations for the alternatives of the assumed Lemma 8, for the almost-everywhere
structure of the circular fibres given by the assumed Theorem 1, and for the sign of
`u = X · ν`. Two of the theorems of this file, `lemma8_cases` and `jacobi_cases`, only
unfold the assumed statements.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-- Membership in a set invariant under the translations along `e` does not change
along `e`. -/
theorem TransInv.mem_iff {A : Set (Space k)} {e : Space k} (h : TransInv A e) (z : Space k)
    (t : ℝ) : z + t • e ∈ A ↔ z ∈ A := by
  constructor
  · intro hz
    have h' : (fun w : Space k => w + (-t) • e) '' A = A := h (-t)
    have hmem : z ∈ (fun w : Space k => w + (-t) • e) '' A :=
      ⟨z + t • e, hz, by simp [neg_smul]⟩
    rwa [h'] at hmem
  · intro hz
    have h' : (fun w : Space k => w + t • e) '' A = A := h t
    have hmem : z + t • e ∈ (fun w : Space k => w + t • e) '' A := ⟨z, hz, rfl⟩
    rwa [h'] at hmem

/-- `ν^A · e > 0` at every boundary point of `A` where the coordinate `c` is positive
(second alternative of `SignAlternative`). -/
def NormalPos (A : Set (Space k)) (e : Space k) (c : Space k → ℝ) : Prop :=
  ∀ p ∈ frontier A, 0 < c p →
    ∃ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U ∧ IsDefiningFunction A U f ∧ 0 < fderiv ℝ f p e

/-- `ν^A · e < 0` at every boundary point of `A` where the coordinate `c` is positive
(third alternative of `SignAlternative`). -/
def NormalNeg (A : Set (Space k)) (e : Space k) (c : Space k → ℝ) : Prop :=
  ∀ p ∈ frontier A, 0 < c p →
    ∃ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U ∧ IsDefiningFunction A U f ∧ fderiv ℝ f p e < 0

/-- The three alternatives of Lemma 8 for the direction `e` with coordinate `c`. -/
def SignCases (A : Set (Space k)) (e : Space k) (c : Space k → ℝ) : Prop :=
  TransInv A e ∨ NormalPos A e c ∨ NormalNeg A e c

/-- The assumed Lemma 8 for a set satisfying the standing hypotheses. -/
theorem lemma8_cases (h8 : Assumed_Lemma_8) {A : Set (Space k)} (hA : Standing A) :
    SignCases A e₁ (fun z => z.1.re) ∧ SignCases A e₂ (fun z => z.1.im) :=
  h8 k A hA.isMin hA.precise

/-- The almost-everywhere structure of the circular fibres: for almost every `(r, y)`
the fibre is, up to a null set of angles, the double arc of half-width `β(r, y)` centred
on the `x₁`-axis or on the `x₂`-axis. -/
def FibreStructure (A : Set (Space k)) : Prop :=
  ∀ᵐ p : ℝ × (Fin k → ℝ), 0 < p.1 →
    (∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ A ↔ Real.arccos |Real.cos θ| < beta A p.1 p.2)) ∨
    (∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ A ↔ Real.arccos |Real.sin θ| < beta A p.1 p.2))

/-- `u = X · ν^A ≥ 0` on `∂A ∩ (ℝ²₊ × ℝ^{n-2})`, for every defining function. -/
def RotNonneg (A : Set (Space k)) : Prop :=
  ∀ p ∈ frontier A ∩ quadrant k, ∀ (U : Set (Space k)) (f : Space k → ℝ),
    p ∈ U → IsDefiningFunction A U f → 0 ≤ fderiv ℝ f p (rotField p)

/-- `u = X · ν^A = 0` on `∂A ∩ (ℝ²₊ × ℝ^{n-2})`, for every defining function. -/
def RotZero (A : Set (Space k)) : Prop :=
  ∀ p ∈ frontier A ∩ quadrant k, ∀ (U : Set (Space k)) (f : Space k → ℝ),
    p ∈ U → IsDefiningFunction A U f → fderiv ℝ f p (rotField p) = 0

/-- `u = X · ν^A > 0` on `∂A ∩ (ℝ²₊ × ℝ^{n-2})`, for every defining function. -/
def RotPos (A : Set (Space k)) : Prop :=
  ∀ p ∈ frontier A ∩ quadrant k, ∀ (U : Set (Space k)) (f : Space k → ℝ),
    p ∈ U → IsDefiningFunction A U f → 0 < fderiv ℝ f p (rotField p)

/-- The assumed Jacobi dichotomy for a set satisfying the standing hypotheses. -/
theorem jacobi_cases (hJ : Assumed_Jacobi_dichotomy) {A : Set (Space k)} (hA : Standing A)
    (hconn : IsPreconnected (frontier A ∩ quadrant k)) (hnn : RotNonneg A) :
    RotZero A ∨ RotPos A :=
  hJ k A hA.isMin hA.precise hconn hnn

end DoubleArc
