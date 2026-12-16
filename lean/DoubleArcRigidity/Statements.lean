import Mathlib

/-!
# Rigidity for the double-arc rearrangement: statements

Definitions and statement of Theorem 3 (Rigidity) of M. Barchiesi, F. Cagnetti and
V. Julin, "Double-arc rearrangement and the symmetric isoperimetric problem in Gauss
space", https://cvgmt.sns.it/paper/7977/, together with the five results it is proved
from.

Carrier. `ℝ^n = ℝ² × ℝ^{n-2}` is modelled as `ℂ × (Fin k → ℝ)` with `n = k + 2`.
The plane `ℝ²` is `ℂ`, so `x = r ω_θ` is `r * exp (θ * I)`, `e₁ = 1`, `e₂ = I`, and the
rotation by the angle `t` is multiplication by `exp (t * I)`. For `n = 2` take `k = 0`.
The product type carries the sup norm, which is not the Euclidean norm of `ℝ^n`:
every Euclidean quantity below (inner product, balls) is written out through `dot`.

M. Barchiesi approved these statements on 7 December 2026. The approval concerns what
they say and not the truth of the five assumed results. Since then only this introductory
comment has changed.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

/-! ## The space and the Gaussian measure -/

/-- `ℝ^n = ℝ² × ℝ^{n-2}` with `n = k + 2`; the plane is `ℂ`. -/
abbrev Space (k : ℕ) : Type := ℂ × (Fin k → ℝ)

/-- The standard Gaussian measure `γ₂` on the plane `ℂ ≅ ℝ²`. -/
def gaussianPlane : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm

/-- The standard Gaussian measure `γ` on `ℝ^n`, `n = k + 2`. -/
def stdGauss (k : ℕ) : Measure (Space k) :=
  gaussianPlane.prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)

/-- The Euclidean inner product `v · w` of `ℝ^n`. -/
def dot {k : ℕ} (v w : Space k) : ℝ :=
  v.1.re * w.1.re + v.1.im * w.1.im + ∑ j, v.2 j * w.2 j

/-! ## Gaussian perimeter and the minimum problem -/

/-- `div φ (z)`: the trace of the derivative of `φ` at `z`. -/
def divergence {k : ℕ} (φ : Space k → Space k) (z : Space k) : ℝ :=
  LinearMap.trace ℝ (Space k) (fderiv ℝ φ z : Space k →ₗ[ℝ] Space k)

/-- The Gaussian perimeter
`P_γ(E) = √(2π) sup { ∫_E (div φ − φ·z) dγ : φ ∈ C¹_c(ℝ^n; ℝ^n), |φ| ≤ 1 }`,
with values in `[0, ∞]`. In the code the factor `√(2π)` stands inside the supremum,
which gives the same number; negative values of the integral are replaced by `0`, which
does not change the supremum because `φ = 0` is admissible. -/
def gaussPerimeter {k : ℕ} (E : Set (Space k)) : ℝ≥0∞ :=
  ⨆ (φ : Space k → Space k) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ)
    (_ : ∀ z, dot (φ z) (φ z) ≤ 1),
    ENNReal.ofReal
      (Real.sqrt (2 * π) * ∫ z in E, (divergence φ z - dot (φ z) z) ∂stdGauss k)

/-- The reflection of `y` in the hyperplane `y_j = 0`. -/
def flip {k : ℕ} (j : Fin k) (y : Fin k → ℝ) : Fin k → ℝ :=
  Function.update y j (-(y j))

/-- `E` is `n`-symmetric: invariant under the reflection in each of the `n` coordinate
hyperplanes, `x₁ ↦ -x₁`, `x₂ ↦ -x₂`, and `y_j ↦ -y_j` for every `j`. -/
def IsNSymm {k : ℕ} (E : Set (Space k)) : Prop :=
  (∀ z : Space k, z ∈ E ↔ (-(conj z.1), z.2) ∈ E) ∧
  (∀ z : Space k, z ∈ E ↔ (conj z.1, z.2) ∈ E) ∧
  ∀ (j : Fin k) (z : Space k), z ∈ E ↔ (z.1, flip j z.2) ∈ E

/-- `E` is a minimizer of the Gaussian isoperimetric problem among `n`-symmetric sets
with prescribed Gaussian measure. Sets are Borel. -/
def IsMinimizer {k : ℕ} (E : Set (Space k)) : Prop :=
  MeasurableSet E ∧ IsNSymm E ∧ gaussPerimeter E < ⊤ ∧
  ∀ W : Set (Space k), MeasurableSet W → IsNSymm W → stdGauss k W = stdGauss k E →
    gaussPerimeter E ≤ gaussPerimeter W

/-! ## The precise representative -/

/-- The open Euclidean ball of centre `z` and radius `r`, for `r > 0`. It is used only
for `r > 0`. (For `r < 0` the formula gives the ball of radius `|r|`, not the empty set.) -/
def eball {k : ℕ} (z : Space k) (r : ℝ) : Set (Space k) :=
  {w | dot (w - z) (w - z) < r ^ 2}

/-- `E^(1)`: the points of Lebesgue density one of `E`, with Euclidean balls and the
limit taken as `r → 0⁺`. -/
def density1 {k : ℕ} (E : Set (Space k)) : Set (Space k) :=
  {z | Tendsto (fun r : ℝ => volume (E ∩ eball z r) / volume (eball z r)) (𝓝[>] 0) (𝓝 1)}

/-! ## Circular fibres and the double-arc rearrangement -/

/-- The point `(r ω_θ, y)`. -/
def pt {k : ℕ} (r θ : ℝ) (y : Fin k → ℝ) : Space k :=
  ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), y)

/-- `β_μ(r, y)` in the form (5.1): a quarter of the angular measure of the fibre of `E`. -/
def beta {k : ℕ} (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) : ℝ :=
  (volume {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E}).toReal / 4

/-- The double-arc rearrangement `F_μ` of `E`, (1.3). -/
def Fmu {k : ℕ} (E : Set (Space k)) : Set (Space k) :=
  {z | z.1 ≠ 0 ∧ Real.arccos (|z.1.re| / ‖z.1‖) < beta E ‖z.1‖ z.2}

/-- `Ω_μ`, (1.6), as a subset of `ℝ × ℝ^{n-2}`. -/
def Omega {k : ℕ} (E : Set (Space k)) : Set (ℝ × (Fin k → ℝ)) :=
  {p | 0 < p.1 ∧ 0 < beta E p.1 p.2 ∧ beta E p.1 p.2 < π / 2}

/-- The rotation by the angle `t` in the plane `(x₁, x₂)`. -/
def rot {k : ℕ} (t : ℝ) (z : Space k) : Space k :=
  (Complex.exp ((t : ℂ) * Complex.I) * z.1, z.2)

/-- `R`: the clockwise rotation by `π/2` in the plane `(x₁, x₂)`,
`(x₁, x₂, y) ↦ (x₂, -x₁, y)`. -/
def quarterTurn {k : ℕ} (z : Space k) : Space k :=
  (-Complex.I * z.1, z.2)

/-- `Π(x, y) = (|x|, y)`. -/
def proj {k : ℕ} (z : Space k) : ℝ × (Fin k → ℝ) :=
  (‖z.1‖, z.2)

/-- `ℝ²₊ × ℝ^{n-2}`, with `ℝ²₊ = {x₁ > 0, x₂ > 0}`. -/
def quadrant (k : ℕ) : Set (Space k) :=
  {z | 0 < z.1.re ∧ 0 < z.1.im}

/-- The rotation field `X(x, y) = (-x₂, x₁, 0)`. -/
def rotField {k : ℕ} (z : Space k) : Space k :=
  (Complex.I * z.1, 0)

/-! ## Regular boundary points -/

/-- `f` is a one-sided `C¹` defining function of `E` on the open set `U`:
`∇f ≠ 0` on `U`, `E ∩ U = {f < 0}` and `∂E ∩ U = {f = 0}`. The exterior normal of `E`
at `p ∈ ∂E ∩ U` is then `∇f(p) / |∇f(p)|`, and for a vector `v` the sign of
`ν^E(p) · v` is the sign of `fderiv ℝ f p v`. -/
def IsDefiningFunction {k : ℕ} (E U : Set (Space k)) (f : Space k → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧
  E ∩ U = {q | q ∈ U ∧ f q < 0} ∧ frontier E ∩ U = {q | q ∈ U ∧ f q = 0}

/-! ## Theorem 3 -/

/-- Theorem 3, first assertion: `Ω_μ` is open and connected (possibly empty). -/
def Theorem_3_Omega : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), IsMinimizer E → E = density1 E →
    IsOpen (Omega E) ∧ IsPreconnected (Omega E)

/-- Theorem 3, second assertion: `E = F` or `E = R(F)`, where `F = F_μ^(1)`. -/
def Theorem_3_equality : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), IsMinimizer E → E = density1 E →
    E = density1 (Fmu E) ∨ E = quarterTurn '' density1 (Fmu E)

/-- Alternative (i): `E` is rotationally invariant in the plane `(x₁, x₂)`, and `Ω_μ = ∅`. -/
def AlternativeI {k : ℕ} (E : Set (Space k)) : Prop :=
  (∀ t : ℝ, rot t '' E = E) ∧ Omega E = ∅

/-- Alternative (ii): `Ω_μ ≠ ∅`, `Π(∂E ∩ (ℝ²₊ × ℝ^{n-2})) = Ω_μ`, and `ν^E_{x∥} ≠ 0` at
every point of `∂E ∩ (ℝ²₊ × ℝ^{n-2})`. The last condition says that `p` is a regular
boundary point and that the derivative of a defining function along `X(p)` is not
zero; since `X(p) = |x| x_∥`, this is `ν^E(p) · x_∥ ≠ 0`. -/
def AlternativeII {k : ℕ} (E : Set (Space k)) : Prop :=
  (Omega E).Nonempty ∧ proj '' (frontier E ∩ quadrant k) = Omega E ∧
  ∀ p ∈ frontier E ∩ quadrant k,
    ∃ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U ∧ IsDefiningFunction E U f ∧ fderiv ℝ f p (rotField p) ≠ 0

/-- Theorem 3, third assertion: exactly one of the alternatives (i), (ii) holds. -/
def Theorem_3_alternatives : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), IsMinimizer E → E = density1 E →
    (AlternativeI E ∧ ¬AlternativeII E) ∨ (AlternativeII E ∧ ¬AlternativeI E)

/-! ## Assumed results -/

/-- Theorem 1 of the paper, in the form used: for the whole base `(0,∞) × ℝ^{n-2}`.
If `E` is `n`-symmetric with finite Gaussian perimeter, then `F_μ` is Borel, its
perimeter is not larger, and in case of equality almost every circular fibre of `E`
is, up to a null set of angles, the union of two opposite arcs of half-width `β`
centred on the `x₁`-axis or on the `x₂`-axis. "Almost every" is with respect to
Lebesgue measure, on `ℝ × ℝ^{n-2}` for the fibres and on `ℝ` for the angle. -/
def Assumed_Theorem_1 : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), MeasurableSet E → IsNSymm E → gaussPerimeter E < ⊤ →
    MeasurableSet (Fmu E) ∧ gaussPerimeter (Fmu E) ≤ gaussPerimeter E ∧
    (gaussPerimeter (Fmu E) = gaussPerimeter E →
      ∀ᵐ p : ℝ × (Fin k → ℝ), 0 < p.1 →
        (∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ E ↔ Real.arccos |Real.cos θ| < beta E p.1 p.2)) ∨
        (∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ E ↔ Real.arccos |Real.sin θ| < beta E p.1 p.2)))

/-- Theorem 2 of the paper: a minimizer (precise representative) is open, and its
boundary is a real analytic hypersurface outside the origin. The statement does not say
on which side of the hypersurface `E` lies. -/
def Assumed_Theorem_2 : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), IsMinimizer E → E = density1 E →
    IsOpen E ∧
    ∀ p ∈ frontier E, p ≠ 0 →
      ∃ (U : Set (Space k)) (f : Space k → ℝ),
        IsOpen U ∧ p ∈ U ∧ AnalyticOnNhd ℝ f U ∧ (∀ q ∈ U, fderiv ℝ f q ≠ 0) ∧
        frontier E ∩ U = {q | q ∈ U ∧ f q = 0}

/-- The alternatives of Lemma 8 for the direction `e`, where `c` is the coordinate
along `e`: `E` is a cylinder in the direction `e`; or `ν^E · e > 0` at every boundary
point with `c > 0`; or `ν^E · e < 0` at every such point. -/
def SignAlternative {k : ℕ} (E : Set (Space k)) (e : Space k) (c : Space k → ℝ) : Prop :=
  (∀ t : ℝ, (fun z : Space k => z + t • e) '' E = E) ∨
  (∀ p ∈ frontier E, 0 < c p →
    ∃ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U ∧ IsDefiningFunction E U f ∧ 0 < fderiv ℝ f p e) ∨
  (∀ p ∈ frontier E, 0 < c p →
    ∃ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U ∧ IsDefiningFunction E U f ∧ fderiv ℝ f p e < 0)

/-- Lemma 8 of the paper, for the directions `e₁` and `e₂`. In the second and third
alternatives the statement includes that every boundary point with positive coordinate
is a regular point with `E` on one side, which in the paper is Theorem 2. -/
def Assumed_Lemma_8 : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), IsMinimizer E → E = density1 E →
    SignAlternative E ((1 : ℂ), 0) (fun z => z.1.re) ∧
    SignAlternative E (Complex.I, 0) (fun z => z.1.im)

/-- Proposition 6 of the paper: the regular part `∂E ∖ {0}` of the boundary of a
minimizer is connected (possibly empty), or `E` is an open symmetric slab `{|z_j| < a}`
or the open exterior `{|z_j| > a}` of one (the precise representative of its
complement). -/
def Assumed_Proposition_6 : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)), IsMinimizer E → E = density1 E →
    IsPreconnected (frontier E \ {0}) ∨
    ∃ a : ℝ, 0 < a ∧
      (E = {z | |z.1.re| < a} ∨ E = {z | a < |z.1.re|} ∨
       E = {z | |z.1.im| < a} ∨ E = {z | a < |z.1.im|} ∨
       ∃ j : Fin k, E = {z | |z.2 j| < a} ∨ E = {z | a < |z.2 j|})

/-- The Jacobi-field dichotomy of Step 2 of the proof of Theorem 3 (equation (5.3) and
the strong minimum principle): for a minimizer `A`, if `∂A ∩ (ℝ²₊ × ℝ^{n-2})` is
connected and `X · ν^A ≥ 0` on it, then `X · ν^A` vanishes at every point of it or is
positive at every point of it. -/
def Assumed_Jacobi_dichotomy : Prop :=
  ∀ (k : ℕ) (A : Set (Space k)), IsMinimizer A → A = density1 A →
    IsPreconnected (frontier A ∩ quadrant k) →
    (∀ p ∈ frontier A ∩ quadrant k, ∀ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U → IsDefiningFunction A U f → 0 ≤ fderiv ℝ f p (rotField p)) →
    (∀ p ∈ frontier A ∩ quadrant k, ∀ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U → IsDefiningFunction A U f → fderiv ℝ f p (rotField p) = 0) ∨
    (∀ p ∈ frontier A ∩ quadrant k, ∀ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U → IsDefiningFunction A U f → 0 < fderiv ℝ f p (rotField p))

/-! ## The goal -/

/-- Theorem 3 of the paper, from Theorems 1 and 2, Lemma 8, Proposition 6 and the
Jacobi-field dichotomy. -/
def MainGoal : Prop :=
  Assumed_Theorem_1 → Assumed_Theorem_2 → Assumed_Lemma_8 → Assumed_Proposition_6 →
    Assumed_Jacobi_dichotomy →
    Theorem_3_Omega ∧ Theorem_3_equality ∧ Theorem_3_alternatives

end DoubleArc
