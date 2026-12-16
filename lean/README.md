# Theorem 3 of the double-arc paper in Lean 4

A Lean 4 formalization of the proof of Theorem 3 (Rigidity) of M. Barchiesi,
F. Cagnetti and V. Julin, *Double-arc rearrangement and the symmetric
isoperimetric problem in Gauss space*,
preprint (2026), [https://cvgmt.sns.it/paper/7977/](https://cvgmt.sns.it/paper/7977/).
Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.

**Theorem 3 is proved from five hypotheses that are not proved in Lean.** The
[README of the repository](../README.md#the-five-hypotheses) lists them, and
Section 2 of the [report](../Double_arc_formal_verification.pdf) compares each
of them with the paper.

## Files

The modules are in [`DoubleArcRigidity/`](DoubleArcRigidity), and all the names
are in the namespace `DoubleArc`. The labels in the last column are explained
[below](#the-steps-of-the-proof).

| File | Content | Steps |
|---|---|---|
| [`Statements.lean`](DoubleArcRigidity/Statements.lean) | definitions, the five hypotheses, the three assertions of Theorem 3, `MainGoal`; imports only Mathlib | |
| [`Defs.lean`](DoubleArcRigidity/Defs.lean), [`Defs2.lean`](DoubleArcRigidity/Defs2.lean) | notation used in the proof | T6 |
| [`Density.lean`](DoubleArcRigidity/Density.lean) | Euclidean balls, points of density one, Lebesgue density theorem | |
| [`Isometries.lean`](DoubleArcRigidity/Isometries.lean) | reflections, rotations, exchange of the first two coordinates | |
| [`Fibres.lean`](DoubleArcRigidity/Fibres.lean) | circular fibres, polar coordinates, the rearranged set | R0 |
| [`Local.lean`](DoubleArcRigidity/Local.lean) | local structure of the boundary | R1–R5 |
| [`Lemma9.lean`](DoubleArcRigidity/Lemma9.lean) | Lemma 9 of the paper | L1–L7 |
| [`Distribution.lean`](DoubleArcRigidity/Distribution.lean) | Step 1 of the proof of Theorem 3 | T0, T1 |
| [`Slabs.lean`](DoubleArcRigidity/Slabs.lean) | Step 2, the slab cases | T2 |
| [`Corners.lean`](DoubleArcRigidity/Corners.lean) | Step 2, connectedness of the boundary in the open quadrant | T3 |
| [`Rotation.lean`](DoubleArcRigidity/Rotation.lean) | Step 2, the sign of `u`; Step 3, the case `u = 0` | T4, T7 |
| [`Projection.lean`](DoubleArcRigidity/Projection.lean) | Step 3, the case `u > 0` | T8 |
| [`Alternatives.lean`](DoubleArcRigidity/Alternatives.lean) | the conclusions of Steps 2 and 3 for `F` | TF |
| [`Equality.lean`](DoubleArcRigidity/Equality.lean) | Step 4, and the alternatives for `R(F)` | T9–T11 |
| [`Main.lean`](DoubleArcRigidity/Main.lean) | `rigidity` (Theorem 3 for one minimizer) and `main_goal` | |

`Basic.lean` only imports Mathlib, and `DoubleArcRigidity.lean` imports all the
modules.

## Conventions

- `ℝⁿ = ℝ² × ℝⁿ⁻²` is `Space k = ℂ × (Fin k → ℝ)` with `n = k + 2`, so `n = 2` is
  included. A point is `z = (x, y)` with `x = x₁ + i x₂`. The norm of this type
  is not the Euclidean norm when `k ≥ 1`; the Euclidean inner product is `dot`,
  and Euclidean balls are written through it.
- `gaussPerimeter` is the Gaussian perimeter in distributional form, a supremum
  over the `C¹` vector fields with compact support and length at most 1. Its values
  are in `[0, ∞]`.
- `IsMinimizer E` says that `E` is Borel and `n`-symmetric, has finite Gaussian
  perimeter, and that no Borel `n`-symmetric set with the same Gaussian measure
  has smaller perimeter.
- `density1 E` is the set `E^(1)` of the points of density one. "Identified with
  its precise representative" is the hypothesis `E = density1 E`.
- `beta E` is `β_μ` in the form (5.1), `Fmu E` is `F_μ` as in (1.3), and
  `Omega E` is `Ω_μ` as in (1.6). So `F` is `density1 (Fmu E)`.
- `IsDefiningFunction E U f` describes the regular boundary points: on the open
  set `U` the function `f` is `C¹` with `∇f ≠ 0`, `E` is `{f < 0}` and `∂E` is
  `{f = 0}`. The sign of `ν^E(p) · v` is then the sign of `fderiv ℝ f p v`.
- "Connected (possibly empty)" is `IsPreconnected`.

## The steps of the proof

The comments in the Lean files use the labels of these tables. `A` is a
minimizer with `A = A^(1)`, and the steps are applied to `A = E` and to `A = F`.
The *exterior* of `A` is the complement of its closure. The *quadrant section* of
`A` at `(r, y)` is the set of the angles `θ ∈ [0, π/2]` with `(r e^{iθ}, y) ∈ A`.
`M⁺` is the part of `∂A` in the open quadrant `x₁ > 0`, `x₂ > 0`, the field
`X(x, y) = (i x, 0)` generates the rotations, and `u = X · ν^A`.

### Preliminaries

| Step | Statement | In the paper | Lean |
|---|---|---|---|
| | Lebesgue density theorem for Euclidean balls: `A^(1)` and `A` differ by a null set | used throughout | `density1_ae_eq` |
| | polar coordinates and Tonelli's theorem: two Borel sets agree up to a null set if and only if almost all their circular fibres do; two Borel sets with the same `β` have the same Gaussian measure | used throughout | `ae_eq_of_fibres`, `fibres_ae_eq`, `stdGauss_eq_of_beta_eq` |
| R0 | `F` is a minimizer with `F = F^(1)`, it differs from `F_μ` by a null set, and `F_μ` has the perimeter of `E` | beginning of the proof of Theorem 3 | `standing_Fset` |

### Local structure of the boundary

| Step | Statement | In the paper | Lean |
|---|---|---|---|
| R1 | every point of `∂A` except the origin has an analytic defining function, so `A` lies on one side of its boundary there; two defining functions have gradients that differ by a positive factor; `∂A` is a null set | implicit | `exists_definingFunction`, `IsDefiningFunction.fderiv_eq_smul`, `volume_frontier` |
| R2 | a curve that crosses `∂A` transversally outwards is in `A` just before and in the exterior just after, uniformly for nearby boundary points along a flow | "by transversality" in Lemma 9; Step 1 | `IsDefiningFunction.eventually_of_deriv_pos`, `IsDefiningFunction.uniform_transversal` |
| R3 | linear changes of variable carry defining functions to defining functions; at a boundary point of an `n`-symmetric set on a coordinate hyperplane, the normal is tangent to that hyperplane | Step 2, "Connectedness of `M⁺`" | `IsDefiningFunction.comp_equiv`, `fderiv_comp_equiv`, `fderiv_e₁_eq_zero`, `fderiv_e₂_eq_zero`, `fderiv_eY_eq_zero` |
| R4 | the origin is not a regular boundary point of an `n`-symmetric set | not stated; not used by `main_goal` | `zero_notMem_frontier` |
| R5 | if `∂A` has no point outside the origin, `A` is empty or the whole space | not stated | `eq_empty_or_univ` |

### Lemma 9

| Step | Statement | In the paper | Lean |
|---|---|---|---|
| L1 | every boundary point is a limit of points of the exterior | first paragraph of the proof | `frontier_subset_closure_ext` |
| L2 | almost every circular fibre is, up to a null set of angles, a double arc centred on one of the two axes | "Almost-everywhere structure of the fibers" | `fibreStructure`, `fibreStructure_Fset` |
| L3 | no fibre has three angles in `[0, π/2]` that are, in increasing order, in `A`, in the exterior, in `A`, or in the exterior, in `A`, in the exterior | the same paragraph | `not_mem_ext_mem`, `not_ext_mem_ext` |
| L4 | every quadrant section is an interval | "Connectedness" | `quadSection_ordConnected` |
| L5 | membership in `A` is preserved when the modulus of `x_i` decreases, or when it increases, according to the sign of `ν_i` | "The endpoint assertion"; another route | `mem_of_abs_re_le`, `mem_of_abs_re_ge`, `mem_of_abs_im_le`, `mem_of_abs_im_ge` |
| L6 | if a point with `x_i > 0` is not in `A`, the points next to it in the direction given by that sign are in the exterior | "The endpoint assertion" | `eventually_ext_of_notMem_pos`, `eventually_ext_of_notMem_neg` |
| L7 | a nonempty quadrant section contains `0` or `π/2` | "The endpoint assertion" | `quadSection_endpoint` |

### Proof of Theorem 3

| Step | Statement | In the paper | Lean |
|---|---|---|---|
| T0 | if `E` is a cylinder in both directions `e₁` and `e₂`, then `F = E` and `E` is rotationally invariant; for a rotationally invariant set `Ω` is empty | before Step 1 | `Fset_eq_of_transInv`, `rot_image_of_transInv`, `Omega_eq_empty_of_rot` |
| T1a | a circle `∂B(r) × {y}` meets `∂E` in finitely many points or is contained in it | Step 1 | `circle_frontier_finite_or_subset` |
| T1b | in the first case `β_μ` is continuous at `(r, y)`, and the quadrant section of `F` is `[0, β_μ)` up to finitely many angles | Step 1, Case 1 | `continuousAt_beta_of_finite`, `pt_mem_Fset_iff_of_continuousAt`, `beta_Fset_of_continuousAt` |
| T1c | in the second case, if `E` is not a cylinder in both directions, the fibre at `(r, y)` has measure zero both for `E` and for `F` | Step 1, Case 2 | `fderiv_eq_zero_of_transInv`, `radial_fderiv_sign`, `circles_near`, `beta_eq_zero_of_circle_subset` |
| T1 | `F` has the circular distribution of `E` at every `(r, y)`, so `Ω_μ` is the same for `E` and for `F` | (5.2) | `beta_Fset`, `Omega_Fset` |
| T2 | the conclusions hold for the slabs and their exteriors | Step 2, "Slab cases" | `slab_conclusion` |
| T3 | if `∂A` without the origin is connected and nonempty, so is `M⁺` | Step 2, "Connectedness of `M⁺`" | `quadrant_frontier_nonempty`, `quadrant_frontier_preconnected` |
| T4a | membership in `F` is preserved when the angle decreases inside `(0, π/2)` | stated for `F_μ` in Step 2, "Sign of `u`" | `pt_mem_Fset_of_lt` |
| T4 | `u ≥ 0` on `M⁺`, for `A = F` | Step 2, "Sign of `u`"; another route | `rotNonneg_Fset` |
| T5 | the Jacobi equation for `u` | (5.3) | not formalized: it is behind the fifth hypothesis |
| T6 | `u` is zero on all of `M⁺` or positive on all of `M⁺` | Step 2, "Minimum principle" | the fifth hypothesis, used through `jacobi_cases` |
| T7 | if `u = 0` on `M⁺`, then `A` is rotationally invariant | Step 3, first case; another route | `rotField_fderiv_eq_zero`, `exists_bound_of_vanishing`, `rot_image_eq_of_rotZero` |
| T8 | if `u > 0` on `M⁺`, then `Π(M⁺) = Ω`, this set is open and connected, and alternative (ii) holds | Step 3, second case, (5.4) | `proj_mem_Omega_of_rotPos`, `exists_frontier_of_mem_Omega`, `isOpen_proj_image_of_rotPos`, `alternativeII_of_rotPos` |
| TF | `Ω_μ` is open and connected, and alternative (i) or (ii) holds for `F` | end of Step 3 | `conclusion_of_standing`, `conclusion_Fset` |
| T9 | for all `(r, y) ∈ Ω_μ` the same one of the two axis points is in `E` | Step 4 | `axis_alternative` |
| T10 | in the two cases `E = F` and `E = R(F)` | last sentence of Step 4 | `eq_Fset_of_axis_re`, `eq_quarterTurn_Fset_of_axis_im` |
| T11 | the alternatives pass from `F` to `R(F)`, and they exclude each other | not stated | `alternativeI_quarterTurn`, `alternativeII_quarterTurn`, `alternatives_exclusive` |

## Where the proofs differ from the paper

Three steps follow another route. There the paper uses De Giorgi's structure
theorem (2.7) or the slicing of `BV` functions. Lean argues along lines or
circles, and uses the regularity of the boundary outside the origin given by
Theorem 2.

- **L5, Lemma 9.** Take a line in the direction `e_i`. In the second alternative
  of Lemma 8 every boundary point with `x_i > 0` is a transversal exit from `A`,
  so on the half-line `x_i > 0` a point outside `A` cannot be followed by a point
  of `A`. The third alternative is the same with the opposite orientation.
- **T4, the sign of `u`.** If the angle decreases inside `(0, π/2)`, a point of
  `F` stays in `F` (T4a): a rotation carries the part of `F_μ` near the first
  point into `F_μ` near the second, so density one passes from one to the other.
  Where `u < 0`, the circle would enter `F` for increasing angle, against T4a.
- **T7, the case `u = 0`.** For `q ∈ F` the set of the times `t` at which the
  rotated point `R_t q` is in `F` is open and closed. At a limit time `b` outside
  this set, an analytic defining function `f` satisfies `|∇f · X| ≤ C |f|` near
  `R_b q`, and Grönwall's inequality gives `f(R_t q) = 0` for `t` near `b`, while
  `f < 0` in `F`.

There are smaller differences. In T1c only the circles outside the closure of
`E` are used. In T3 a statement about small neighbourhoods of the boundary
points replaces the manifold with corners. In T8 the openness of `Ω_μ` does not
use a local diffeomorphism.

At three places Lean supplies an argument where the paper gives none: R5, T10
and T11. Sections 3 and 4 of the report describe all these points in detail.

## Build and checks

From this folder:

```sh
lake exe cache get        # precompiled Mathlib
lake build
lake env lean --stdin <<'LEAN'
import DoubleArcRigidity
open DoubleArc
#print MainGoal
#print Theorem_3_Omega
#print Theorem_3_equality
#print Theorem_3_alternatives
#print AlternativeI
#print AlternativeII
#print Assumed_Theorem_1
#print Assumed_Theorem_2
#print Assumed_Lemma_8
#print Assumed_Proposition_6
#print Assumed_Jacobi_dichotomy
#print axioms main_goal
LEAN
```

The build prints some linter warnings about style. The last line should report
`propext`, `Classical.choice` and `Quot.sound` only. The five hypotheses do not
appear in that report, because they are premises of the theorem and not axioms.

The package has 139 public theorems and 230 private lemmas. The proof of
`main_goal` uses 128 of the public theorems. This scan of the sources should
find nothing:

```sh
grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|opaque)\b|^\s*axiom\b|@\[extern|set_option' \
  DoubleArcRigidity.lean DoubleArcRigidity
```

The following loop replays the modules in the Lean kernel one at a time, outside
the elaborator. It prints nothing when every module passes. The root module is
left out, because it contains only imports.

```sh
for f in DoubleArcRigidity/*.lean; do
  lake env leanchecker "DoubleArcRigidity.$(basename "$f" .lean)" || echo "failed: $f"
done
```

`lake env leanchecker DoubleArcRigidity` checks all the modules together, but it
loads Mathlib once for each of them, which takes tens of GB of memory.

## About this version

The code is that of the development completed and audited on 7 December 2026.
For publication only the comments were revised, and the setting
`allowNonModules`, which silences a repeated warning of Lake, was added to
`lakefile.toml`. The working documents of the project (the plan of the proof,
the list of the choices approved by the author, the audit reports) are not part
of this repository.
