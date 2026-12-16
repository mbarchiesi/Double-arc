# Double-arc rearrangement and the symmetric isoperimetric problem in Gauss space: Lean formalization of Theorem 3

Lean 4 / Mathlib formalization of the proof of Theorem 3 (Rigidity) of the paper

> M. Barchiesi, F. Cagnetti and V. Julin, *Double-arc rearrangement and the
> symmetric isoperimetric problem in Gauss space*, preprint (2026),
> [https://cvgmt.sns.it/paper/7977/](https://cvgmt.sns.it/paper/7977/).

**The formal result is conditional.** Lean proves Theorem 3 from five
hypotheses: Theorem 1, Theorem 2, Lemma 8 and Proposition 6 of the paper, and
the dichotomy for the rotational Jacobi field in Step 2 of the proof of
Theorem 3. None of the five is proved in Lean.

The repository contains a report on what the Lean development verifies, and the
Lean package:

| Report on the formalization | Lean package | Statements to read |
|---|---|---|
| [PDF](Double_arc_formal_verification.pdf), [TeX](Double_arc_formal_verification.tex) | [`lean/`](lean), library `DoubleArcRigidity` | [`Statements.lean`](lean/DoubleArcRigidity/Statements.lean) |

The paper is available on the CVGMT preprint server and is not included here.
Its results, equations and steps are cited with the numbers of the version dated
9 October 2026.

## What is formalized

Let `n ≥ 2` and let `E ⊂ ℝⁿ` be a minimizer of the Gaussian perimeter among the
`n`-symmetric sets with prescribed Gaussian measure, identified with the set
`E^(1)` of its points of density one. Let `F_μ` be the double-arc rearrangement
of `E` and `F = F_μ^(1)`, let `R` be the clockwise rotation by `π/2` in the plane
`(x₁, x₂)`, and let `Ω_μ` be the set of the pairs `(r, y)` with `r > 0` and
`0 < β_μ(r, y) < π/2`, as in (1.6).

[`Statements.lean`](lean/DoubleArcRigidity/Statements.lean) imports only
Mathlib. It defines these objects, states the five hypotheses and the three
assertions of Theorem 3, and combines them in

```lean
def MainGoal : Prop :=
  Assumed_Theorem_1 → Assumed_Theorem_2 → Assumed_Lemma_8 → Assumed_Proposition_6 →
    Assumed_Jacobi_dichotomy →
    Theorem_3_Omega ∧ Theorem_3_equality ∧ Theorem_3_alternatives
```

[`Main.lean`](lean/DoubleArcRigidity/Main.lean) proves
`theorem DoubleArc.main_goal : DoubleArc.MainGoal`.

| Assertion of Theorem 3 | Name in `Statements.lean` |
|---|---|
| `Ω_μ` is open and connected (possibly empty) | `Theorem_3_Omega` |
| `E = F` or `E = R(F)` | `Theorem_3_equality` |
| exactly one of the following holds: (i) `E` is rotationally invariant in the plane `(x₁, x₂)`, and `Ω_μ = ∅`; (ii) `Ω_μ ≠ ∅`, `Π(∂E ∩ (ℝ²₊ × ℝⁿ⁻²)) = Ω_μ`, and `ν^E_{x∥} ≠ 0` at every point of `∂E ∩ (ℝ²₊ × ℝⁿ⁻²)` | `Theorem_3_alternatives` |

### The five hypotheses

| In the paper | Name in `Statements.lean` | What is assumed |
|---|---|---|
| Theorem 1 | `Assumed_Theorem_1` | the rearrangement of an `n`-symmetric set of finite Gaussian perimeter is a Borel set and its perimeter is not larger; if the two perimeters are equal, almost every circular fibre of the set is, up to a null set of angles, a double arc centred on the `x₁`-axis or on the `x₂`-axis |
| Theorem 2 | `Assumed_Theorem_2` | a minimizer is open, and its boundary is a real analytic hypersurface outside the origin |
| Lemma 8 | `Assumed_Lemma_8` | for `i = 1, 2`, a minimizer is a cylinder in the direction `e_i`, or the component `ν_i` of its normal is positive at every boundary point with `x_i > 0`, or it is negative at every such point |
| Proposition 6 | `Assumed_Proposition_6` | the boundary of a minimizer, without the origin, is connected (possibly empty), or the minimizer is a symmetric slab orthogonal to a coordinate axis or the exterior of one |
| Step 2 of the proof of Theorem 3: equation (5.3) and the strong minimum principle | `Assumed_Jacobi_dichotomy` | for a minimizer `A`, if `∂A ∩ (ℝ²₊ × ℝⁿ⁻²)` is connected and `X · ν^A ≥ 0` on it, then `X · ν^A` is zero on all of it or positive on all of it |

The proofs of these results are in the paper and have not been checked in Lean.
The hypotheses are premises of `main_goal`, not axioms, so `#print axioms` does
not show them. The report compares each of them with the paper and lists the
identifications between the paper's objects and the formal ones that Lean does
not check.

The [README of the Lean package](lean/README.md) lists the steps of the proof
with their Lean names and says where the formal proofs differ from the paper.
The report covers the same ground in mathematical language.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), clone this repository and
run

```sh
cd lean
lake exe cache get        # precompiled Mathlib
lake build
lake env lean --stdin <<'LEAN'
import DoubleArcRigidity
#print axioms DoubleArc.main_goal
LEAN
```

The last command should print
`'DoubleArc.main_goal' depends on axioms: [propext, Classical.choice, Quot.sound]`.
Mathlib takes several GB of disk space.

To know what has been proved one needs to read `Statements.lean` and the
statement of `main_goal` in `Main.lean`. The Lean kernel checks the proof. The
section [Build and checks](lean/README.md#build-and-checks) of the package
README lists the further checks. The workflow in `.github/workflows/ci.yml`
scans the sources for `sorry`, axioms and other escape hatches, builds the
package and checks the axioms behind `main_goal`.

## Toolchain

Lean `v4.37.0-rc1` and Mathlib `v4.37.0-rc1` (commit `31ce06e`), pinned in
`lean/lean-toolchain` and `lean/lake-manifest.json`. Mathlib is the only direct
dependency. The package has 18 Lean files and about 6,800 lines.

## Repository layout

```text
Double_arc_formal_verification.pdf   report on the formalization
Double_arc_formal_verification.tex
lean/                                Lake package
├── DoubleArcRigidity.lean           imports the whole library
├── DoubleArcRigidity/
│   ├── Statements.lean              definitions, hypotheses, Theorem 3 (imports Mathlib only)
│   ├── Main.lean                    proof of main_goal
│   └── …                            the steps of the proof
└── README.md                        guide to the statements and proofs
.github/                             continuous integration
```

## Use of AI

The Lean code was written by AI agents.

- Claude Fable 5.2 (Anthropic) formulated the statements, decomposed the proof
  into 139 statements and checked each proved file against its statement. It
  also wrote Sections 3 and 4 of the report from the Lean sources.
- Claude Opus (Anthropic) wrote the Lean proofs. Claude Opus 5.5 revised the
  comments of the Lean files for publication, without changing the code, and wrote
  the README files.
- GPT-6.2 Astra (OpenAI) compared the decomposition with the paper before the
  proofs were written, and afterwards audited the finished development and the
  report against the paper.
- Gemini 4 Neon (Google) translated the statements back into mathematical
  language without access to the paper, and searched for counterexamples to the
  five hypotheses as written in Lean.

Marco Barchiesi approved the choices made in `Statements.lean`, the five
hypotheses among them. That approval concerns what the statements say and not
the truth of the hypotheses. No person has checked the final audit. The
correctness of the deduction is checked by the Lean kernel.

## License and attribution

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE) and
[`NOTICE`](NOTICE).

## Citation

```bibtex
@misc{BarchiesiCagnettiJulin2026DoubleArc,
  author        = {Barchiesi, Marco and Cagnetti, Filippo and Julin, Vesa},
  title         = {Double-arc rearrangement and the symmetric isoperimetric problem in {G}auss space},
  year          = {2026},
  note          = {Preprint},
  url           = {https://cvgmt.sns.it/paper/7977/}
}
```

The same reference is in [`CITATION.cff`](CITATION.cff).
