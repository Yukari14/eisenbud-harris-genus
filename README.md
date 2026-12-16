# The Eisenbud–Harris genus conjecture in large degree and large dimension

This repository contains a paper and a partial Lean 4 formalization of it.

Eisenbud and Harris (1982) conjectured the following. Suppose a nondegenerate integral curve C ⊂ ℙⁿ has degree d ≥ 2n + 2α − 1, and its genus exceeds the numbers π_β(d, n) for every α ≤ β ≤ n − 1. Then C lies on a surface of degree at most n + α − 2.

The paper proves the conjecture in characteristic zero in two regimes:
- for every α, once d ≥ 36n − 34 and n ≥ 5;
- in every degree, once n is a large multiple of α.

It also shows that a later single-index form of the conjecture fails for α = n − 2.

- Paper: [paper/eh_large_ranges.pdf](paper/eh_large_ranges.pdf) (LaTeX source: [paper/eh_large_ranges.tex](paper/eh_large_ranges.tex))
- Archived version: [doi:10.5281/zenodo.25231212](https://doi.org/10.5281/zenodo.25231212) (Zenodo).
- Use of AI: see the declaration at the end of the paper.

## Lean formalization

The directory [`lean/`](lean) is a Lake package for Lean v4.36.0 and Mathlib. It checks the point-set part of the paper; Section "Formal verification" of the paper describes the exact scope. The main results are:

| Lean name | Paper |
|---|---|
| `Castelnuovo.Inverse.quadratic_inverse` | quadratic inverse theorem |
| `Castelnuovo.PtsA.pts_A`, `Castelnuovo.PtsC.pts_C` | point theorem for small excess, parts (A) and (C) |
| `Castelnuovo.Inverse.residueCriterion` | residue criterion |
| `Castelnuovo.ThmA.thmA` | point-set form of Theorem A |
| `Castelnuovo.ThmBFull.thmB_points` | point-set form of Theorem B |

Two classical theorems enter as explicit hypotheses rather than axioms:
- `Castelnuovo.UPT.UniformPositionThm`: the uniform position theorem.
- `Castelnuovo.Inverse.SecondSeriesGeneral`: general position of points of a general hyperplane section with respect to a second linear series. This is a consequence of full monodromy, and only Theorem A uses it.

Not formalized:
- the passage from the curve to its hyperplane section;
- the lifting theorem;
- the residual-series arguments;
- the examples.

Build (needs `elan`):

```
cd lean
lake exe cache get
lake build Castelnuovo.All
```

The first command downloads the Mathlib build cache; the second compiles only this formalization. On a four-core machine the second step takes about an hour and uses up to 12 GB of memory. If a single file fails with a file-read error, run `lake build Castelnuovo.All` again; it resumes where it stopped.

`Castelnuovo/All.lean` prints the axioms of each main result. All of them use only `propext`, `Classical.choice` and `Quot.sound`.

The directory `lean/TauCeti` is an unmodified subset of [TauCeti](https://github.com/TauCetiProject/TauCeti) (commit `d91980bd`, Apache 2.0). It contains the import closure of the modules used here.

## Lean formalization: Theorem Q and the genus conjecture

The same package also checks the linear-algebra part of two further manuscripts, which are not yet in this repository: *Quadrics through symmetric point sets and curves of small degree* and *Curves of almost maximal genus: the conjecture of Eisenbud and Harris*.

Symmetric position is modelled without Galois theory. A `Castelnuovo.Q.Setting` (`lean/Castelnuovo/QSetup.lean`) is a space `W ⊆ L^Γ` of functions on a finite set Γ, playing the role of the linear forms restricted to the points: `1 ∈ W`, `dim W = r + 1`, `dim W² = 2r + 1 + γ`, `γ ≤ r − 2`. It also requires that every even permutation π of Γ is induced by a semilinear symmetry. Such a symmetry is a pair (σ, π) with σ a field automorphism of L; it acts by `(g f)(π p) = σ(f p)` and maps W onto W. So the symmetries preserving W induce at least the alternating group, as in the manuscripts' definition of symmetric position.

What is checked:
- **Theorem Q** of the quadratic manuscript, except three inputs about curves, which enter as hypotheses:
  - the reduction to a minimal counterexample (§1, `Setting.Standing`);
  - cubic generation (§5, `Setting.CubicGen`);
  - isolation of the points (`Setting.Isolated`), which the manuscript derives from the absence of curves through two of the points.

  The result is `Castelnuovo.Q.Setting.theoremQ_core'`: over an algebraically closed field of characteristic zero these three hypotheses are contradictory. Its steps are `Setting.tangentMain` (§§2–4), `Setting.sixBound` (§6), `Setting.secondOrder` (§§7–8) and `Setting.false_of_all`.
- **The genus manuscript:**
  - all numerical lemmas (`GNum*.lean`);
  - the generic case of §4 (`Castelnuovo.GThree.enlarge`, `GThree.product_bound`). `GThree.enlarge_Q` shows that the enlarged space is again a `Setting`, with `γ ≤ R − 3` and `d ≥ 2(R + γ) + 4`;
  - the Veronese step of §3 outside the exceptional family (`Castelnuovo.GHigh.high_ordinary_Q`, `GHigh.high_last_Q`). Its output is turned into a `Setting` by `GHigh.QInput.toSetting`.

  The genus inequality and the rational normal curve lemma (in numerical form) are hypotheses.

Status of each step (✓ = checked in Lean; *input* = a hypothesis of the Lean statement; *paper* = proved in the manuscript only):

| Manuscript | Step | Status | Lean |
|---|---|---|---|
| Quadrics | §1, reduction to a minimal counterexample (Prop. `s1-minimal`) | input | `Setting.Standing` |
| Quadrics | §§2–4, the tangent direction | ✓ | `Setting.tangentMain` |
| Quadrics | §5, cubic generation (Prop. `s5-cubic`) | input | `Setting.CubicGen` |
| Quadrics | §6, isolation of the points (Lemma `s6-isolated`, from Prop. `s1-curve`) | input | `Setting.Isolated` |
| Quadrics | §6, the length bound | ✓ | `Setting.sixBound` |
| Quadrics | §§7–8, the second-order arc | ✓ | `Setting.secondOrder` |
| Quadrics | end of §8, the contradiction | ✓ | `Setting.false_of_all`, `theoremQ_core'` |
| Genus | numerical lemmas of §§1, 3, 5, 8, 11 | ✓ | `GNum*.lean` |
| Genus | §3, Veronese step, ordinary and last index | ✓ | `GHigh.high_ordinary_Q`, `GHigh.high_last_Q` |
| Genus | §3, rational normal curve lemma (`high-rnc`) | input | numerical form, in `high_last_Q` |
| Genus | §3, the exceptional family (from "The rank of all inner projections together") | paper | |
| Genus | §4, generic case | ✓ | `GThree.enlarge`, `GThree.enlarge_Q` |
| Genus | §4, equality case | paper | |
| Genus | §§6–10, curves and surfaces: residual series, transfer of surfaces, the two models, exclusion | paper | |

The steps marked *paper* in §§6–10 use classical results on curves and surfaces (Riemann–Roch and Clifford's theorem on curves, adjunction and resolution of singularities on surfaces, Bézout). Parts of this are formalized in other Lean libraries, but not the curve-level results together with the passage from a curve to its hyperplane section as a point set, which the steps above would need.

Build:

```
cd lean
lake exe cache get
lake build Castelnuovo.QuadAll
```

`Castelnuovo/QuadAll.lean` prints the axioms of each main result. All of them use only `propext`, `Classical.choice` and `Quot.sound`. Doc comments cite the LaTeX section files of the manuscripts (`sec4.tex`, `secD_high.tex`, …), which are not in this repository.

## License

- Paper and LaTeX source: CC BY 4.0.
- Lean code in `lean/Castelnuovo`: Apache 2.0.
- `lean/TauCeti`: Apache 2.0 under its own license file.

See [LICENSE](LICENSE).
