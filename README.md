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

## License

- Paper and LaTeX source: CC BY 4.0.
- Lean code in `lean/Castelnuovo`: Apache 2.0.
- `lean/TauCeti`: Apache 2.0 under its own license file.

See [LICENSE](LICENSE).
