import Mathlib
import Castelnuovo.GenusBound
import Castelnuovo.Numerics

/-!
# Reduction of the genus theorem to local bounds on the hyperplane section

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Sections 8–9. The genus theorem is
proved by contradiction: assuming no surface of small degree contains the curve, the paper shows
that every defect `N − f_j = d − h_Γ(j)` is at most `w(α, j E − d)`, and then
`p_a ≤ Σ_j w_j = π_α`. This file proves the last implication, combining the Hilbert-function
bound of `GenusBound.lean` with the identity `π_α = Σ_j w_j` of `Numerics.lean`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open MvPolynomial

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]
variable {I : Ideal (MvPolynomial σ K)} {pts : ι → σ → K}

/-- **Local bounds imply `p_a ≤ π_α`.** Let `0 ≤ α < r`, `E = r + α`,
`d − 1 = m E + ε` with `0 ≤ ε < E`. If `h_I(J) = d J + 1 − g` for some `J ≥ m + 1` and every
defect satisfies `d − h_Γ(i) ≤ w(α, i E − d)` for `1 ≤ i ≤ J`, then `g ≤ π_α`. -/
theorem genus_le_pi (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) (hd : 1 ≤ Fintype.card ι)
    {r α ε : ℤ} {m : ℕ} (hα : 0 ≤ α) (hr : α < r) (hε0 : 0 ≤ ε) (hε : ε < r + α)
    (hdec : (Fintype.card ι : ℤ) - 1 = m * (r + α) + ε)
    {J : ℕ} (hJ : m + 1 ≤ J) {g : ℤ}
    (hP : (hilbertFn I J : ℤ) = Fintype.card ι * J + 1 - g)
    (hloc : ∀ i ∈ Finset.Icc 1 J,
      (Fintype.card ι : ℤ) - hilbertPts pts i ≤ wTerm α (i * (r + α) - Fintype.card ι)) :
    g ≤ piFormula r α m ε := by
  have h1 := genus_le_sum_defect hI hℓ1 hℓ0 hnzd hd hP
  have h2 := Finset.sum_le_sum hloc
  rw [piFormula_eq_sum hα hr hε0 hε hdec hJ]
  have hre : ∑ i ∈ Finset.Icc 1 J, wTerm α ((i : ℤ) * (r + α) - Fintype.card ι) =
      ∑ j ∈ Finset.range J, wTerm α (((j : ℤ) + 1) * (r + α) - Fintype.card ι) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring_nf
  linarith

end Castelnuovo
