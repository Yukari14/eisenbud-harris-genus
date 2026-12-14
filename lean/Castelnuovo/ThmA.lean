import Castelnuovo.ThmAPoints
import Castelnuovo.InvResidue

/-!
# Theorem A for a symmetric point

`eh_large_ranges.tex`, Theorem A in point form, with the residue criterion discharged. The two
classical inputs are the uniform position theorem and its second-series form.
-/

namespace Castelnuovo.ThmA

open Module TauCeti Castelnuovo.PtsA Castelnuovo.Sym

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **Theorem A, point form.** A symmetric point of degree `d ≥ 36r + 2` (`r ≥ 4`) whose defects
add up to more than `Π_α(d, r)` lies on a curve of degree at most `r + α − 1`. -/
theorem thmA [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (hsec : Inverse.SecondSeriesGeneral)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r α : ℕ} (hr : 4 ≤ r) (hα : 1 ≤ α) (hαr : α ≤ r)
    (hW : finrank k W = r + 1) (hd : 36 * r + 2 ≤ finrank k F)
    (hpi : ∀ β : ℕ, α ≤ β → β ≤ r → piAt r β (finrank k F) <
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))) :
    CurveThrough W h1 (r + α - 1) :=
  ThmAPoints.thmA_points hsym hupt (Inverse.residueCriterion hupt hsec) W h1 hr hα hαr hW hd hpi

end Castelnuovo.ThmA
