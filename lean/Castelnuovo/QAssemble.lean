import Castelnuovo.QEndMain
import Castelnuovo.QTanMain

/-!
# Theorem Q, assembled core

`tangentMain` (§§2–4) gives at each `p` a tangent direction `ξ_p` outside `L · ev_p`;
`sixBound` (§6) gives `2h ≤ 3 m₃ + d`; `SecondOrder` (§§7–8, a hypothesis here until
`Setting.secondOrder` is proved) gives `value2 ξ_p = 0` on `I₂ ∩ singAt p`; `false_of_all` closes.
-/

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Setting

variable (S : Setting L Γ)

/-- A 2-dimensional space of functionals is not contained in a line. -/
theorem exists_xi (hT : S.TangentMain) (p : Γ) :
    ∃ ξ : Module.Dual L S.W, ξ ∈ tangent S.W p ∧ ξ ∉ L ∙ ev S.W p := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hle : tangent S.W p ≤ L ∙ ev S.W p := fun ξ hξ => hcon ξ hξ
  have h1 := Submodule.finrank_mono hle
  have h2 : finrank L ↥(L ∙ ev S.W p) ≤ 1 := by
    have := finrank_span_le_card (R := L) ({ev S.W p} : Set (Module.Dual L S.W))
    simpa using this
  rw [(hT p).1] at h1
  omega

/-- **Theorem Q, core**: under `Standing`, cubic generation, isolation and `SecondOrder`,
the configuration cannot exist. -/
theorem theoremQ_core [IsAlgClosed L] [CharZero L] (h : S.Standing) (hC : S.CubicGen)
    (hI : S.Isolated) (hSO : S.SecondOrder) : False := by
  have hT := S.tangentMain h
  choose ξ hξ using fun p => S.exists_xi hT p
  have hξ' : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p := hξ
  exact S.false_of_all h hC hI ξ hξ' (hSO hT ξ hξ' (S.sixBound h hC hI ξ hξ'))

end Setting

end Castelnuovo.Q
