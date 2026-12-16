import Castelnuovo.QSecS
import Castelnuovo.QSecCost

/-!
# Theorem Q, §§7–8: Proposition `s8-second-order`

Source: `sec8.tex`, proof of Proposition `s8-second-order`: combine Proposition `s8-direct`
(`Sec8Input.direct`, with the inputs of §7 built in `QSecS.lean` and `QSecCost.lean`) with
Lemma `s8-reduction` (`reduction`, `QSecRed.lean`).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Setting

open Module Castelnuovo.Q.Sec

/-- **Proposition `s8-second-order`** (eq. (32)). -/
theorem secondOrder {L Γ : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Fintype Γ] [DecidableEq Γ] (S : Setting L Γ) (h : S.Standing) : S.SecondOrder := by
  intro hT ξ hξ hm3 p
  apply value2_eq_zero_of_mem S.W (ξ p) p
  refine reduction S h p (hT p).2 (sqForm S.W (ξ p) p)
    (fun x y => by simp [sqForm, mul_comm]) ?_
  intro A hpA hA1 hA2 h33
  have hcard := h.card
  -- a set `H ⊇ A + p` of `r` marked points
  obtain ⟨H, hAH, -, hH⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (insert p A))
    (n := S.r) (by rw [Finset.card_insert_of_notMem hpA]; omega)
    (by rw [Finset.card_univ]; omega)
  have hpH : p ∈ H := hAH (Finset.mem_insert_self _ _)
  set I := H \ insert p A with hI
  have hIH : I ⊆ H := Finset.sdiff_subset
  have hpI : p ∉ I := fun hp => (Finset.mem_sdiff.1 hp).2 (Finset.mem_insert_self _ _)
  have hIc : I.card = S.r - 1 - A.card := by
    rw [hI, Finset.card_sdiff_of_subset hAH, hH, Finset.card_insert_of_notMem hpA]; omega
  have hA : H \ insert p I = A := by
    ext x
    simp only [hI, Finset.mem_sdiff, Finset.mem_insert]
    have := @hAH x
    simp only [Finset.mem_insert] at this
    by_cases hxp : x = p
    · subst hxp; simp [hpA]
    · tauto
  -- the objects of §§2, 7
  obtain ⟨F⟩ := Frame.nonempty S h hH
  obtain ⟨S0, hS⟩ := F.exists_hyp h
  have hξa : ∀ q ∈ H, ξ q ⟨F.a, F.a_mem⟩ ≠ 0 := fun q hq => xi_a_ne h hT ξ hξ F hq
  let X7 : Sec7Input S H :=
    { hs := h, hT := hT, F := F, ξ := ξ, hξ := hξ, hξa := hξa, hm3 := hm3,
      Sf := Frame.Sf S0, Sf_le := Frame.Sf_le, a_mem := Frame.a_mem_Sf hS,
      inv := Frame.inv_Sf hS, K_nz := Frame.K_nz hS }
  have hs1 : 1 ≤ S.r - 1 - A.card := by omega
  have hs29 : (S.r - 1 - A.card) * (S.r - 1 - A.card + 1) ≤ 2 * S.γ + 2 := by
    rw [show S.r - 1 - A.card + 1 = S.r - A.card by omega]; exact h33
  let X8 : Sec8Input S H :=
    { hs := h, hT := hT, F := F, ξ := ξ, hξ := hξ, hξa := hξa,
      Sf := Frame.Sf S0, Sf_le := Frame.Sf_le, a_mem := Frame.a_mem_Sf hS,
      inv := Frame.inv_Sf hS, K_nz := Frame.K_nz hS,
      sep := fun Q hQ hc q hq => Frame.sep_Sf hS Q hQ hc q hq,
      lemma12 := fun i hi V hV hVi hK => Frame.lemma12_Sf hS i hi V hV hVi hK,
      s := S.r - 1 - A.card, one_le_s := hs1, hs29 := hs29,
      restricted := X7.restricted _ hs1 hs29 }
  have := X8.direct hpH hIH hpI hIc
  rwa [hA] at this

end Castelnuovo.Q.Setting
