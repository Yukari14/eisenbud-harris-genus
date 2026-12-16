import Castelnuovo.QSecU
import Castelnuovo.QSecMac
import Castelnuovo.QSecCost4

/-!
# Theorem Q, §§7.1–7.3: the lower bound (31) for the rank of the orthogonality conditions

Source: `sec7.tex`: Lemmas `s7-S` (the parts `dim W²/SW = e`), `s7-decomp`, `s7-monotone`,
`s7-macaulay` (in `QSecMac.lean`), `s7-functional`, Proposition `s7-cost` (eq. (27)),
Proposition `s7-growth` (eq. (30)), Corollary `s7-restricted` (eq. (31)).

The inputs are collected in `Sec7Input`, stated with functions on `Γ` (`Sf` is the space `S` of
§7.1, see `QSecU.lean`). The lower bound (eq. (25)) for `m₃` is the field `hm3`.

Deviation from the paper: the paper uses `m₃ < r` (from §6) to get `dim Δ_H = m₃`; here only
`dim Δ_H = min (m₃, r)` is used, which suffices for the arithmetic of Proposition `s7-growth`.

The proof is in the helper files `QSecCost1`–`QSecCost4` (structure `C7.Inp`, a copy of
`Sec7Input`): `QSecCost1` §7.1 (Lemmas `s7-S`, `s7-decomp` (a), `s7-monotone`), `QSecCost2`
Lemma `s7-functional`, `QSecCost3` Proposition `s7-cost`, `QSecCost4` Proposition `s7-growth`
and Corollary `s7-restricted`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The inputs of §§7.2–7.3. -/
structure Sec7Input (S : Setting L Γ) (H : Finset Γ) where
  hs : S.Standing
  hT : S.TangentMain
  F : Frame S H
  ξ : Γ → Module.Dual L S.W
  hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p
  hξa : ∀ q ∈ H, ξ q ⟨F.a, F.a_mem⟩ ≠ 0
  hm3 : 2 * S.h ≤ 3 * m3 S.W ξ + Fintype.card Γ
  Sf : Submodule L (Γ → L)
  Sf_le : Sf ≤ S.W
  a_mem : F.a ∈ Sf
  inv : ∀ g : Symm L Γ, g.mapS S.W = S.W → (∀ x, g.π x ∈ H ↔ x ∈ H) → g.mapS Sf = Sf
  K_nz : ∀ l ∈ H, ∀ m ∈ H, l ≠ m → ∃ x ∈ Sf, x l = 0 ∧ x m = 1 ∧ F.b l * x ∈ F.aW

/-- The inputs, repackaged for the helper files `QSecCost1`–`QSecCost4`. -/
def Sec7Input.toInp {S : Setting L Γ} {H : Finset Γ} (X : Sec7Input S H) : C7.Inp S H where
  hs := X.hs
  hT := X.hT
  F := X.F
  ξ := X.ξ
  hξ := X.hξ
  hξa := X.hξa
  hm3 := X.hm3
  Sf := X.Sf
  Sf_le := X.Sf_le
  a_mem := X.a_mem
  inv := X.inv
  K_nz := X.K_nz

/-- **Corollary `s7-restricted`**, eq. (31): `r - j - 1 + f'_{P,i} > b`. -/
theorem Sec7Input.restricted [CharZero L] {S : Setting L Γ} {H : Finset Γ} (X : Sec7Input S H)
    (s : ℕ) (h1 : 1 ≤ s) (h29 : s * (s + 1) ≤ 2 * S.γ + 2) :
    ∀ P ⊆ H, P.card < s → ∀ i ∈ H, i ∉ P →
      finrank L (X.F.Dh X.Sf H) + P.card + 1 + finrank L (X.F.YI X.Sf P {i}) ≤
        2 * S.r + finrank L (van S.Z (insert i P)) :=
  X.toInp.restricted s h1 h29

end Castelnuovo.Q.Sec
