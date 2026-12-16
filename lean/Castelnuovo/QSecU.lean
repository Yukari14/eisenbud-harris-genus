import Castelnuovo.QSecFrame
import Castelnuovo.QSecDelta
import Castelnuovo.QSecRed
import Castelnuovo.QSecU5

/-!
# Theorem Q, §§8.2–8.4: orthogonality conditions with derivatives, and the direct case

Source: `sec8.tex` §8.2 (Lemma `s8-t`, the spaces `𝒰_P`, `𝒱_P`, the maps `C̃_i` (eq. (35)),
Lemmas `s8-welldef`, `s8-choices`), §8.3 (Proposition `s8-cost`, Lemmas `s8-old-rows`,
`s8-error`, `s8-DV`, Corollary `s8-lambda`), §8.4 (Lemmas `s8-separate`, `s8-G-form`, `s8-edge`,
Proposition `s8-direct`).

The inputs from §7 are collected in `Sec8Input`, stated with functions on `Γ`:
* `Sf` is the space `S ⊆ W` of §7.1, `Dh Sf H = aW + ∑_{l ∈ H} b_l S(-l)` is the preimage of
  `D = D(S) ⊆ E` in `W²(-H)`, so `b = dim D = finrank (Dh Sf H) - (r + 1)`;
* `K_nz` is Proposition `s3-main`(b) (`K_l` is nonzero at every `m ≠ l`);
* `lemma12` is the implication (12) (`m(V) ≤ m(S) - 1` for `K_i ⊆ V ⊆ S(-i)`);
* `sep` is the part of (26) used in Lemma `s8-separate` (uniform columns of `S|_H` of rank `> b`);
* `restricted` is Corollary `s7-restricted`, eq. (31): `r - j - 1 + f'_{P,i} > b`, where
  `f'_{P,i} = dim Z(-P,-i) - dim Y_P(-i)`.

The conclusion `direct` is Proposition `s8-direct` in the dual form of `QSecRed.lean`:
`ξ_p ⊗ ξ_p ∈ EA (W(-p)) Σ'` with `Σ' = H - I - p`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Frame

variable {S : Setting L Γ} {H : Finset Γ} (F : Frame S H)

/-- `aW + ∑_{l ∈ P} b_l V(-l)`. -/
def Dh (V : Submodule L (Γ → L)) (P : Finset Γ) : Submodule L (Γ → L) :=
  F.aW ⊔ Submodule.span L {f | ∃ l ∈ P, ∃ v ∈ V, v l = 0 ∧ f = F.b l * v}

/-- `Y_I(-K)`: elements of `Z` vanishing on `I ∪ K` whose classes `C_i y`, `i ∈ I`, annihilate
`D(V)`. For `K = ∅` this is the space `Y_I` of §7.1. -/
def YI (V : Submodule L (Γ → L)) (I K : Finset Γ) : Submodule L (Γ → L) where
  carrier := {y | y ∈ van S.Z (I ∪ K) ∧ ∀ i ∈ I, ∀ x ∈ F.Dh V H, F.pr x (F.b i * y) = 0}
  add_mem' {y y'} hy hy' := ⟨(van S.Z (I ∪ K)).add_mem hy.1 hy'.1, fun i hi x hx => by
    rw [mul_add, map_add, hy.2 i hi x hx, hy'.2 i hi x hx, add_zero]⟩
  zero_mem' := ⟨(van S.Z (I ∪ K)).zero_mem, fun i _ x _ => by simp⟩
  smul_mem' c y hy := ⟨(van S.Z (I ∪ K)).smul_mem c hy.1, fun i hi x hx => by
    rw [mul_smul_comm, map_smul, hy.2 i hi x hx, smul_zero]⟩

end Frame

/-- The inputs of §8 from §§2, 4, 6, 7, for a fixed set `H` of `r` marked points. -/
structure Sec8Input (S : Setting L Γ) (H : Finset Γ) where
  hs : S.Standing
  hT : S.TangentMain
  F : Frame S H
  ξ : Γ → Module.Dual L S.W
  hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p
  hξa : ∀ q ∈ H, ξ q ⟨F.a, F.a_mem⟩ ≠ 0
  Sf : Submodule L (Γ → L)
  Sf_le : Sf ≤ S.W
  a_mem : F.a ∈ Sf
  inv : ∀ g : Symm L Γ, g.mapS S.W = S.W → (∀ x, g.π x ∈ H ↔ x ∈ H) → g.mapS Sf = Sf
  K_nz : ∀ l ∈ H, ∀ m ∈ H, l ≠ m → ∃ x ∈ Sf, x l = 0 ∧ x m = 1 ∧ F.b l * x ∈ F.aW
  sep : ∀ Q ⊆ H, Q.card + S.r ≤ finrank L (F.Dh Sf H) → ∀ q ∈ Q,
    ∃ v ∈ Sf, v q = 1 ∧ ∀ q' ∈ Q, q' ≠ q → v q' = 0
  lemma12 : ∀ i ∈ H, ∀ V : Submodule L (Γ → L), V ≤ Sf → (∀ v ∈ V, v i = 0) →
    (∀ x ∈ Sf, x i = 0 → F.b i * x ∈ F.aW → x ∈ V) →
    finrank L V + finrank L (F.Dh Sf H) + 1 ≤ finrank L (F.Dh V H) + finrank L Sf
  s : ℕ
  one_le_s : 1 ≤ s
  hs29 : s * (s + 1) ≤ 2 * S.γ + 2
  restricted : ∀ P ⊆ H, P.card < s → ∀ i ∈ H, i ∉ P →
    finrank L (F.Dh Sf H) + P.card + 1 + finrank L (F.YI Sf P {i}) ≤
      2 * S.r + finrank L (van S.Z (insert i P))

/-- The inputs, repackaged for the helper files `QSecU1`–`QSecU5`. -/
def Sec8Input.toInp {S : Setting L Γ} {H : Finset Γ} (X : Sec8Input S H) : U8.Inp S H where
  hs := X.hs
  hT := X.hT
  F := X.F
  ξ := X.ξ
  hξ := X.hξ
  hξa := X.hξa
  Sf := X.Sf
  Sf_le := X.Sf_le
  a_mem := X.a_mem
  inv := X.inv
  K_nz := X.K_nz
  sep := X.sep
  lemma12 := X.lemma12
  s := X.s
  one_le_s := X.one_le_s
  hs29 := X.hs29
  restricted := X.restricted

/-- **Proposition `s8-direct`** (dual form). -/
theorem Sec8Input.direct [CharZero L] {S : Setting L Γ} {H : Finset Γ} (X : Sec8Input S H)
    {p : Γ} {I : Finset Γ} (hp : p ∈ H) (hI : I ⊆ H) (hpI : p ∉ I) (hcard : I.card = X.s) :
    sqForm S.W (X.ξ p) p ∈ EA (van S.W {p}) (H \ insert p I) :=
  X.toInp.direct hp hI hpI hcard

end Castelnuovo.Q.Sec
