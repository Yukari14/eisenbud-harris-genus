import Castelnuovo.QSetup

/-!
# Theorem Q: the targets of the linear-algebra sections

Source: the manuscript *Quadrics through symmetric point sets and curves of small degree*.
Each `def … : Prop` below is the exact statement of one
block of the paper, in the setting of `QSetup.lean`; the files `Q*.lean` prove them.

* `TangentMain` — §§2–4, Proposition `s4-main` (eq:14): at every marked point the tangent space of
  `X` is one-dimensional (`finrank (tangent p) = 2` for the affine cone) and
  `dim W(-p)² = h - 2`.
* `SecondOrder` — §§7–8, Proposition `s8-second-order` (eq:32): given the tangent directions
  `ξ_p` and the lower bound `3 m₃ ≥ 2h - d` of Proposition `s6-m3` (eq:25), every quadric through
  `Γ` that is singular at `p` vanishes at `ξ_p`.
-/

namespace Castelnuovo.Q

open Module TensorProduct

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The multiplication map `W ⊗ W ⊗ W → L^Γ`. -/
noncomputable def mulMap3 (W : Submodule L (Γ → L)) : W ⊗[L] W ⊗[L] W →ₗ[L] (Γ → L) :=
  TensorProduct.lift ((LinearMap.mul L (Γ → L)).compl₁₂ (mulMap W) W.subtype)

/-- `I₃(Γ)`: cubics through the points. -/
noncomputable def I3 (W : Submodule L (Γ → L)) : Submodule L (W ⊗[L] W ⊗[L] W) :=
  LinearMap.ker (mulMap3 W)

/-- Derivative of a cubic at `ev_p` in the direction `ξ`:
`a ⊗ b ⊗ c ↦ ξ(a) b(p) c(p) + a(p) ξ(b) c(p) + a(p) b(p) ξ(c)`. -/
noncomputable def deriv3 (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) (p : Γ) :
    W ⊗[L] W ⊗[L] W →ₗ[L] L :=
  TensorProduct.lift
    ((LinearMap.mul L L).compl₁₂ (deriv W ξ p) (ev W p) +
      (LinearMap.mul L L).compl₁₂ (TensorProduct.lift
        ((LinearMap.mul L L).compl₁₂ (ev W p) (ev W p))) ξ)

/-- `m₃`: the rank of the map sending a cubic through `Γ` to its derivatives `(∂_{ξ_p} G)(p)`
along the directions `ξ_p` (paper §6, before Proposition `s6-m3`). -/
noncomputable def m3 (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) : ℕ :=
  finrank L ↥((LinearMap.pi fun p => deriv3 W (ξ p) p).comp (I3 W).subtype).range

/-- The value of a quadric at a vector `ξ ∈ W^∨`: `a ⊗ b ↦ ξ(a) ξ(b)`. -/
noncomputable def value2 (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) :
    W ⊗[L] W →ₗ[L] L :=
  TensorProduct.lift ((LinearMap.mul L L).compl₁₂ ξ ξ)

/-- The inclusion `W(-p) → W`. -/
def vanIncl (W : Submodule L (Γ → L)) (p : Γ) : ↥(van W {p}) →ₗ[L] W :=
  Submodule.inclusion inf_le_left

/-- Quadrics singular at `p`: the image of `W(-p) ⊗ W(-p)` in `W ⊗ W`. -/
noncomputable def singAt (W : Submodule L (Γ → L)) (p : Γ) : Submodule L (W ⊗[L] W) :=
  LinearMap.range (TensorProduct.map (vanIncl W p) (vanIncl W p))

namespace Setting

variable (S : Setting L Γ)

/-- **Proposition `s4-main`** (§§2–4). -/
def TangentMain : Prop :=
  ∀ p : Γ, finrank L (tangent S.W p) = 2 ∧
    finrank L ↥((van S.W {p}) ^ 2) = S.h - 2

/-- **Proposition `s8-second-order`** (§§7–8), with the inputs it uses from §§4 and 6:
the tangent directions `ξ_p` and the bound (eq:25) `3 m₃ ≥ 2h - d`. -/
def SecondOrder : Prop :=
  S.TangentMain →
  ∀ ξ : Γ → Module.Dual L S.W,
    (∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p) →
    2 * S.h ≤ 3 * m3 S.W ξ + Fintype.card Γ →
    ∀ p, ∀ G ∈ I2 S.W ⊓ singAt S.W p, value2 S.W (ξ p) G = 0

end Setting

end Castelnuovo.Q
