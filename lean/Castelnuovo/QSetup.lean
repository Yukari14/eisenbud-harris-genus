import Mathlib

/-!
# Theorem Q (quadrics through symmetric point sets): the linear-algebra setting

Source: the manuscript *Quadrics through symmetric point sets and curves of small degree*,
§1 "Notation".

The marked points form a finite type `Γ`; coordinates take values in a field `L` (in the paper the
algebraic closure `k̄` of the base field). A form of degree `i` is regarded as a function
`Γ → L`; `W ⊆ L^Γ` is the space of linear forms, normalized so that the constant function `1`
lies in `W` (the paper's `ℓ₀`).

**Symmetry.** The Galois group acts on `L^Γ` semilinearly: `(g f)(π p) = σ (f p)`. A `Symm` is a
pair `(σ, π)`; the setting records that the symmetries preserving `W` induce every even permutation
of `Γ` (symmetric position: the monodromy contains `A_d`, as for general hyperplane
sections of curves). Spaces built canonically from `W` and from a choice of marked points are
stable under the symmetries that preserve the choice.

**Quadrics.** Quadrics are elements of `W ⊗ W`; `I₂ = ker (W ⊗ W → L^Γ)` (the antisymmetric
tensors lie in it, and are harmless: every derivative below kills them).
For `ξ ∈ W^∨` and a marked point `p`, `deriv ξ p (a ⊗ b) = a(p) ξ(b) + ξ(a) b(p)` is the derivative
of the quadric at the point `ev_p` in the direction `ξ`. The (affine cone) tangent space of the base
scheme `X` of `I₂` at `p` is `tangent p = {ξ | ∀ G ∈ I₂, deriv ξ p G = 0}`; it contains `ev_p`,
so `dim T_p X = finrank (tangent p) - 1`.
-/

namespace Castelnuovo.Q

open Module TensorProduct

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- A semilinear symmetry of `L^Γ`: a field automorphism and a permutation of the points. -/
structure Symm (L Γ : Type*) [Field L] where
  σ : L ≃+* L
  π : Equiv.Perm Γ

namespace Symm

/-- The action on functions: `(g f)(π p) = σ (f p)`. -/
def act (g : Symm L Γ) (f : Γ → L) : Γ → L := fun q => g.σ (f (g.π.symm q))

/-- The action as a semilinear map. -/
def actₛₗ (g : Symm L Γ) : (Γ → L) →ₛₗ[(g.σ : L →+* L)] (Γ → L) where
  toFun := g.act
  map_add' f f' := by ext q; simp [act]
  map_smul' c f := by ext q; simp [act]

/-- Image of a subspace. -/
def mapS (g : Symm L Γ) (U : Submodule L (Γ → L)) : Submodule L (Γ → L) := U.map g.actₛₗ

end Symm

/-- Evaluation at a marked point, as a linear functional on a subspace. -/
def ev (U : Submodule L (Γ → L)) (p : Γ) : Module.Dual L U :=
  (LinearMap.proj p).comp U.subtype

/-- `U(-P)`: the elements of `U` vanishing on the set `P` of marked points. -/
def van (U : Submodule L (Γ → L)) (P : Finset Γ) : Submodule L (Γ → L) :=
  U ⊓ ⨅ q ∈ P, LinearMap.ker (LinearMap.proj q)

/-- The pairing `⟨f, g⟩ = ∑_p f(p) g(p)` and the orthogonal complement. -/
def perp (U : Submodule L (Γ → L)) : Submodule L (Γ → L) where
  carrier := {f | ∀ u ∈ U, ∑ q, f q * u q = 0}
  add_mem' {f g} hf hg u hu := by simp [add_mul, Finset.sum_add_distrib, hf u hu, hg u hu]
  zero_mem' u _ := by simp
  smul_mem' c f hf u hu := by simp [mul_assoc, ← Finset.mul_sum, hf u hu]

/-- The multiplication map `W ⊗ W → L^Γ`. -/
noncomputable def mulMap (W : Submodule L (Γ → L)) : W ⊗[L] W →ₗ[L] (Γ → L) :=
  TensorProduct.lift ((LinearMap.mul L (Γ → L)).compl₁₂ W.subtype W.subtype)

/-- `I₂(Γ)`: quadrics through the points. -/
noncomputable def I2 (W : Submodule L (Γ → L)) : Submodule L (W ⊗[L] W) :=
  LinearMap.ker (mulMap W)

/-- The derivative at `ev_p` in the direction `ξ`: `a ⊗ b ↦ a(p) ξ(b) + ξ(a) b(p)`. -/
noncomputable def deriv (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) (p : Γ) :
    W ⊗[L] W →ₗ[L] L :=
  TensorProduct.lift
    ((LinearMap.mul L L).compl₁₂ (ev W p) ξ + (LinearMap.mul L L).compl₁₂ ξ (ev W p))

/-- The tangent space (of the affine cone) of the base scheme of `I₂` at `p`. -/
noncomputable def tangent (W : Submodule L (Γ → L)) (p : Γ) : Submodule L (Module.Dual L W) where
  carrier := {ξ | ∀ G ∈ I2 W, deriv W ξ p G = 0}
  add_mem' {ξ η} hξ hη G hG := by
    have h : deriv W (ξ + η) p = deriv W ξ p + deriv W η p := by
      apply TensorProduct.ext'; intro a b; simp [deriv]; ring
    rw [h, LinearMap.add_apply, hξ G hG, hη G hG, add_zero]
  zero_mem' G _ := by
    have h : deriv W 0 p = 0 := by apply TensorProduct.ext'; intro a b; simp [deriv]
    rw [h, LinearMap.zero_apply]
  smul_mem' c ξ hξ G hG := by
    have h : deriv W (c • ξ) p = c • deriv W ξ p := by
      apply TensorProduct.ext'; intro a b; simp [deriv]; ring
    rw [h, LinearMap.smul_apply, hξ G hG, smul_zero]

/-- The `i`-fold products `W^i` (`W^0 = L·1`). -/
def pow (W : Submodule L (Γ → L)) (i : ℕ) : Submodule L (Γ → L) := W ^ i

/-- **The standing setting of Theorem Q** (paper §1.0 and (eq:s1-param)): `w = r + 1`,
`h = dim W² = 2r + 1 + γ` with `0 ≤ γ ≤ r - 2`, the points in symmetric position. -/
structure Setting (L Γ : Type*) [Field L] [Fintype Γ] where
  W : Submodule L (Γ → L)
  r : ℕ
  γ : ℕ
  one_mem : (1 : Γ → L) ∈ W
  finrank_W : finrank L W = r + 1
  finrank_W2 : finrank L ↥(W ^ 2) = 2 * r + 1 + γ
  hγ : γ + 2 ≤ r
  /-- The symmetries preserving `W` induce every even permutation of `Γ` (symmetric position:
  the Galois image contains `A_d`). -/
  full : ∀ π ∈ @alternatingGroup Γ _ (Classical.decEq Γ), ∃ g : Symm L Γ, g.π = π ∧ g.mapS W = W

namespace Setting

variable (S : Setting L Γ)

/-- `u = r - 1 - γ ≥ 1`. -/
def u : ℕ := S.r - 1 - S.γ

/-- `ε = 1` iff `γ = r - 2`. -/
def ε : ℕ := if S.γ + 2 = S.r then 1 else 0

/-- `h = dim W²`. -/
def h : ℕ := 2 * S.r + 1 + S.γ

/-- `Z = (W²)^⊥`. -/
def Z : Submodule L (Γ → L) := perp (S.W ^ 2)

/-- **The standing assumptions** on a minimal counterexample (Proposition `s1-minimal`,
(eq:3), (eq:4)) together with `τ ≤ 1` (Lemma `s1-tau`, (eq:2)): `r ≥ 3`,
`d = 2r + 2γ + 3 + 2ε`, `W³ = L^Γ`, and the tangent space at every point has dimension at most
one (`finrank (tangent p) ≤ 2`). -/
structure Standing : Prop where
  three_le_r : 3 ≤ S.r
  card : Fintype.card Γ = 2 * S.r + 2 * S.γ + 3 + 2 * S.ε
  cube : S.W ^ 3 = ⊤
  tau : ∀ p, finrank L (tangent S.W p) ≤ 2

end Setting

end Castelnuovo.Q
