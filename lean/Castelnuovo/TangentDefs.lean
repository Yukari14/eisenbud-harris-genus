import Mathlib

/-!
# Lemma `tangent`: definitions

Source: `linear_ranges.tex`, Section 5 (`sectangent`).

A configuration is a family of vectors `Q : ι → V` (affine representatives of points of
`ℙ(V)`, labels may repeat geometric points).

* `h2 Q` is `h_Γ(2)`, the rank of quadratic forms restricted to the points.
* `tang Q i` is the (affine cone of the) tangent space at `Q i` of the base scheme of the
  quadrics through the points: the common kernel of the differentials `polar q (Q i)` over all
  quadratic forms `q` vanishing at every `Q s`. Its projective dimension is `finrank - 1`.
* `proj Q i` is the projection from the point `Q i`.
* `projSet Q C` is the projection from the points labelled by `C`.
-/

namespace Castelnuovo

open Module Submodule

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}

/-- Evaluation of quadratic forms at the points. -/
def evalQ (Q : ι → V) : QuadraticForm K V →ₗ[K] (ι → K) where
  toFun q s := q (Q s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalQ_apply (Q : ι → V) (q : QuadraticForm K V) (s : ι) :
    evalQ K Q q s = q (Q s) := rfl

/-- `h_Γ(2)`: the rank of quadratic forms restricted to the points. -/
noncomputable def h2 (Q : ι → V) : ℕ := finrank K (LinearMap.range (evalQ K Q))

/-- The tangent space at `Q i` of the base scheme of the quadrics through the points. -/
def tang (Q : ι → V) (i : ι) : Submodule K V where
  carrier := {τ | ∀ q : QuadraticForm K V, (∀ s, q (Q s) = 0) → QuadraticMap.polar q (Q i) τ = 0}
  add_mem' := by
    intro a b ha hb q hq
    rw [QuadraticMap.polar_add_right, ha q hq, hb q hq, add_zero]
  zero_mem' := by
    intro q _
    simp [QuadraticMap.polar]
  smul_mem' := by
    intro c a ha q hq
    rw [QuadraticMap.polar_smul_right, ha q hq, smul_zero]

variable {K}

/-- Projection from the point `Q i`. -/
def proj (Q : ι → V) (i : ι) : ι → V ⧸ (K ∙ Q i) := fun s => Submodule.mkQ _ (Q s)

/-- Projection from the points labelled by `C`. -/
def projSet (Q : ι → V) (C : Set ι) : ι → V ⧸ span K (Q '' C) := fun s => Submodule.mkQ _ (Q s)

end Castelnuovo
