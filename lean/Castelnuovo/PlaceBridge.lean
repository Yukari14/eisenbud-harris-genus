import Castelnuovo.OrderSet
import TauCeti.FieldTheory.FunctionField.Place.Basic

/-!
# A rational place of a function field gives a `RationalOrder`

Bridge to TauCeti (local port of v4.34.0). A degree-one place `P` of `F / k` satisfies the
axioms of `Castelnuovo.RationalOrder`; hence for finite-dimensional subspaces `U, V ⊆ F`,
`dim UV ≥ dim U + dim V − 1` (the product bound of `linear_ranges.tex`, Section 1). Over an
algebraically closed constant field every place has degree one.
-/

namespace Castelnuovo

open Module TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem place_ord_pos_of_valuation_lt_one (P : Place k F) {f : F} (hf : f ≠ 0)
    (h : P.valuation f < 1) : 0 < P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega

/-- The order function of a degree-one place. -/
noncomputable def RationalOrder.ofPlace (P : Place k F) (hP : P.degree = 1) :
    RationalOrder k F where
  ord := P.ord
  ord_mul _ _ hx hy := P.ord_mul hx hy
  ord_add _ _ _ _ hxy := P.min_ord_le_ord_add hxy
  ord_const c _ := P.ord_algebraMap c
  rational x y hx hy hxy := by
    have hq : x / y ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg, P.ord_div hx hy, hxy, sub_self]
    obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.1 hP) _ hq
    refine ⟨c, ?_⟩
    by_cases h0 : x - c • y = 0
    · exact Or.inl h0
    right
    have hxy' : x - c • y = y * (x / y - algebraMap k F c) := by
      rw [Algebra.smul_def, mul_sub, mul_div_cancel₀ x hy, mul_comm]
    have hne : x / y - algebraMap k F c ≠ 0 := by
      intro h; apply h0; rw [hxy', h, mul_zero]
    rw [hxy', P.ord_mul hy hne, hxy]
    have := place_ord_pos_of_valuation_lt_one P hne hc
    omega

/-- **Product bound in a function field.** If `F / k` has a degree-one place, then for nonzero
finite-dimensional `U, V ⊆ F`, `dim UV ≥ dim U + dim V − 1`. -/
theorem finrank_mul_ge_of_place (P : Place k F) (hP : P.degree = 1) (U V : Submodule k F)
    [FiniteDimensional k U] [FiniteDimensional k V] (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    finrank k U + finrank k V - 1 ≤ finrank k (U * V : Submodule k F) :=
  (RationalOrder.ofPlace P hP).finrank_mul_ge U V hU hV

end Castelnuovo
