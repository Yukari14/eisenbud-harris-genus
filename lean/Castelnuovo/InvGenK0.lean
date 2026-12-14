import Castelnuovo.GenericPencil
import Castelnuovo.InvSpecChain

/-!
# The quadratic inverse theorem: the generic flag over `K₀`, and its specialization

`gen_flag_K0`: if the generic pencil does not fill `W₀³`, the left kernel `S` of a functional
`φ` vanishing on `span{a,b} W₀²` satisfies, besides the inequalities of `case_two`, the rank
condition `dim S W₀ + 3 ≤ dim (S² ⊔ span{a,b} W₀) + dim S` (from `dim W² ≤ 3r - 1`).

`case_two_chain`: `case_two` together with a good chain over `Ω`, specialized at the same
point `t` to a good chain over every algebraically closed `k'`.
-/

namespace Castelnuovo.Inverse

open Module Castelnuovo.GenericPencil
open scoped TensorProduct

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem range_pencil_eq {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (a b : A) (V : Submodule K A) :
    LinearMap.range (pencil a b V) = Submodule.span K {a, b} * V := by
  refine le_antisymm ?_ (span_pair_mul_le_range_pencil a b V)
  intro x hx
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_range_pencil.mp hx
  exact add_mem (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert _ _)) hp)
    (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) hq)

local notation "σr" r => Fin (r + 1) ⊕ Fin (r + 1)
local notation "𝕂r" r => K0 (Fin (r + 1) ⊕ Fin (r + 1)) k

/-- The generic `dim W₀ = r + 1` and `dim W₀² ≤ dim W²`. -/
theorem gen_dims [CharZero k] [FiniteDimensional k F] (W : Submodule k F) {r : ℕ}
    (hW : finrank k W = r + 1) (w : Fin (r + 1) → F)
    (hspanW : Submodule.span k (Set.range w) = W) :
    finrank (𝕂r r) (genW k w) = r + 1 ∧
      finrank (𝕂r r) ↥(genW k w * genW k w) ≤ finrank k ↥(W * W) := by
  classical
  constructor
  · apply le_antisymm
    · have := finrank_range_le_card (R := 𝕂r r) (fun i => (1 : 𝕂r r) ⊗ₜ[k] w i)
      rw [Fintype.card_fin] at this
      exact this
    · have i7 := finrank_spec_le (wfam k w) (fun _ => (0 : k))
      rw [span_toGen_wfam, span_spec_wfam, hspanW] at i7
      omega
  · obtain ⟨p, hp0, hp⟩ := exists_poly_finrank_ge (fprod (wfam k w) (wfam k w))
    obtain ⟨t, ht⟩ := Castelnuovo.Sym.exists_eval_ne_zero hp0
    have e := hp t ht
    rw [span_toGen_fprod, span_spec_fprod, span_toGen_wfam, span_spec_wfam, hspanW] at e
    exact e

/-- **The generic flag over `K₀`.** -/
theorem gen_flag_K0 [CharZero k] [FiniteDimensional k F] (hsym : Castelnuovo.Sym.IsSymmetric k F)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r : ℕ} (hW : finrank k W = r + 1)
    (hN : 2 * r + 1 ≤ finrank k F) (hW2 : finrank k ↥(W * W) + 1 ≤ 3 * r)
    (w : Fin (r + 1) → F) (hspanW : Submodule.span k (Set.range w) = W)
    (hcase : ¬ finrank (𝕂r r)
        ↥(Submodule.span (𝕂r r) {toGen (genA k w), toGen (genB k w)} *
          (genW k w * genW k w)) =
      finrank (𝕂r r) ↥(genW k w * (genW k w * genW k w))) :
    ∃ φ : (𝕂r r) ⊗[k] F →ₗ[𝕂r r] 𝕂r r,
      toGen (genA k w) ∈ leftKer (genW k w) (genW k w * genW k w) φ ∧
      toGen (genB k w) ∈ leftKer (genW k w) (genW k w * genW k w) φ ∧
      leftKer (genW k w) (genW k w * genW k w) φ ≠ genW k w ∧
      toGen (genA k w) ≠ 0 ∧
      finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ * genW k w) +
          finrank (𝕂r r) ↥(genW k w) ≤
        finrank (𝕂r r) ↥(genW k w * genW k w) +
          finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ) ∧
      finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ *
          leftKer (genW k w) (genW k w * genW k w) φ) + (2 * r + 1) + 1 ≤
        finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ * genW k w) +
          2 * finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ) ∧
      finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ * genW k w) + 3 ≤
        finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ *
            leftKer (genW k w) (genW k w * genW k w) φ ⊔
          Submodule.span (𝕂r r) {toGen (genA k w), toGen (genB k w)} * genW k w) +
          finrank (𝕂r r) ↥(leftKer (genW k w) (genW k w * genW k w) φ) := by
  classical
  obtain ⟨ha0, hpen⟩ := gen_pencil hsym W h1 hW hN w hspanW
  obtain ⟨hdW, hdW2⟩ := gen_dims W hW w hspanW
  have haW : toGen (genA k w) ∈ genW k w := toGen_polyW_mem w _
  have hbW : toGen (genB k w) ∈ genW k w := toGen_polyW_mem w _
  have hPW : Submodule.span (𝕂r r) {toGen (genA k w), toGen (genB k w)} ≤ genW k w := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨haW, hbW⟩
  have hUle : Submodule.span (𝕂r r) {toGen (genA k w), toGen (genB k w)} *
      (genW k w * genW k w) ≤ genW k w * (genW k w * genW k w) := mul_le_mul' hPW le_rfl
  have hlt := lt_of_le_of_ne hUle (fun h => hcase (by rw [h]))
  obtain ⟨v, hv, hvU⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨φ, hφv, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvU inferInstance
  have hφ0 : ∀ y ∈ Submodule.span (𝕂r r)
      {toGen (genA k w), toGen (genB k w)} * (genW k w * genW k w), φ y = 0 := by
    intro y hy
    have : φ y ∈ (Submodule.span (𝕂r r)
        {toGen (genA k w), toGen (genB k w)} * (genW k w * genW k w)).map φ := ⟨y, hy, rfl⟩
    rw [hφU, Submodule.mem_bot] at this
    exact this
  set S := leftKer (genW k w) (genW k w * genW k w) φ with hS
  have hSdef : ∀ u, u ∈ S ↔ u ∈ genW k w ∧ ∀ z ∈ genW k w * genW k w, φ (u * z) = 0 :=
    fun u => Iff.rfl
  have haS : toGen (genA k w) ∈ S := ⟨haW, fun z hz =>
    hφ0 _ (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert _ _)) hz)⟩
  have hbS : toGen (genB k w) ∈ S := ⟨hbW, fun z hz =>
    hφ0 _ (Submodule.mul_mem_mul
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hz)⟩
  have hSne : S ≠ genW k w := by
    intro hEq
    apply hφv
    refine phi_vanish (S := S) (W := genW k w) (fun u hu z hz => ((hSdef u).1 hu).2 z hz) ?_
    rw [hEq]
    exact hv
  have hDa : ∀ e ∈ genW k w, ∃ D : _ →+ _, IsLeibniz D ∧
      (∀ x ∈ genW k w, D x ∈ genW k w) ∧ D (toGen (genA k w)) = e ∧
        D (toGen (genB k w)) = 0 :=
    fun e he => exists_deriv w Sum.inl Sum.inr Sum.inl_injective
      (fun i j => Sum.inl_ne_inr) he
  have hDb : ∀ e ∈ genW k w, ∃ D : _ →+ _, IsLeibniz D ∧
      (∀ x ∈ genW k w, D x ∈ genW k w) ∧ D (toGen (genA k w)) = 0 ∧
        D (toGen (genB k w)) = e := by
    intro e he
    obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_deriv w Sum.inr Sum.inl Sum.inr_injective
      (fun i j => Sum.inr_ne_inl) he
    exact ⟨D, hD1, hD2, hD4, hD3⟩
  have hex := excess_descent hSdef haS hbS ha0 hDa hDb
  have hcod := codim_bound hSdef
  have hP := Submodule.finrank_mono (le_sup_right (a := S * S)
    (b := Submodule.span (𝕂r r) {toGen (genA k w), toGen (genB k w)} * genW k w))
  rw [range_pencil_eq] at hpen hex
  refine ⟨φ, haS, hbS, hSne, ha0, hcod, ?_, ?_⟩
  · rw [← hS]; omega
  · rw [← hS]; omega

/-- **`case_two` with a specialized good chain.** -/
theorem case_two_chain [CharZero k] [FiniteDimensional k F] (W : Submodule k F) {r : ℕ}
    (hW : finrank k W = r + 1)
    (w : Fin (r + 1) → F) (hwW : ∀ i, w i ∈ W) (hspanW : Submodule.span k (Set.range w) = W)
    (S : Submodule (𝕂r r) ((𝕂r r) ⊗[k] F))
    (hSW₀ : S ≤ genW k w) (haS : toGen (genA k w) ∈ S) (hSne : S ≠ genW k w)
    (ha0 : toGen (genA k w) ≠ 0)
    (hcod : finrank (𝕂r r) ↥(S * genW k w) + finrank (𝕂r r) ↥(genW k w) ≤
      finrank (𝕂r r) ↥(genW k w * genW k w) + finrank (𝕂r r) ↥S)
    (hex : finrank (𝕂r r) ↥(S * S) + (2 * r + 1) + 1 ≤
      finrank (𝕂r r) ↥(S * genW k w) + 2 * finrank (𝕂r r) ↥S)
    (hpenS : 2 * r + 1 ≤ finrank (𝕂r r) ↥(S * genW k w))
    (hchain : ∀ {m : ℕ} (sf : Fin m → MvPolynomial (σr r) k ⊗[k] F),
      Submodule.span (𝕂r r) (Set.range fun l => toGen (sf l)) = S →
      GoodChain (AlgebraicClosure (𝕂r r))
        (Submodule.span _ (Set.range fun p => jΩ k F (σr r) (sf p)))
        (Submodule.span _ (Set.range fun l => jΩ k F (σr r)
          ((1 : MvPolynomial (σr r) k) ⊗ₜ[k] w l)))) :
    ∃ a ∈ W, a ≠ 0 ∧ ∃ S : Submodule k F, S ≤ W ∧ a ∈ S ∧ S ≠ W ∧
      finrank k ↥(S * W) + finrank k W ≤ finrank k ↥(W * W) + finrank k S ∧
      finrank k ↥(S * S) + 2 * finrank k W ≤ finrank k ↥(S * W) + 2 * finrank k S ∧
      2 * r + 1 ≤ finrank k ↥(S * W) ∧ GoodChainBar k S W := by
  classical
  obtain ⟨m, c, hcS⟩ := exists_polyW_span S hSW₀
  set sf : Fin (m + 1) → MvPolynomial (σr r) k ⊗[k] F :=
    fun l => polyW w ((Fin.cons (fun i => MvPolynomial.X (Sum.inl i)) c :
      Fin (m + 1) → Fin (r + 1) → MvPolynomial (σr r) k) l)
  have gS : Submodule.span (𝕂r r) (Set.range fun l => toGen (sf l)) = S := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      cases l using Fin.cases with
      | zero => exact haS
      | succ l =>
        rw [SetLike.mem_coe, ← hcS]
        exact Submodule.subset_span ⟨l, rfl⟩
    · rw [← hcS]
      exact Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨l.succ, rfl⟩)
  obtain ⟨pS, hpS0, hpS⟩ := exists_poly_finrank_ge sf
  obtain ⟨pSW, hpSW0, hpSW⟩ := exists_poly_finrank_ge (fprod sf (wfam k w))
  obtain ⟨pW2, hpW20, hpW2⟩ := exists_poly_finrank_ge (fprod (wfam k w) (wfam k w))
  obtain ⟨pa, hpa0, hpa⟩ := exists_poly_spec_ne_zero (genA k w) ha0
  have hw' : ∀ i, w i ∈ Submodule.span k (Set.range w) := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨t, ht, hbar⟩ := goodChainBar_of_spec w sf (fun t p => spec_polyW_mem t hw' _)
    (hchain sf gS) (mul_ne_zero (mul_ne_zero (mul_ne_zero hpS0 hpSW0) hpW20) hpa0)
  rw [hspanW] at hbar
  rw [map_mul, map_mul, map_mul] at ht
  have ht4 := right_ne_zero_of_mul ht
  have ht' := left_ne_zero_of_mul ht
  have ht3 := right_ne_zero_of_mul ht'
  have ht'' := left_ne_zero_of_mul ht'
  have ht2 := right_ne_zero_of_mul ht''
  have ht1 := left_ne_zero_of_mul ht''
  have i1 := hpS t ht1
  have i2 := hpSW t ht2
  have i3 := hpW2 t ht3
  have i4 := finrank_spec_le sf t
  have i5 := finrank_spec_le (fprod sf (wfam k w)) t
  have i6 := finrank_spec_le (fprod sf sf) t
  rw [gS] at i1 i4
  rw [span_toGen_fprod, span_spec_fprod, gS, span_toGen_wfam, span_spec_wfam, hspanW] at i2
  rw [span_toGen_fprod, span_spec_fprod, gS, span_toGen_wfam, span_spec_wfam, hspanW] at i5
  rw [span_toGen_fprod, span_spec_fprod, span_toGen_wfam, span_spec_wfam, hspanW] at i3
  rw [span_toGen_fprod, span_spec_fprod, gS] at i6
  have i8 : finrank (𝕂r r) ↥(genW k w) ≤ r + 1 := by
    have := finrank_range_le_card (R := 𝕂r r) (fun i => (1 : 𝕂r r) ⊗ₜ[k] w i)
    rw [Fintype.card_fin] at this
    exact this
  have i9 : finrank (𝕂r r) ↥S < finrank (𝕂r r) ↥(genW k w) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hSW₀ hSne)
  have i7 := finrank_spec_le (wfam k w) t
  rw [span_toGen_wfam, span_spec_wfam, hspanW] at i7
  refine ⟨spec t (genA k w), spec_polyW_mem t hwW _, hpa t ht4,
    Submodule.span k (Set.range fun l => spec t (sf l)), ?_, Submodule.subset_span ⟨0, rfl⟩,
    ?_, ?_, ?_, ?_, hbar⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact spec_polyW_mem t hwW _
  · intro hEq
    rw [hEq] at i4
    omega
  · omega
  · omega
  · omega

end Castelnuovo.Inverse
