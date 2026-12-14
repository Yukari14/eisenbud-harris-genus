import Castelnuovo.Symmetric

/-!
# Section 3: the constant field (`E = k`), group-theoretic and Galois part

Source: `linear_ranges.tex`, §3 "Localizing at evaluation": "Here `[E:k] ≤ b < N`, so `F` and `E`
are linearly disjoint. Indeed the image of the absolute Galois group of `E` in `S_N` has index at
most `[E:k]`. An intransitive subgroup preserves a nonempty proper subset and has index at least
`N`. Thus `x` still has degree `N` over `E`."

* `le_choose`: `N ≤ C(N, j)` for `0 < j < N`.
* `isPretransitive_of_index_lt`: a subgroup of `Perm α` of index `< |α|` is transitive.
-/

namespace Castelnuovo.ConstField

open Module
open scoped Pointwise

theorem le_choose {N j : ℕ} (h1 : 1 ≤ j) (h2 : j < N) : N ≤ N.choose j := by
  induction N generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h3 := ih (j := i) hi (by omega)
      have h4 : 0 < n.choose (i + 1) := Nat.choose_pos (by omega)
      omega

/-- A subgroup of `Perm α` of index less than `|α|` acts transitively. -/
theorem isPretransitive_of_index_lt {α : Type*} [Fintype α]
    (H : Subgroup (Equiv.Perm α)) (hH : H.index < Fintype.card α) (a b : α) :
    ∃ h ∈ H, h a = b := by
  classical
  by_contra hab
  push Not at hab
  -- the orbit of `a`
  let O : Finset α := Finset.univ.filter fun c => ∃ h ∈ H, h a = c
  have haO : a ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, H.one_mem, rfl⟩
  have hbO : b ∉ O := fun hb => by
    obtain ⟨h, hh, hhb⟩ := (Finset.mem_filter.mp hb).2
    exact hab h hh hhb
  have hn1 : 1 ≤ O.card := Finset.card_pos.mpr ⟨a, haO⟩
  have hnN : O.card < Fintype.card α :=
    Finset.card_lt_univ_of_notMem hbO
  let s : Set.powersetCard α O.card := ⟨O, rfl⟩
  -- `H` stabilizes the orbit
  have hle : H ≤ MulAction.stabilizer (Equiv.Perm α) s := by
    intro h hh
    rw [MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    change h • O = O
    have hsub : h • O ⊆ O := by
      intro c hc
      rw [Finset.mem_smul_finset] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h * g, H.mul_mem hh hg, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_smul_finset])
  haveI := Set.powersetCard.isPretransitive (α := α) (n := O.card)
  have hidx : (MulAction.stabilizer (Equiv.Perm α) s).index = (Fintype.card α).choose O.card := by
    rw [MulAction.index_stabilizer_of_transitive, Set.powersetCard.card, Nat.card_eq_fintype_card]
  have hH0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hdvd := Subgroup.index_dvd_of_le hle
  have hle2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hH0) hdvd
  have := le_choose hn1 hnN
  omega

section Galois

open Polynomial Castelnuovo.Sym

variable {k : Type*} [Field k]

/-- Post-composition action of `Aut(k̄/k)` on `k`-embeddings into `k̄`. -/
noncomputable def embAction (L : Type*) [Field L] [Algebra k L] :
    MulAction (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (L →ₐ[k] AlgebraicClosure k) where
  smul g φ := (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k).comp φ
  one_smul _ := AlgHom.ext fun _ => rfl
  mul_smul _ _ _ := AlgHom.ext fun _ => rfl

attribute [local instance] embAction

variable {F : Type*} [Field F] [Algebra k F]

/-- **Linear disjointness** (§3): for symmetric `F = k(x)` and a finite extension `E/k` with
`[E:k] < N`, the minimal polynomial of `x` stays irreducible over `E`. -/
theorem irreducible_map_minpoly [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    {x : F} (hxF : IntermediateField.adjoin k {x} = ⊤)
    (E : Type*) [Field E] [Algebra k E] [FiniteDimensional k E]
    (hE : finrank k E < finrank k F) :
    Irreducible ((minpoly k x).map (algebraMap k E)) := by
  classical
  have hxint : IsIntegral k x := IsIntegral.of_finite k x
  let τ : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  -- the permutation representation is onto (symmetry)
  let π := MulAction.toPermHom (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (F →ₐ[k] AlgebraicClosure k)
  have hπ : Function.Surjective π := by
    intro p
    obtain ⟨g, hg⟩ := hsym p
    exact ⟨g, Equiv.ext fun σ => hg σ⟩
  let Gτ := MulAction.stabilizer (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) τ
  let H := Gτ.map π
  have hGτ : Gτ.index ≤ finrank k E := by
    rw [MulAction.index_stabilizer]
    calc (MulAction.orbit _ τ).ncard ≤ Nat.card (E →ₐ[k] AlgebraicClosure k) :=
          Set.ncard_le_card _
      _ = finrank k E := by rw [Nat.card_eq_fintype_card, AlgHom.card]
  have hGτ0 : Gτ.index ≠ 0 := by
    rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨τ, MulAction.mem_orbit_self τ⟩).ne'
  have hHG : H.index ≤ Gτ.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hGτ0) (Subgroup.index_map_dvd Gτ hπ)
  have hH : H.index < Fintype.card (F →ₐ[k] AlgebraicClosure k) := by
    rw [card_emb]; exact lt_of_le_of_lt (hHG.trans hGτ) hE
  have htrans := isPretransitive_of_index_lt H hH
  -- an embedding is determined by the image of `x`
  have hinj : Function.Injective fun σ : F →ₐ[k] AlgebraicClosure k => σ x := by
    intro σ σ' h
    have h2 : Algebra.adjoin k {x} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxint.isAlgebraic, hxF,
        IntermediateField.top_toSubalgebra]
    exact AlgHom.ext_of_adjoin_eq_top h2 fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]; exact h
  have hdegμ : (minpoly k x).natDegree = finrank k F := by
    rw [← IntermediateField.adjoin.finrank hxint, hxF, IntermediateField.finrank_top']
  have hmonic : ((minpoly k x).map (algebraMap k E)).Monic := (minpoly.monic hxint).map _
  rw [hmonic.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := congrArg natDegree h1
    rw [natDegree_map, natDegree_one] at this
    exact (minpoly.natDegree_pos hxint).ne' this
  -- every conjugate `σ x` is a root of `f^τ` or of `g^τ`
  have hfac : (minpoly k x).map (algebraMap k (AlgebraicClosure k)) =
      f.map τ.toRingHom * g.map τ.toRingHom := by
    have hτ : τ.toRingHom.comp (algebraMap k E) = algebraMap k (AlgebraicClosure k) :=
      RingHom.ext fun c => τ.commutes c
    rw [← Polynomial.map_mul, hfg, Polynomial.map_map, hτ]
  have hroot : ∀ σ : F →ₐ[k] AlgebraicClosure k,
      (f.map τ.toRingHom).eval (σ x) = 0 ∨ (g.map τ.toRingHom).eval (σ x) = 0 := by
    intro σ
    have h0 : ((minpoly k x).map (algebraMap k (AlgebraicClosure k))).eval (σ x) = 0 := by
      rw [eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [hfac, eval_mul] at h0
    exact mul_eq_zero.mp h0
  -- the root sets are `H`-stable
  have hinv : ∀ q : E[X], ∀ σ : F →ₐ[k] AlgebraicClosure k, (q.map τ.toRingHom).eval (σ x) = 0 →
      ∀ p ∈ H, (q.map τ.toRingHom).eval ((p σ) x) = 0 := by
    intro q σ hσ p hp
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hp
    have hfix : (g'.toAlgHom.toRingHom).comp τ.toRingHom = τ.toRingHom := by
      have := (MulAction.mem_stabilizer_iff.mp hg')
      exact congrArg AlgHom.toRingHom this
    have h3 : ((q.map τ.toRingHom).map g'.toAlgHom.toRingHom).eval
        (g'.toAlgHom.toRingHom (σ x)) = 0 := by
      rw [eval_map, eval₂_at_apply, hσ, map_zero]
    rw [Polynomial.map_map, hfix] at h3
    exact h3
  -- a factor with one conjugate root has all `N` of them
  have hcount : ∀ q : E[X], q.Monic →
      (∃ σ : F →ₐ[k] AlgebraicClosure k, (q.map τ.toRingHom).eval (σ x) = 0) →
      finrank k F ≤ q.natDegree := by
    rintro q hq ⟨σ₀, hσ₀⟩
    have hall : ∀ σ : F →ₐ[k] AlgebraicClosure k, (q.map τ.toRingHom).eval (σ x) = 0 := by
      intro σ
      obtain ⟨p, hp, hpσ⟩ := htrans σ₀ σ
      rw [← hpσ]
      exact hinv q σ₀ hσ₀ p hp
    have hq0 : q.map τ.toRingHom ≠ 0 := (hq.map _).ne_zero
    calc finrank k F = (Finset.univ : Finset (F →ₐ[k] AlgebraicClosure k)).card := by
          rw [Finset.card_univ, card_emb]
      _ ≤ (q.map τ.toRingHom).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun σ => σ x) (fun σ _ => ?_)
            (fun σ _ σ' _ h => hinj h)
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0]
          exact hall σ
      _ ≤ (q.map τ.toRingHom).roots.card := Multiset.toFinset_card_le _
      _ ≤ (q.map τ.toRingHom).natDegree := card_roots' _
      _ = q.natDegree := natDegree_map _
  have hdeg : f.natDegree + g.natDegree = finrank k F := by
    rw [← natDegree_mul hf.ne_zero hg.ne_zero, hfg, natDegree_map, hdegμ]
  obtain ⟨σ₀⟩ : Nonempty (F →ₐ[k] AlgebraicClosure k) := ⟨IsAlgClosed.lift⟩
  rcases hroot σ₀ with h | h
  · have := hcount f hf ⟨σ₀, h⟩
    right; omega
  · have := hcount g hg ⟨σ₀, h⟩
    left; omega

end Galois

end Castelnuovo.ConstField
