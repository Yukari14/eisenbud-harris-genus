import Mathlib

/-!
# Orders at a rational point and the product bound `dim UV ≥ dim U + dim V − 1`

Source: `linear_ranges.tex`, Section 1, after (cd): "Over an algebraically closed field the same
lower bound without the cap holds for products in a function field, by taking bases with
distinct orders at a smooth point." The bound is also used in Lemma `mix` (Section 3) and in
the proof of Lemma `terminal` (Section 7).

We axiomatize the order function `ord` of a rational place of `F / k` (a discrete valuation,
trivial on `k`, with residue field `k`): multiplicativity, the ultrametric inequality, and
*rationality* — two elements of the same order agree to first order up to a constant. For a
finite-dimensional subspace `U`, the set `O(U)` of orders of its nonzero elements then has
exactly `dim U` elements, and `O(U) + O(V) ⊆ O(UV)`, so Cauchy–Davenport in `ℤ` gives the bound.
-/

namespace Castelnuovo

open Module Submodule

/-- The order function of a rational place of `F / k`. -/
structure RationalOrder (k F : Type*) [Field k] [Field F] [Algebra k F] where
  ord : F → ℤ
  ord_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  ord_add : ∀ x y : F, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_const : ∀ c : k, c ≠ 0 → ord (algebraMap k F c) = 0
  rational : ∀ x y : F, x ≠ 0 → y ≠ 0 → ord x = ord y →
    ∃ c : k, x - c • y = 0 ∨ ord x < ord (x - c • y)

namespace RationalOrder

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (v : RationalOrder k F)

theorem ord_smul {c : k} (hc : c ≠ 0) {x : F} (hx : x ≠ 0) : v.ord (c • x) = v.ord x := by
  rw [Algebra.smul_def, v.ord_mul _ _ (by simpa using hc) hx, v.ord_const c hc, zero_add]

theorem ord_neg {x : F} (hx : x ≠ 0) : v.ord (-x) = v.ord x := by
  have := v.ord_smul (c := (-1 : k)) (by norm_num) hx
  simpa using this

/-- Strict triangle inequality. -/
theorem add_of_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : v.ord x < v.ord y) :
    x + y ≠ 0 ∧ v.ord (x + y) = v.ord x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have : y = -x := by linear_combination h0
    rw [this, v.ord_neg hx] at h
    exact lt_irrefl _ h
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hny : -y ≠ 0 := neg_ne_zero.2 hy
    have := v.ord_add (x + y) (-y) hxy hny (by simpa using hx)
    rw [show x + y + -y = x by ring, v.ord_neg hy] at this
    have := lt_min hlt h
    omega
  · have := v.ord_add x y hx hy hxy
    rwa [min_eq_left h.le] at this

/-- A sum of nonzero elements with pairwise distinct orders is nonzero; its order is the least. -/
theorem sum_ne_zero {ι : Type*} [DecidableEq ι] (g : ι → F) :
    ∀ s : Finset ι, s.Nonempty → (∀ i ∈ s, g i ≠ 0) → Set.InjOn (fun i => v.ord (g i)) s →
      (∑ i ∈ s, g i) ≠ 0 ∧
        ∃ i ∈ s, v.ord (∑ i ∈ s, g i) = v.ord (g i) ∧ ∀ j ∈ s, v.ord (g i) ≤ v.ord (g j) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a s has ih =>
    intro _ hg hinj
    rw [Finset.sum_insert has]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_empty, add_zero, Finset.mem_insert, Finset.notMem_empty, or_false,
        forall_eq, exists_eq_left, le_refl, and_true]
      exact hg a (Finset.mem_insert_self a _)
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hinj' : Set.InjOn (fun i => v.ord (g i)) s :=
      hinj.mono (by simp [Set.subset_def]; tauto)
    obtain ⟨hS, i, his, hSi, hmin⟩ := ih hs hg' hinj'
    have hga := hg a (Finset.mem_insert_self a _)
    have hne : v.ord (g a) ≠ v.ord (g i) := by
      intro h
      have := hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem his) h
      exact has (this ▸ his)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have ⟨h0, hord⟩ := v.add_of_lt hga hS (by rw [hSi]; exact hlt)
      refine ⟨h0, a, Finset.mem_insert_self a s, hord, ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_rfl
      · exact hlt.le.trans (hmin j hj)
    · have ⟨h0, hord⟩ := v.add_of_lt hS hga (by rw [hSi]; exact hlt)
      rw [add_comm] at h0 hord
      refine ⟨h0, i, Finset.mem_insert_of_mem his, by rw [hord, hSi], ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hlt.le
      · exact hmin j hj

/-- Elements with pairwise distinct orders are linearly independent. -/
theorem linearIndependent_of_injOn {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → F)
    (hg : ∀ i, g i ≠ 0) (hinj : Function.Injective fun i => v.ord (g i)) :
    LinearIndependent k g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  set s : Finset ι := Finset.univ.filter fun i => c i ≠ 0 with hs_def
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [s, hi]⟩
  have hsum : ∑ i ∈ s, c i • g i = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hg' : ∀ i ∈ s, c i • g i ≠ 0 := fun i hi =>
    smul_ne_zero (by simpa [s] using hi) (hg i)
  have hinj' : Set.InjOn (fun i => v.ord (c i • g i)) s := by
    intro i hi j hj h
    simp only at h
    rw [v.ord_smul (by simpa [s] using hi) (hg i), v.ord_smul (by simpa [s] using hj) (hg j)] at h
    exact hinj h
  exact (v.sum_ne_zero (fun i => c i • g i) s hs hg' hinj').1 hsum

/-- The set of orders of the nonzero elements of `U`. -/
def orders (U : Submodule k F) : Set ℤ := v.ord '' {x | x ∈ U ∧ x ≠ 0}

theorem ord_mem_orders {U : Submodule k F} {x : F} (hx : x ∈ U) (hx0 : x ≠ 0) :
    v.ord x ∈ v.orders U := ⟨x, ⟨hx, hx0⟩, rfl⟩

/-- Any finite set of orders of `U` has at most `dim U` elements. -/
theorem card_le_finrank_of_subset {U : Submodule k F} [FiniteDimensional k U] (T : Finset ℤ)
    (hT : (T : Set ℤ) ⊆ v.orders U) : T.card ≤ finrank k U := by
  classical
  have hrep : ∀ t : T, ∃ x : U, (x : F) ≠ 0 ∧ v.ord x = t := by
    intro t
    obtain ⟨x, ⟨hxU, hx0⟩, hx⟩ := hT t.2
    exact ⟨⟨x, hxU⟩, hx0, hx⟩
  choose g hg0 hgo using hrep
  have hli : LinearIndependent k (fun t => ((g t : U) : F)) := by
    refine v.linearIndependent_of_injOn _ hg0 ?_
    intro a b h
    simp only [hgo] at h
    exact Subtype.ext h
  have hli' : LinearIndependent k g := LinearIndependent.of_comp U.subtype hli
  simpa using hli'.fintype_card_le_finrank

theorem orders_finite (U : Submodule k F) [FiniteDimensional k U] : (v.orders U).Finite := by
  by_contra hinf
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank k U + 1)
  have := v.card_le_finrank_of_subset T hT
  omega

/-- `|O(U)| ≤ dim U`. -/
theorem ncard_orders_le (U : Submodule k F) [FiniteDimensional k U] :
    (v.orders U).ncard ≤ finrank k U := by
  have hfin := v.orders_finite U
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact v.card_le_finrank_of_subset _ (by simp)

/-- The subspace of `U` of elements of order greater than `n` (together with `0`). -/
def above (U : Submodule k F) (n : ℤ) : Submodule k F where
  carrier := {x | x ∈ U ∧ (x ≠ 0 → n < v.ord x)}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun h0 => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp only [zero_add] at h0 ⊢; exact hy' h0
    by_cases hy0 : y = 0
    · subst hy0; simp only [add_zero] at h0 ⊢; exact hx' h0
    exact lt_of_lt_of_le (lt_min (hx' hx0) (hy' hy0)) (v.ord_add x y hx0 hy0 h0)
  zero_mem' := ⟨zero_mem _, fun h => absurd rfl h⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨smul_mem _ c hx, fun h0 => ?_⟩
    have hc : c ≠ 0 := by rintro rfl; simp at h0
    have hx0 : x ≠ 0 := by rintro rfl; simp at h0
    show n < v.ord (c • x)
    rw [v.ord_smul hc hx0]; exact hx' hx0

/-- `dim U ≤ |O(U)|`: by rationality, each order is attained by a one-dimensional step. -/
theorem finrank_le_ncard_orders :
    ∀ (d : ℕ) (U : Submodule k F) [FiniteDimensional k U], finrank k U = d →
      finrank k U ≤ (v.orders U).ncard := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U _ hd
    rcases Nat.eq_zero_or_pos (finrank k U) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    -- a nonzero element and the least order `m`
    have hne : (v.orders U).Nonempty := by
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (Submodule.one_le_finrank_iff.1 hpos)
      exact ⟨_, v.ord_mem_orders hxU hx0⟩
    have hfin := v.orders_finite U
    set m := hfin.toFinset.min' (by simpa using hne) with hm
    have hmO : m ∈ v.orders U := by
      have := hfin.toFinset.min'_mem (by simpa using hne)
      simpa [← hm] using this
    have hmle : ∀ x ∈ U, x ≠ 0 → m ≤ v.ord x := fun x hx hx0 =>
      hfin.toFinset.min'_le _ (by simpa using v.ord_mem_orders hx hx0)
    obtain ⟨u₀, ⟨hu₀U, hu₀0⟩, hu₀m⟩ := hmO
    set U' := v.above U m
    have hU'U : U' ≤ U := fun x hx => hx.1
    haveI : FiniteDimensional k U' := Submodule.finiteDimensional_of_le hU'U
    -- `U ⊆ U' + k u₀`
    have hcover : U ≤ U' ⊔ (k ∙ u₀) := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact zero_mem _
      rcases (hmle x hx hx0).lt_or_eq with hlt | heq
      · exact Submodule.mem_sup_left ⟨hx, fun _ => hlt⟩
      · obtain ⟨c, hc⟩ := v.rational x u₀ hx0 hu₀0 (by rw [hu₀m, heq])
        have hmem : x - c • u₀ ∈ U' := by
          refine ⟨sub_mem hx (smul_mem _ c hu₀U), fun h => ?_⟩
          rcases hc with hc | hc
          · exact absurd hc h
          · rw [heq]; exact hc
        have : x = (x - c • u₀) + c • u₀ := by abel
        rw [this]
        exact add_mem (Submodule.mem_sup_left hmem)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u₀)))
    have hdim1 : finrank k U ≤ finrank k U' + 1 := by
      have h1 := Submodule.finrank_mono hcover
      have h2 := Submodule.finrank_add_le_finrank_add_finrank U' (k ∙ u₀)
      rw [finrank_span_singleton hu₀0] at h2
      omega
    -- `U'` is strictly smaller
    have hlt : U' < U := by
      refine lt_of_le_of_ne hU'U fun hEq => ?_
      have : u₀ ∈ U' := hEq ▸ hu₀U
      have := this.2 hu₀0
      rw [hu₀m] at this
      exact lt_irrefl _ this
    have hdlt : finrank k U' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hIH := ih _ hdlt U' rfl
    -- `O(U') ⊆ O(U) \ {m}`
    have hsub : v.orders U' ⊆ v.orders U \ {m} := by
      rintro _ ⟨x, ⟨hxU', hx0⟩, rfl⟩
      refine ⟨⟨x, ⟨hxU'.1, hx0⟩, rfl⟩, fun h => ?_⟩
      have := hxU'.2 hx0
      rw [Set.mem_singleton_iff.1 h] at this
      exact lt_irrefl _ this
    have hcard := Set.ncard_le_ncard hsub (hfin.diff)
    rw [Set.ncard_diff_singleton_of_mem (hu₀m ▸ v.ord_mem_orders hu₀U hu₀0)] at hcard
    have hpos' : 1 ≤ (v.orders U).ncard :=
      Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 ((Set.ncard_pos hfin).2 hne))
    omega

/-- **The order set has exactly `dim U` elements.** -/
theorem ncard_orders (U : Submodule k F) [FiniteDimensional k U] :
    (v.orders U).ncard = finrank k U :=
  le_antisymm (v.ncard_orders_le U) (v.finrank_le_ncard_orders _ U rfl)

include v in
open scoped Pointwise in
/-- **Product bound.** For nonzero finite-dimensional `U, V`,
`dim UV ≥ dim U + dim V − 1`. -/
theorem finrank_mul_ge (U V : Submodule k F) [FiniteDimensional k U] [FiniteDimensional k V]
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    finrank k U + finrank k V - 1 ≤ finrank k (U * V : Submodule k F) := by
  classical
  have : FiniteDimensional k (U * V : Submodule k F) := by
    have hfU : U.FG := Module.Finite.iff_fg.1 inferInstance
    have hfV : V.FG := Module.Finite.iff_fg.1 inferInstance
    exact Module.Finite.iff_fg.2 (hfU.mul hfV)
  have fU := v.orders_finite U
  have fV := v.orders_finite V
  have fUV := v.orders_finite (U * V)
  have hneU : fU.toFinset.Nonempty := by
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact ⟨_, by simpa using v.ord_mem_orders hxU hx0⟩
  have hneV : fV.toFinset.Nonempty := by
    obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    exact ⟨_, by simpa using v.ord_mem_orders hxV hx0⟩
  have hsum : fU.toFinset + fV.toFinset ⊆ fUV.toFinset := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hz
    simp only [Set.Finite.mem_toFinset] at ha hb ⊢
    obtain ⟨x, ⟨hxU, hx0⟩, rfl⟩ := ha
    obtain ⟨y, ⟨hyV, hy0⟩, rfl⟩ := hb
    exact ⟨x * y, ⟨mul_mem_mul hxU hyV, mul_ne_zero hx0 hy0⟩, v.ord_mul x y hx0 hy0⟩
  have hCD := cauchy_davenport_add_of_linearOrder_isCancelAdd hneU hneV
  have h1 := Finset.card_le_card hsum
  rw [← Set.ncard_eq_toFinset_card _ fU, ← Set.ncard_eq_toFinset_card _ fV,
    v.ncard_orders U, v.ncard_orders V] at hCD
  rw [← Set.ncard_eq_toFinset_card _ fUV] at h1
  have h2 := v.ncard_orders_le (U * V)
  omega

end RationalOrder

end Castelnuovo
