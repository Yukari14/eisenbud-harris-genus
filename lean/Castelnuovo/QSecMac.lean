import Mathlib

/-!
# An elementary Macaulay-type bound, in dual form

If `A` is a standard graded algebra with `dim A₂ = e`, then `dim A₃ ≤ (e² + 2e)/3`.
Here `Q` plays the role of `A₂` (via the multiplication `μ`) and `Φ` that of `A₃^∨`.

The proof fixes a basis `x` of `V`, orders monomials by the lexicographic order of their
exponent vectors, and selects "standard" quadratic monomials `T2` (those whose image under
`μ` is not in the span of the images of larger monomials) and "standard" cubic monomials
`T3` (all of whose quadratic divisors are standard).  Then `|T2| ≤ dim Q` by triangularity,
`dim Φ ≤ |T3|` by a downward induction, and `3|T3| ≤ |T2|² + 2|T2|` by double counting.
-/

namespace Castelnuovo.Q.Sec
open Module

/-- Small identities between explicit multisets, proved by comparing counts. -/
macro "mset_eq" : tactic =>
  `(tactic| ((refine Multiset.ext' fun y => ?_) <;>
    (simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Multiset.count_add]) <;>
    split_ifs <;> omega))

/-- Small inclusions between explicit multisets, proved by comparing counts. -/
macro "mset_le" : tactic =>
  `(tactic| ((refine Multiset.le_iff_count.2 fun y => ?_) <;>
    (simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Multiset.count_add]) <;>
    split_ifs <;> omega))

section Multisets
variable {α : Type*}

theorem pair_eq {a b c d : α} (h : ({a, b} : Multiset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hc : c ∈ ({a, b} : Multiset α) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj]
      using h
  · right
    rw [Multiset.pair_comm] at h
    simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at h
    exact ⟨h, rfl⟩

theorem triple_eq {β : Type*} {g : α → α → α → β} (h1 : ∀ a b c, g a b c = g b a c)
    (h2 : ∀ a b c, g a b c = g a c b) {a b c a' b' c' : α}
    (h : ({a, b, c} : Multiset α) = {a', b', c'}) : g a b c = g a' b' c' := by
  classical
  have key : ∀ a b c b' c', ({b, c} : Multiset α) = {b', c'} → g a b c = g a b' c' := by
    intro a b c b' c' h
    rcases pair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact h2 _ _ _
  have ha : a' ∈ ({a, b, c} : Multiset α) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · apply key
    have h' : a' ::ₘ ({b, c} : Multiset α) = a' ::ₘ {b', c'} := h
    exact (Multiset.cons_inj_right _).1 h'
  · rw [h1]
    apply key
    have h' : a' ::ₘ ({a, c} : Multiset α) = a' ::ₘ {b', c'} := by
      rw [show (a' ::ₘ {a, c} : Multiset α) = {a, a', c} by mset_eq]; exact h
    exact (Multiset.cons_inj_right _).1 h'
  · rw [h2, h1]
    apply key
    have h' : a' ::ₘ ({a, b} : Multiset α) = a' ::ₘ {b', c'} := by
      rw [show (a' ::ₘ {a, b} : Multiset α) = {a, b, a'} by mset_eq]; exact h
    exact (Multiset.cons_inj_right _).1 h'

/-- A symmetric function of two variables descends to multisets of cardinality two. -/
theorem exists_sym2 {β : Type*} [Zero β] (g : α → α → β) (hg : ∀ a b, g a b = g b a) :
    ∃ v : Multiset α → β, ∀ a b, v {a, b} = g a b := by
  classical
  refine ⟨fun q => if h : ∃ p : α × α, q = {p.1, p.2} then g h.choose.1 h.choose.2 else 0,
    fun a b => ?_⟩
  have hex : ∃ p : α × α, ({a, b} : Multiset α) = {p.1, p.2} := ⟨(a, b), rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hs := hex.choose_spec
  generalize hex.choose = p at hs ⊢
  rcases pair_eq hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
  · rw [← h1, ← h2, hg]

/-- A symmetric function of three variables descends to multisets of cardinality three. -/
theorem exists_sym3 {β : Type*} [Zero β] (g : α → α → α → β)
    (h1 : ∀ a b c, g a b c = g b a c) (h2 : ∀ a b c, g a b c = g a c b) :
    ∃ w : Multiset α → β, ∀ a b c, w {a, b, c} = g a b c := by
  classical
  refine ⟨fun m => if h : ∃ p : α × α × α, m = {p.1, p.2.1, p.2.2} then
    g h.choose.1 h.choose.2.1 h.choose.2.2 else 0, fun a b c => ?_⟩
  have hex : ∃ p : α × α × α, ({a, b, c} : Multiset α) = {p.1, p.2.1, p.2.2} :=
    ⟨(a, b, c), rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hs := hex.choose_spec
  generalize hex.choose = p at hs ⊢
  exact (triple_eq h1 h2 hs).symm

theorem union_eq_of_le [DecidableEq α] {q q' m : Multiset α} (hq : Multiset.card q = 2)
    (hq' : Multiset.card q' = 2) (hm : Multiset.card m = 3) (hne : q ≠ q') (h1 : q ≤ m)
    (h2 : q' ≤ m) : q ∪ q' = m := by
  apply Multiset.eq_of_le_of_card_le (Multiset.union_le h1 h2)
  rw [hm]
  have hlt : q < q ∪ q' := by
    refine lt_of_le_of_ne (Multiset.le_union_left) fun h => hne ?_
    have hle : q' ≤ q := by
      calc q' ≤ q ∪ q' := Multiset.le_union_right
        _ = q := h.symm
    exact (Multiset.eq_of_le_of_card_le hle (by rw [hq, hq'])).symm
  have := Multiset.card_lt_card hlt
  omega

theorem form3 {m : Multiset α} (hm : Multiset.card m = 3) :
    (∃ a, m = {a, a, a}) ∨ (∃ a b, a ≠ b ∧ m = {a, a, b}) ∨
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ m = {a, b, c}) := by
  classical
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hm
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (Or.inl ⟨a, c, hac, rfl⟩)
  · by_cases hac : a = c
    · subst hac
      exact Or.inr (Or.inl ⟨a, b, hab, by mset_eq⟩)
    · by_cases hbc : b = c
      · subst hbc
        exact Or.inr (Or.inl ⟨b, a, Ne.symm hab, by mset_eq⟩)
      · exact Or.inr (Or.inr ⟨a, b, c, hab, hac, hbc, rfl⟩)

/-- Ordered pairs of distinct standard quadrics dividing `m`. -/
def pairsIn [DecidableEq α] (T2 : Finset (Multiset α)) (m : Multiset α) :
    Finset (Multiset α × Multiset α) :=
  (T2 ×ˢ T2).filter (fun p => p.1 ≠ p.2 ∧ p.1 ≤ m ∧ p.2 ≤ m)

/-- Weighted count of the ways of writing `m = q + {c}` with `c ∈ q ∈ T2`. -/
def gSum [DecidableEq α] (T2 : Finset (Multiset α)) (m : Multiset α) : ℕ :=
  ∑ q ∈ T2, ∑ c ∈ q.toFinset, if q + {c} = m then 3 / q.toFinset.card else 0

theorem gSum_ge [DecidableEq α] {T2 : Finset (Multiset α)} {q m : Multiset α} {c : α}
    (hq : q ∈ T2) (hc : c ∈ q) (h : q + {c} = m) : 3 / q.toFinset.card ≤ gSum T2 m := by
  unfold gSum
  calc 3 / q.toFinset.card
      = (if q + {c} = m then 3 / q.toFinset.card else 0) := by rw [ite_eq_left h]
    _ ≤ ∑ c ∈ q.toFinset, (if q + {c} = m then 3 / q.toFinset.card else 0) :=
        Finset.single_le_sum (f := fun c => if q + {c} = m then 3 / q.toFinset.card else 0)
          (fun _ _ => Nat.zero_le _) (Multiset.mem_toFinset.2 hc)
    _ ≤ _ := Finset.single_le_sum
          (f := fun q => ∑ c ∈ q.toFinset, if q + {c} = m then 3 / q.toFinset.card else 0)
          (fun _ _ => Nat.zero_le _) hq

theorem comb (T2 T3 : Finset (Multiset α))
    (h2 : ∀ q ∈ T2, Multiset.card q = 2) (h3 : ∀ m ∈ T3, Multiset.card m = 3)
    (hT : ∀ m ∈ T3, ∀ q ≤ m, Multiset.card q = 2 → q ∈ T2) :
    3 * T3.card ≤ T2.card ^ 2 + 2 * T2.card := by
  classical
  have hA : ∑ m ∈ T3, (pairsIn T2 m).card ≤ T2.card * T2.card - T2.card := by
    rw [← Finset.card_biUnion]
    · rw [← Finset.offDiag_card]
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_biUnion, pairsIn, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨m, -, ⟨hp1, hp2⟩, hne, -, -⟩ := hp
      exact Finset.mem_offDiag.2 ⟨hp1, hp2, hne⟩
    · intro m hm m' hm' hmm'
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      simp only [pairsIn, Finset.mem_filter, Finset.mem_product] at hp hp'
      apply hmm'
      rw [← union_eq_of_le (h2 _ hp.1.1) (h2 _ hp.1.2) (h3 _ hm) hp.2.1 hp.2.2.1 hp.2.2.2,
        union_eq_of_le (h2 _ hp.1.1) (h2 _ hp.1.2) (h3 _ hm') hp.2.1 hp'.2.2.1 hp'.2.2.2]
  have hB : ∑ m ∈ T3, gSum T2 m ≤ 3 * T2.card := by
    unfold gSum
    rw [Finset.sum_comm]
    calc ∑ q ∈ T2, ∑ m ∈ T3, ∑ c ∈ q.toFinset,
          (if q + {c} = m then 3 / q.toFinset.card else 0)
        = ∑ q ∈ T2, ∑ c ∈ q.toFinset, ∑ m ∈ T3,
          (if q + {c} = m then 3 / q.toFinset.card else 0) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ ≤ ∑ q ∈ T2, ∑ c ∈ q.toFinset, 3 / q.toFinset.card := by
          gcongr with q hq c hc
          rw [Finset.sum_ite_eq]
          split_ifs <;> simp
      _ ≤ ∑ q ∈ T2, 3 := by
          gcongr with q hq
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_div_le 3 _
      _ = 3 * T2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hC : ∀ m ∈ T3, 3 ≤ (pairsIn T2 m).card + gSum T2 m := by
    intro m hm
    have hT' := hT m hm
    rcases form3 (h3 m hm) with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, c, hab, hac, hbc, rfl⟩
    · have hq : ({a, a} : Multiset α) ∈ T2 := hT' _ (by mset_le) (by simp)
      have := gSum_ge (m := {a, a, a}) (c := a) hq (by simp) (by mset_eq)
      have hw : 3 / ({a, a} : Multiset α).toFinset.card = 3 := by simp
      omega
    · have hq1 : ({a, a} : Multiset α) ∈ T2 := hT' _ (by mset_le) (by simp)
      have hq2 : ({a, b} : Multiset α) ∈ T2 := hT' _ (by mset_le) (by simp)
      have hg := gSum_ge (m := {a, a, b}) (c := a) hq2 (by simp) (by mset_eq)
      have hw : 3 / ({a, b} : Multiset α).toFinset.card = 1 := by
        simp [Finset.card_pair hab]
      have hne : ({a, a} : Multiset α) ≠ {a, b} := fun h => by
        rcases pair_eq h with h' | h' <;> exact hab (by tauto)
      have hS : 2 ≤ (pairsIn T2 {a, a, b}).card := by
        have : ({(({a, a} : Multiset α), ({a, b} : Multiset α)),
            (({a, b} : Multiset α), ({a, a} : Multiset α))} :
              Finset (Multiset α × Multiset α)) ⊆ pairsIn T2 {a, a, b} := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pairsIn, Finset.mem_filter, Finset.mem_product]
          rcases hp with rfl | rfl
          · exact ⟨⟨hq1, hq2⟩, hne, by mset_le, by mset_le⟩
          · exact ⟨⟨hq2, hq1⟩, Ne.symm hne, by mset_le, by mset_le⟩
        refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
        rw [Finset.card_pair]
        intro h
        exact hne (Prod.ext_iff.1 h).1
      omega
    · have hq1 : ({a, b} : Multiset α) ∈ T2 := hT' _ (by mset_le) (by simp)
      have hq2 : ({a, c} : Multiset α) ∈ T2 := hT' _ (by mset_le) (by simp)
      have hq3 : ({b, c} : Multiset α) ∈ T2 := hT' _ (by mset_le) (by simp)
      have n12 : ({a, b} : Multiset α) ≠ {a, c} := fun h => by
        rcases pair_eq h with h' | h' <;> tauto
      have n13 : ({a, b} : Multiset α) ≠ {b, c} := fun h => by
        rcases pair_eq h with h' | h' <;> tauto
      have n23 : ({a, c} : Multiset α) ≠ {b, c} := fun h => by
        rcases pair_eq h with h' | h' <;> tauto
      have hS : 3 ≤ (pairsIn T2 {a, b, c}).card := by
        have : ({(({a, b} : Multiset α), ({a, c} : Multiset α)),
            (({a, c} : Multiset α), ({b, c} : Multiset α)),
            (({b, c} : Multiset α), ({a, b} : Multiset α))} :
              Finset (Multiset α × Multiset α)) ⊆ pairsIn T2 {a, b, c} := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pairsIn, Finset.mem_filter, Finset.mem_product]
          rcases hp with rfl | rfl | rfl
          · exact ⟨⟨hq1, hq2⟩, n12, by mset_le, by mset_le⟩
          · exact ⟨⟨hq2, hq3⟩, n23, by mset_le, by mset_le⟩
          · exact ⟨⟨hq3, hq1⟩, Ne.symm n13, by mset_le, by mset_le⟩
        refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩).symm)
          (Finset.card_le_card this)
        · intro h; exact n12 (Prod.ext_iff.1 h).1
        · intro h; exact n13 (Prod.ext_iff.1 h).1
        · intro h; exact n23 (Prod.ext_iff.1 h).1
      omega
  calc 3 * T3.card = ∑ m ∈ T3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ T3, ((pairsIn T2 m).card + gSum T2 m) := Finset.sum_le_sum hC
    _ = ∑ m ∈ T3, (pairsIn T2 m).card + ∑ m ∈ T3, gSum T2 m := Finset.sum_add_distrib
    _ ≤ (T2.card * T2.card - T2.card) + 3 * T2.card := add_le_add hA hB
    _ ≤ T2.card ^ 2 + 2 * T2.card := by
        have := Nat.le_mul_self T2.card
        rw [sq]; omega

end Multisets

/-- Triangularity: vectors not in the span of the vectors with larger key are independent. -/
theorem card_le_finrank_of_triangular {K Q ι β : Type*} [Field K] [AddCommGroup Q]
    [Module K Q] [FiniteDimensional K Q] [LinearOrder β] (key : ι → β) (v : ι → Q)
    (T : Finset ι) (hinj : ∀ i ∈ T, ∀ j ∈ T, key i = key j → i = j)
    (hT : ∀ i ∈ T, v i ∉ Submodule.span K (v '' {j | j ∈ T ∧ key i < key j})) :
    T.card ≤ finrank K Q := by
  classical
  have hli : LinearIndependent K (fun i : T => v i) := by
    rw [linearIndependent_iff']
    intro s g hs
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨i, hi, hgi⟩ := hne
    have hne' : (s.filter (fun i => g i ≠ 0)).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ (fun i : T => key i) hne'
    rw [Finset.mem_filter] at hi0
    apply hT i0 i0.property
    have hsplit := Finset.add_sum_erase s (fun i => g i • v i) hi0.1
    rw [hs] at hsplit
    have hv : v i0 = (g i0)⁻¹ • -(∑ i ∈ s.erase i0, g i • v i) := by
      rw [eq_inv_smul_iff₀ hi0.2, eq_neg_iff_add_eq_zero]
      exact hsplit
    rw [hv]
    refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_))
    by_cases hgj : g j = 0
    · rw [hgj, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ⟨j.property, ?_⟩, rfl⟩)
      have hle := hmin j (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hj, hgj⟩)
      refine lt_of_le_of_ne hle fun heq => ?_
      exact Finset.ne_of_mem_erase hj (Subtype.ext (hinj _ j.property _ i0.property heq.symm))
  have := hli.fintype_card_le_finrank
  simpa using this

/-- An injective key for multisets over `Fin n`, strictly compatible with addition. -/
theorem exists_key (n : ℕ) : ∃ key : Multiset (Fin n) → Lex (Fin n → ℕ),
    Function.Injective key ∧ ∀ m m' d, key m < key m' → key (m + d) < key (m' + d) := by
  refine ⟨fun m => toLex (fun a => m.count a), fun m m' h => ?_, fun m m' d h => ?_⟩
  · exact Multiset.ext' fun a => congrFun (toLex_inj.1 h) a
  · have e : ∀ m : Multiset (Fin n), toLex (fun a => (m + d).count a) =
        toLex (fun a => m.count a) + toLex (fun a => d.count a) := by
      intro m; simp only [Multiset.count_add]; rfl
    simp only [e]
    exact add_lt_add_of_lt_of_le h le_rfl

theorem exists_I (n k : ℕ) : ∃ I : Finset (Multiset (Fin n)),
    ∀ m, m ∈ I ↔ Multiset.card m = k := by
  classical
  refine ⟨(Finset.univ : Finset (Sym (Fin n) k)).image (fun s : Sym (Fin n) k => s.val),
    fun m => ?_⟩
  constructor
  · intro h
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h
    exact s.property
  · intro h
    exact Finset.mem_image.2 ⟨Sym.mk m h, Finset.mem_univ _, rfl⟩

theorem macaulay {K V Q : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (μ : V →ₗ[K] V →ₗ[K] Q) (hμ : ∀ x y, μ x y = μ y x)
    (Φ : Submodule K (V →ₗ[K] V →ₗ[K] V →ₗ[K] K))
    (hsym : ∀ φ ∈ Φ, ∀ x y z, φ x y z = φ y x z ∧ φ x y z = φ x z y)
    (hfac : ∀ φ ∈ Φ, ∀ z, ∃ ψ : Q →ₗ[K] K, ∀ x y, φ x y z = ψ (μ x y)) :
    3 * finrank K Φ ≤ finrank K Q ^ 2 + 2 * finrank K Q := by
  classical
  set n := finrank K V
  let x : Basis (Fin n) K V := Module.finBasis K V
  obtain ⟨key, key_inj, key_lt⟩ := exists_key n
  obtain ⟨I2, mem_I2⟩ := exists_I n 2
  obtain ⟨I3, mem_I3⟩ := exists_I n 3
  obtain ⟨v, v_spec⟩ := exists_sym2 (fun a b => μ (x a) (x b)) (fun a b => hμ _ _)
  -- evaluation of `φ ∈ Φ` on basis triples, as linear functionals on `Φ`
  let g : Fin n → Fin n → Fin n → (Φ →ₗ[K] K) := fun a b c =>
    { toFun := fun φ => (φ : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x a) (x b) (x c)
      map_add' := fun φ ψ => by simp
      map_smul' := fun t φ => by simp }
  obtain ⟨w, w_spec⟩ := exists_sym3 g
    (fun a b c => LinearMap.ext fun φ => (hsym φ φ.property _ _ _).1)
    (fun a b c => LinearMap.ext fun φ => (hsym φ φ.property _ _ _).2)
  -- standard quadrics and cubics
  let T2 : Finset (Multiset (Fin n)) := I2.filter fun q =>
    v q ∉ Submodule.span K (v '' {q' | Multiset.card q' = 2 ∧ key q < key q'})
  have hT2 : T2.card ≤ finrank K Q := by
    refine card_le_finrank_of_triangular key v T2 (fun i _ j _ h => key_inj h) ?_
    intro i hi hmem
    refine (Finset.mem_filter.1 hi).2 (Submodule.span_mono ?_ hmem)
    refine Set.image_mono fun j hj => ⟨(mem_I2 j).1 (Finset.mem_filter.1 hj.1).1, hj.2⟩
  let T3 : Finset (Multiset (Fin n)) := I3.filter fun m =>
    ∀ q ≤ m, Multiset.card q = 2 → q ∈ T2
  have hcomb := comb T2 T3 (fun q hq => (mem_I2 q).1 (Finset.mem_filter.1 hq).1)
    (fun m hm => (mem_I3 m).1 (Finset.mem_filter.1 hm).1) (fun m hm => (Finset.mem_filter.1 hm).2)
  -- the restriction map `Φ → K^{T3}` is injective
  let F : Φ →ₗ[K] (T3 → K) := LinearMap.pi fun m => w m
  let N : Multiset (Fin n) → ℕ := fun m => (I3.filter fun m' => key m < key m').card
  have hNlt : ∀ m m', m' ∈ I3 → key m < key m' → N m' < N m := by
    intro m m' hm' hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m', Finset.mem_filter.2 ⟨hm', hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hlt.trans hy.2⟩
  have hinj : Function.Injective F := by
    intro φ φ' hFF
    have hvan : ∀ m ∈ T3, w m φ = w m φ' := fun m hm => congrFun hFF ⟨m, hm⟩
    have main : ∀ k, ∀ m, N m = k → m ∈ I3 → ∀ a b c, m = {a, b, c} →
        (φ : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x a) (x b) (x c) =
          (φ' : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x a) (x b) (x c) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
      intro m hk hm a b c hmabc
      by_cases hT3 : m ∈ T3
      · have := hvan m hT3
        rw [hmabc, w_spec] at this
        exact this
      · have hnot : ¬ ∀ q ≤ m, Multiset.card q = 2 → q ∈ T2 :=
          fun h => hT3 (Finset.mem_filter.2 ⟨hm, h⟩)
        simp only [not_forall] at hnot
        obtain ⟨q, hqm, hq2, hqT⟩ := hnot
        have hqv : v q ∈ Submodule.span K (v '' {q' | Multiset.card q' = 2 ∧ key q < key q'}) := by
          by_contra hc
          exact hqT (Finset.mem_filter.2 ⟨(mem_I2 q).2 hq2, hc⟩)
        have hcard : Multiset.card (m - q) = 1 := by
          rw [Multiset.card_sub hqm, (mem_I3 m).1 hm, hq2]
        obtain ⟨d, hd⟩ := Multiset.card_eq_one.1 hcard
        have hmq : m = q + {d} := by rw [← hd, add_tsub_cancel_of_le hqm]
        obtain ⟨a', b', rfl⟩ := Multiset.card_eq_two.1 hq2
        have hm' : ({a, b, c} : Multiset (Fin n)) = {a', b', d} := by
          rw [← hmabc, hmq]; mset_eq
        have e1 := triple_eq (g := fun a b c => (φ : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x a) (x b) (x c))
          (fun _ _ _ => (hsym φ φ.property _ _ _).1) (fun _ _ _ => (hsym φ φ.property _ _ _).2) hm'
        have e1' := triple_eq
          (g := fun a b c => (φ' : V →ₗ[K] V →ₗ[K] V →ₗ[K] K) (x a) (x b) (x c))
          (fun _ _ _ => (hsym φ' φ'.property _ _ _).1)
          (fun _ _ _ => (hsym φ' φ'.property _ _ _).2) hm'
        obtain ⟨ψ, hψ⟩ := hfac φ φ.property (x d)
        obtain ⟨ψ', hψ'⟩ := hfac φ' φ'.property (x d)
        rw [e1, e1', hψ, hψ', ← v_spec]
        have hle : Submodule.span K (v '' {q' | Multiset.card q' = 2 ∧ key {a', b'} < key q'}) ≤
            LinearMap.ker (ψ - ψ') := by
          rw [Submodule.span_le]
          rintro _ ⟨q', ⟨hq'2, hlt⟩, rfl⟩
          obtain ⟨a'', b'', rfl⟩ := Multiset.card_eq_two.1 hq'2
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, v_spec, ← hψ, ← hψ',
            sub_eq_zero]
          have hm'' : ({a'', b''} + {d} : Multiset (Fin n)) ∈ I3 := (mem_I3 _).2 (by simp)
          have hlt' : key m < key ({a'', b''} + {d}) := by rw [hmq]; exact key_lt _ _ _ hlt
          exact ih _ (hk ▸ hNlt _ _ hm'' hlt') _ rfl hm'' a'' b'' d (by mset_eq)
        have := hle hqv
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    apply Subtype.ext
    refine x.ext fun a => x.ext fun b => x.ext fun c => ?_
    have hm : ({a, b, c} : Multiset (Fin n)) ∈ I3 := (mem_I3 _).2 (by simp)
    exact main _ _ rfl hm a b c rfl
  have hΦ : finrank K Φ ≤ T3.card := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  calc 3 * finrank K Φ ≤ 3 * T3.card := by omega
    _ ≤ T2.card ^ 2 + 2 * T2.card := hcomb
    _ ≤ finrank K Q ^ 2 + 2 * finrank K Q := by gcongr

end Castelnuovo.Q.Sec
