import Mathlib

/-!
# Uniform position from full symmetry

Source: `linear_ranges.tex`, "Elementary facts used below": "A subspace of `F` defined over `k`
of dimension `b` has independent evaluations on any `b` embeddings. Some `b` rows are independent
and the Galois group permutes subsets transitively."

Model: a space `E ≤ (ι → K)` spanned by vectors `e` with `g (e s) = e (π s)`, where for every
permutation `π` of the labels some field automorphism `g` exists. Then the restriction of `E` to
any `dim E` labels is injective.
-/

namespace Castelnuovo

open Module Submodule

section Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A permutation fixing the complement of `Z` and moving `A ⊆ Z` into `B ⊆ Z`. -/
theorem exists_perm_into_within (Z A B : Finset ι) (hA : A ⊆ Z) (hB : B ⊆ Z)
    (h : A.card ≤ B.card) :
    ∃ π : Equiv.Perm ι, (∀ a ∈ A, π a ∈ B) ∧ (∀ x, x ∉ Z → π x = x) := by
  classical
  obtain ⟨B1, hB1B, hB1⟩ := Finset.exists_subset_card_eq h
  -- an injection `A → B1`
  have hcard : Fintype.card A = Fintype.card B1 := by simp [hB1]
  let e : A ≃ B1 := Fintype.equivOfCardEq hcard
  let f : Z → Z := fun z =>
    if hz : (z : ι) ∈ A then ⟨(e ⟨z, hz⟩ : ι), hB (hB1B (e ⟨z, hz⟩).2)⟩ else z
  let sA : Finset Z := Finset.univ.filter fun z => (z : ι) ∈ A
  have hinj : Set.InjOn f sA := by
    intro a ha b hb hab
    simp only [sA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    simp only [f, ha, hb, dif_pos, Subtype.mk.injEq] at hab
    have := e.injective (Subtype.ext hab)
    have h' : (a : ι) = b := congr_arg (fun x : A => (x : ι)) this
    exact Subtype.ext h'
  obtain ⟨σ, hσ⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset Z))
    (by simp) (Finset.subset_univ _) hinj
  let σ' : Equiv.Perm Z := σ.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
  refine ⟨Equiv.Perm.ofSubtype σ', fun a ha => ?_, fun x hx =>
    Equiv.Perm.ofSubtype_apply_of_not_mem σ' hx⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem σ' (hA ha)]
  have h1 : (σ ⟨a, hA ha⟩ : Z) = f ⟨a, hA ha⟩ := hσ _ (by simp [sA, ha])
  have h2 : σ' ⟨a, hA ha⟩ = f ⟨a, hA ha⟩ := h1
  rw [h2]
  simp only [f, ha, dif_pos]
  exact hB1B (e ⟨a, ha⟩).2

theorem exists_perm_into (A B : Finset ι) (h : A.card ≤ B.card) :
    ∃ π : Equiv.Perm ι, ∀ a ∈ A, π a ∈ B := by
  obtain ⟨π, hπ, -⟩ := exists_perm_into_within Finset.univ A B (Finset.subset_univ _)
    (Finset.subset_univ _) h
  exact ⟨π, hπ⟩

theorem perm_mem_of_within {Z : Finset ι} {π : Equiv.Perm ι} (hπ : ∀ x, x ∉ Z → π x = x)
    {x : ι} (hx : x ∈ Z) : π x ∈ Z := by
  by_contra h
  have e : π x = x := π.injective (hπ _ h)
  rw [e] at h
  exact h hx

end Perm

section UP

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Some at most `dim E` labels already separate `E`. -/
theorem exists_small_inj (E : Submodule K (ι → K)) :
    ∃ T0 : Finset ι, T0.card ≤ finrank K E ∧ ∀ f ∈ E, (∀ t ∈ T0, f t = 0) → f = 0 := by
  classical
  let ev : ι → Module.Dual K E := fun t => (LinearMap.proj t).comp E.subtype
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range ev)
  have hbfin : b.Finite := (Set.finite_range ev).subset hbsub
  have : Fintype b := hbfin.fintype
  choose τ hτ using fun x : b => hbsub x.2
  refine ⟨Finset.univ.image τ, ?_, ?_⟩
  · calc (Finset.univ.image τ).card ≤ (Finset.univ : Finset b).card := Finset.card_image_le
      _ = Fintype.card b := Finset.card_univ
      _ ≤ finrank K (Module.Dual K E) := hbli.fintype_card_le_finrank
      _ = finrank K E := Subspace.dual_finrank_eq
  · intro f hf h0
    -- every functional in `span b` kills `f`
    let Kf : Submodule K (Module.Dual K E) := LinearMap.ker (Module.Dual.eval K E ⟨f, hf⟩)
    have hb : b ⊆ Kf := by
      intro x hx
      have := h0 (τ ⟨x, hx⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      show (Module.Dual.eval K E ⟨f, hf⟩) x = 0
      rw [Module.Dual.eval_apply, show x = ev (τ ⟨x, hx⟩) from (hτ ⟨x, hx⟩).symm]
      exact this
    have hall : span K (Set.range ev) ≤ Kf := hbspan ▸ span_le.2 hb
    funext t
    exact hall (subset_span (Set.mem_range_self t))

/-- The twisted action fixes a symmetric spanning set, so it preserves its span. -/
theorem span_symm_mem (G : Set (ι → K)) (g : K ≃+* K) (π : Equiv.Perm ι)
    (hG : ∀ e ∈ G, ∀ s, g (e s) = e (π s)) {f : ι → K} (hf : f ∈ span K G) :
    (fun s => g.symm (f (π s))) ∈ span K G := by
  induction hf using Submodule.span_induction with
  | mem e he =>
    have h : (fun s => g.symm (e (π s))) = e := by
      funext s; rw [← hG e he s, RingEquiv.symm_apply_apply]
    rw [h]; exact subset_span he
  | zero =>
    have h : (fun s : ι => g.symm ((0 : ι → K) (π s))) = 0 := by funext s; simp
    rw [h]; exact zero_mem _
  | add a c _ _ ha hc =>
    have h : (fun s => g.symm ((a + c) (π s))) =
        (fun s => g.symm (a (π s))) + (fun s => g.symm (c (π s))) := by funext s; simp
    rw [h]; exact add_mem ha hc
  | smul c a _ ha =>
    have h : (fun s => g.symm ((c • a) (π s))) = g.symm c • (fun s => g.symm (a (π s))) := by
      funext s; simp
    rw [h]; exact smul_mem _ _ ha

/-- **Uniform position.** A symmetric space is separated by any `dim` labels. -/
theorem up_inj (G : Set (ι → K))
    (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ e ∈ G, ∀ s, g (e s) = e (π s))
    (T : Finset ι) (hT : finrank K (span K G) ≤ T.card) :
    ∀ f ∈ span K G, (∀ t ∈ T, f t = 0) → f = 0 := by
  obtain ⟨T0, hT0, hinj⟩ := exists_small_inj (span K G)
  obtain ⟨π, hπ⟩ := exists_perm_into T0 T (hT0.trans hT)
  obtain ⟨g, hg⟩ := hsym π
  intro f hf hfT
  have h1 := span_symm_mem G g π hg hf
  have h2 := hinj _ h1 (fun t ht => by simp [hfT _ (hπ t ht)])
  funext s
  have := congr_fun h2 (π.symm s)
  simpa using this

end UP

end Castelnuovo
