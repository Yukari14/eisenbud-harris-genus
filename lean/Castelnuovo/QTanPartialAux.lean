import Castelnuovo.PartialOrth

/-!
# Partial systems: auxiliary facts used in §4.1

* `extOn`: a linear map defined on the kernel of a functional, extended to the whole space
  (the maps of a partial system are only defined on `T(-j)`, `Y(-j)`).
* `exists_max`: an invariant subspace with `m` maximal exists.
* `uc`: uniform columns for a subspace stable under symmetries over transpositions
  (Lemma `s3-symm`, last assertion).
* `exists_prod`: the product step of the proof of Proposition `s4-16` (via Lemma `s1-product`):
  for `q ∉ I` there are `v ∈ S`, `y ∈ Y_I` with `v y` zero on `J \ (I + q)` and nonzero at `q`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Partial

open Module

section Ext

variable {k : Type*} [Field k] {X M : Type*} [AddCommGroup X] [Module k X] [AddCommGroup M]
  [Module k M]

/-- Extension of a linear map from `ker e` to the whole space. -/
noncomputable def extOn (e : X →ₗ[k] k) (φ : ↥(LinearMap.ker e) →ₗ[k] M) : X →ₗ[k] M :=
  (LinearMap.exists_extend φ).choose

theorem extOn_apply (e : X →ₗ[k] k) (φ : ↥(LinearMap.ker e) →ₗ[k] M) (v : X) (hv : e v = 0) :
    extOn e φ v = φ ⟨v, hv⟩ := by
  have := (LinearMap.exists_extend φ).choose_spec
  exact LinearMap.congr_fun this ⟨v, hv⟩

end Ext

section UC

variable {k : Type*} [Field k] {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem finrank_inf_iInf_ker_ge (e : J → X →ₗ[k] k) (V : Submodule k X) (Q : Finset J) :
    finrank k V ≤ finrank k ↥(V ⊓ ⨅ j ∈ Q, LinearMap.ker (e j)) + Q.card := by
  induction Q using Finset.induction_on with
  | empty =>
    refine le_trans (Submodule.finrank_mono fun v hv => Submodule.mem_inf.2 ⟨hv, ?_⟩)
      (Nat.le_add_right _ _)
    simp [Submodule.mem_iInf]
  | insert j Q hj ih =>
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hj]
    have h1 := finrank_le_inf_ker_add_one (e j) (V ⊓ ⨅ j ∈ Q, LinearMap.ker (e j))
    have h2 : (V ⊓ ⨅ j ∈ Q, LinearMap.ker (e j)) ⊓ LinearMap.ker (e j) =
        V ⊓ (LinearMap.ker (e j) ⊓ ⨅ j ∈ Q, LinearMap.ker (e j)) := by
      rw [inf_assoc, inf_comm (⨅ j ∈ Q, LinearMap.ker (e j))]
    rw [h2] at h1
    omega

theorem mem_iInf_ker {e : J → X →ₗ[k] k} {Q : Finset J} {v : X} :
    v ∈ ⨅ j ∈ Q, LinearMap.ker (e j) ↔ ∀ j ∈ Q, e j v = 0 := by
  simp [Submodule.mem_iInf]

/-- **Uniform columns**: if `V(-Q)` is not contained in `V(-J)`, a symmetry over the
transposition of `q'` and `q` (for every `q' ∉ Q`) gives an element of `V(-Q)` nonzero at `q`. -/
theorem uc (e : J → X →ₗ[k] k) (V : Submodule k X) (Q : Finset J) {q : J}
    (hsym : ∀ q', q' ∉ Q → ∃ f : X → X, (∀ v ∈ V, f v ∈ V) ∧
      (∀ v, (∀ x ∈ Q, e x v = 0) → ∀ x ∈ Q, e x (f v) = 0) ∧ (∀ v, e q' v ≠ 0 → e q (f v) ≠ 0))
    (hnot : ¬ (V ⊓ ⨅ j ∈ Q, LinearMap.ker (e j)) ≤ ⨅ j, LinearMap.ker (e j)) :
    ∃ v ∈ V, (∀ x ∈ Q, e x v = 0) ∧ e q v ≠ 0 := by
  rw [SetLike.not_le_iff_exists] at hnot
  obtain ⟨v, hv, hvn⟩ := hnot
  obtain ⟨hvV, hvQ⟩ := Submodule.mem_inf.1 hv
  rw [mem_iInf_ker] at hvQ
  have : ∃ q', e q' v ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hvn (Submodule.mem_iInf _ |>.2 fun j => LinearMap.mem_ker.2 (hc j))
  obtain ⟨q', hq'⟩ := this
  have hq'Q : q' ∉ Q := fun h => hq' (hvQ q' h)
  obtain ⟨f, hfV, hfQ, hfq⟩ := hsym q' hq'Q
  exact ⟨f v, hfV v hvV, hfQ v hvQ, hfq v hq'⟩

end UC

namespace Data

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]
variable {T Y E : Type*} [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup E] [Module k E]
variable [FiniteDimensional k T] [FiniteDimensional k E] [FiniteDimensional k Y]

/-- An invariant subspace with `m` maximal among invariant subspaces. -/
theorem exists_max (d : Data k J T Y E) (G : Set d.Symm) :
    ∃ S, d.Inv G S ∧ ∀ S', d.Inv G S' → d.m S' ≤ d.m S := by
  obtain ⟨z, ⟨S, hS, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ S, d.Inv G S ∧ d.m S = z)
    ⟨finrank k T, fun z ⟨S, _, hz⟩ => by
      rw [← hz]; unfold m
      have := Submodule.finrank_le S
      omega⟩
    ⟨d.m ⊤, ⊤, d.inv_top G, rfl⟩
  exact ⟨S, hS, fun S' hS' => hmax _ ⟨S', hS', rfl⟩⟩

variable {d : Data k J T Y E} {G : Set d.Symm} {S : Submodule k T} {bstar : ℕ}

theorem ker_evT_eq : LinearMap.ker d.evT = ⨅ j, LinearMap.ker (d.eT j) := by
  ext v; simp [evT, Submodule.mem_iInf, funext_iff]

theorem ker_evY_eq : LinearMap.ker d.evY = ⨅ j, LinearMap.ker (d.eY j) := by
  ext v; simp [evY, Submodule.mem_iInf, funext_iff]

theorem vanY_eq (I : Finset J) : d.vanY I = ⨅ j ∈ I, LinearMap.ker (d.eY j) := rfl

/-- **The product step** of Proposition `s4-16` (Lemma `s1-product` applied to `S` and `Y_I` on
`J \ I`). -/
theorem exists_prod (h : d.Hyp G S bstar) {I : Finset J}
    (hI : I.card + finrank k (d.D S) + 1 ≤ d.rankY)
    (hsum : Fintype.card J + 1 + bstar ≤ d.rankT ⊤ + d.rankY) {q : J} (hq : q ∉ I) :
    ∃ v ∈ S, ∃ y ∈ d.YI S I, d.eT q v ≠ 0 ∧ d.eY q y ≠ 0 ∧
      ∀ j, j ∉ I → j ≠ q → d.eT j v = 0 ∨ d.eY j y = 0 := by
  classical
  set b := finrank k (d.D S)
  -- `l_S`
  have h10 := d.lemma10 h
  unfold Lemma10 at h10
  have hl := h.hl
  set lS := d.rankT S
  set R := (Finset.univ \ I).erase q with hR
  have hRcard : R.card + I.card + 1 = Fintype.card J := by
    rw [hR, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hq⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    have : I.card < Fintype.card J := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ I,
        fun e => hq (e ▸ Finset.mem_univ q)⟩)
    omega
  obtain ⟨Q1, hQ1R, hQ1c⟩ := Finset.exists_subset_card_eq (s := R) (n := min R.card (lS - 1))
    (min_le_left _ _)
  set Q2 := R \ Q1 with hQ2
  have hQ2c : Q2.card = R.card - Q1.card := Finset.card_sdiff_of_subset hQ1R
  -- symmetries over transpositions avoiding a set containing `I`
  have hswapT : ∀ (Q : Finset J), q ∉ Q → ∀ q', q' ∉ Q → ∃ f : T → T, (∀ v ∈ S, f v ∈ S) ∧
      (∀ v, (∀ x ∈ Q, d.eT x v = 0) → ∀ x ∈ Q, d.eT x (f v) = 0) ∧
      (∀ v, d.eT q' v ≠ 0 → d.eT q (f v) ≠ 0) := by
    intro Q hqQ q' hq'Q
    obtain ⟨g, hg, hπ⟩ := h.perm (Equiv.swap q' q)
    refine ⟨g.gT, fun v hv => h.inv g hg v hv, fun v hv x hx => ?_, fun v hv => ?_⟩
    · have hxq : x ≠ q := fun e => hqQ (e ▸ hx)
      have hxq' : x ≠ q' := fun e => hq'Q (e ▸ hx)
      have := g.eT_map x v
      rw [hπ, Equiv.swap_apply_of_ne_of_ne hxq' hxq, hv x hx, map_zero, mul_zero] at this
      exact this
    · have := g.eT_map q' v
      rw [hπ, Equiv.swap_apply_left] at this
      rw [this]
      exact mul_ne_zero (g.lamT_ne q') ((map_ne_zero _).2 hv)
  have hswapY : ∀ (Q : Finset J), I ⊆ Q → q ∉ Q → ∀ q', q' ∉ Q → ∃ f : Y → Y,
      (∀ y ∈ d.YI S I, f y ∈ d.YI S I) ∧
      (∀ y, (∀ x ∈ Q, d.eY x y = 0) → ∀ x ∈ Q, d.eY x (f y) = 0) ∧
      (∀ y, d.eY q' y ≠ 0 → d.eY q (f y) ≠ 0) := by
    intro Q hIQ hqQ q' hq'Q
    obtain ⟨g, hg, hπ⟩ := h.perm (Equiv.swap q' q)
    have hfixQ : ∀ x ∈ Q, g.π x = x := fun x hx => by
      have hxq : x ≠ q := fun e => hqQ (e ▸ hx)
      have hxq' : x ≠ q' := fun e => hq'Q (e ▸ hx)
      rw [hπ, Equiv.swap_apply_of_ne_of_ne hxq' hxq]
    refine ⟨g.gY, fun y hy => YI_gY h hg (fun i hi => hfixQ i (hIQ hi)) hy,
      fun y hy x hx => ?_, fun y hy => ?_⟩
    · have := g.eY_map x y
      rw [hfixQ x hx, hy x hx, map_zero, mul_zero] at this
      exact this
    · have := g.eY_map q' y
      rw [hπ, Equiv.swap_apply_left] at this
      rw [this]
      exact mul_ne_zero (g.lamY_ne q') ((map_ne_zero _).2 hy)
  -- the element of `S`
  have hqQ1 : q ∉ Q1 := fun h => by
    have := hQ1R h; rw [hR] at this; exact Finset.notMem_erase q _ this
  obtain ⟨v, hvS, hvQ, hvq⟩ := uc d.eT S Q1 (hswapT Q1 hqQ1) (by
    intro hle
    have h1 := finrank_inf_iInf_ker_ge d.eT S Q1
    have h2 := Submodule.finrank_mono (le_inf inf_le_left hle)
    have h3 := Data.finrank_map_add_inf_ker d.evT S
    rw [ker_evT_eq] at h3
    have h4 : Q1.card ≤ lS - 1 := by rw [hQ1c]; exact min_le_right _ _
    have h5 : lS = finrank k (S.map d.evT) := rfl
    omega)
  -- the element of `Y_I`
  have hqQ2 : q ∉ I ∪ Q2 := by
    rw [Finset.mem_union, not_or]
    refine ⟨hq, fun h => ?_⟩
    have := (Finset.mem_sdiff.1 h).1; rw [hR] at this; exact Finset.notMem_erase q _ this
  obtain ⟨y, hyY, hyQ, hyq⟩ := uc d.eY (d.YI S I) (I ∪ Q2)
    (hswapY (I ∪ Q2) Finset.subset_union_left hqQ2) (by
    intro hle
    have h11 := lemma11 h I hI
    have h1 := finrank_inf_iInf_ker_ge d.eY (d.YI S I) Q2
    have hsub : d.YI S I ⊓ ⨅ j ∈ Q2, LinearMap.ker (d.eY j) ≤
        d.YI S I ⊓ ⨅ j ∈ I ∪ Q2, LinearMap.ker (d.eY j) := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
      refine Submodule.mem_inf.2 ⟨hy1, mem_iInf_ker.2 fun j hj => ?_⟩
      rcases Finset.mem_union.1 hj with hj | hj
      · exact (d.mem_YI.1 hy1).1 j hj
      · exact mem_iInf_ker.1 hy2 j hj
    have h2 := Submodule.finrank_mono ((hsub.trans (le_inf inf_le_left hle)).trans inf_le_right)
    rw [← ker_evY_eq] at h2
    have h3 := LinearMap.finrank_range_add_finrank_ker d.evY
    have hDI : finrank k (d.img I S) ≤ b := Submodule.finrank_mono (d.img_le_D I S)
    have h6 : d.rankY = finrank k (LinearMap.range d.evY) := rfl
    have hQ2b : Q2.card + I.card + b < d.rankY := by
      rw [hQ2c, hQ1c]
      rcases le_total R.card (lS - 1) with hle' | hle'
      · rw [min_eq_left hle']; omega
      · rw [min_eq_right hle']
        omega
    omega)
  refine ⟨v, hvS, y, hyY, hvq, hyq, fun j hjI hjq => ?_⟩
  have hjR : j ∈ R := by
    rw [hR]; exact Finset.mem_erase.2 ⟨hjq, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjI⟩⟩
  by_cases hj1 : j ∈ Q1
  · exact Or.inl (hvQ j hj1)
  · exact Or.inr (hyQ j (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hjR, hj1⟩)))

end Data

end Castelnuovo.Partial
