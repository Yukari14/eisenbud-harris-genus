import Castelnuovo.QSkeleton
import Castelnuovo.UniformSym
import Castelnuovo.QAlt

/-!
# Theorem Q, §§7–8: basic tools

Source: `sec1.tex` of the quadratic manuscript, §1.u (uniform columns, Lemma `s1-uniform`) and the
symmetry principle of §1.3.

* `rk_eq_min` — Lemma `s1-uniform`, for an arbitrary family of linear functionals: if all subsets
  of `X` of the same size impose the same number of conditions on `V`, then a subset `Q ⊆ X`
  imposes `min (|Q|, rank of V on X)` conditions.
* the standard pairing on `ι → L` and `dim U^⊥ = |ι| - dim U`;
* the semilinear action of a `Symm` on functions: it is multiplicative, preserves the pairing up
  to `σ`, and moves vanishing conditions along the permutation;
* uniform columns of `W`, `W²`, `Z = (W²)^⊥` on `Γ`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

section Abstract

variable {L : Type*} [Field L] {M : Type*} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
  {ι : Type*} [DecidableEq ι]

/-- Elements of `V` killed by the functionals indexed by `Q`. -/
def vanF (e : ι → M →ₗ[L] L) (V : Submodule L M) (Q : Finset ι) : Submodule L M :=
  V ⊓ ⨅ j ∈ Q, LinearMap.ker (e j)

variable (e : ι → M →ₗ[L] L) (V : Submodule L M)

theorem mem_vanF {Q : Finset ι} {x : M} : x ∈ vanF e V Q ↔ x ∈ V ∧ ∀ j ∈ Q, e j x = 0 := by
  simp [vanF, Submodule.mem_iInf]

theorem vanF_le (Q : Finset ι) : vanF e V Q ≤ V := inf_le_left

theorem vanF_anti {Q Q' : Finset ι} (h : Q ⊆ Q') : vanF e V Q' ≤ vanF e V Q := by
  intro x hx
  rw [mem_vanF] at hx ⊢
  exact ⟨hx.1, fun j hj => hx.2 j (h hj)⟩

theorem vanF_insert (Q : Finset ι) (q : ι) :
    vanF e V (insert q Q) = vanF e V Q ⊓ LinearMap.ker (e q) := by
  ext x
  simp only [mem_vanF, Submodule.mem_inf, LinearMap.mem_ker, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun j hj => h2 j (Or.inr hj)⟩, h2 q (Or.inl rfl)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun j hj => hj.elim (fun h => h ▸ h3) (h2 j)⟩

theorem vanF_empty : vanF e V ∅ = V := by
  ext x; simp [mem_vanF]

/-- Imposing one more condition lowers the dimension by at most one. -/
theorem finrank_inf_ker_add_one (f : M →ₗ[L] L) (U : Submodule L M) :
    finrank L U ≤ finrank L ↥(U ⊓ LinearMap.ker f) + 1 := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict] at h
  have h1 : finrank L ↥(LinearMap.range (f.domRestrict U)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (f.domRestrict U))
    simpa using this
  have h2 : finrank L ↥((LinearMap.ker f).comap U.subtype) = finrank L ↥(U ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  omega

theorem finrank_vanF_insert (Q : Finset ι) (q : ι) :
    finrank L (vanF e V Q) ≤ finrank L (vanF e V (insert q Q)) + 1 := by
  rw [vanF_insert]; exact finrank_inf_ker_add_one _ _

theorem finrank_le_vanF_add_card (Q : Finset ι) :
    finrank L V ≤ finrank L (vanF e V Q) + Q.card := by
  induction Q using Finset.induction_on with
  | empty => rw [vanF_empty]; simp
  | insert q Q hq ih =>
    have := finrank_vanF_insert e V Q q
    rw [Finset.card_insert_of_notMem hq]
    omega

/-- A drop of fewer than `|Q|` conditions on `Q` comes from a stall. -/
theorem exists_stall (Q : Finset ι) (h : finrank L V < finrank L (vanF e V Q) + Q.card) :
    ∃ Q1 ⊆ Q, ∃ q ∈ Q, q ∉ Q1 ∧
      finrank L (vanF e V (insert q Q1)) = finrank L (vanF e V Q1) := by
  induction Q using Finset.induction_on with
  | empty => rw [vanF_empty] at h; simp at h
  | insert q Q hq ih =>
    by_cases hs : finrank L (vanF e V (insert q Q)) = finrank L (vanF e V Q)
    · exact ⟨Q, Finset.subset_insert _ _, q, Finset.mem_insert_self _ _, hq, hs⟩
    · have h1 := finrank_vanF_insert e V Q q
      have h2 := Submodule.finrank_mono (vanF_anti e V (Finset.subset_insert q Q))
      rw [Finset.card_insert_of_notMem hq] at h
      obtain ⟨Q1, hQ1, q', hq', hq'1, he⟩ := ih (by omega)
      exact ⟨Q1, hQ1.trans (Finset.subset_insert _ _), q', Finset.mem_insert_of_mem hq', hq'1, he⟩

/-- **Lemma `s1-uniform`.** -/
theorem rk_eq_min (X : Finset ι)
    (hsym : ∀ Q Q' : Finset ι, Q ⊆ X → Q' ⊆ X → Q.card = Q'.card →
      finrank L (vanF e V Q) = finrank L (vanF e V Q'))
    {Q : Finset ι} (hQ : Q ⊆ X) :
    finrank L V = finrank L (vanF e V Q) + min Q.card (finrank L V - finrank L (vanF e V X)) := by
  have h1 := finrank_le_vanF_add_card e V Q
  have h2 := Submodule.finrank_mono (vanF_anti e V hQ)
  have h3 := Submodule.finrank_mono (vanF_le e V Q)
  by_cases hst : finrank L V < finrank L (vanF e V Q) + Q.card
  · obtain ⟨Q1, hQ1, q, hqQ, hq1, he⟩ := exists_stall e V Q hst
    have hker : ∀ q' ∈ X, q' ∉ Q1 → vanF e V Q1 ≤ LinearMap.ker (e q') := by
      intro q' hq' hq'1
      have hc : (insert q' Q1).card = (insert q Q1).card := by
        rw [Finset.card_insert_of_notMem hq'1, Finset.card_insert_of_notMem hq1]
      have hs := hsym _ _ (Finset.insert_subset hq' (hQ1.trans hQ))
        (Finset.insert_subset (hQ hqQ) (hQ1.trans hQ)) hc
      rw [he, vanF_insert] at hs
      have := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
        vanF e V Q1 ⊓ LinearMap.ker (e q') ≤ vanF e V Q1) hs
      rw [← this]; exact inf_le_right
    have hX : vanF e V Q1 ≤ vanF e V X := by
      intro x hx
      rw [mem_vanF]
      refine ⟨vanF_le e V Q1 hx, fun j hj => ?_⟩
      by_cases hj1 : j ∈ Q1
      · exact ((mem_vanF e V).1 hx).2 j hj1
      · exact hker j hj hj1 hx
    have h4 := Submodule.finrank_mono hX
    have h5 := Submodule.finrank_mono (vanF_anti e V hQ1)
    omega
  · omega

end Abstract

section Pairing

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard pairing as a linear map to the dual. -/
noncomputable def dotMap : (ι → L) →ₗ[L] Module.Dual L (ι → L) :=
  LinearMap.mk₂ L (fun f u => ∑ i, f i * u i)
    (fun f f' u => by simp [add_mul, Finset.sum_add_distrib])
    (fun c f u => by simp [mul_assoc, Finset.mul_sum])
    (fun f u u' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c f u => by simp [Finset.mul_sum, mul_left_comm, mul_comm])

@[simp] theorem dotMap_apply (f u : ι → L) : dotMap f u = ∑ i, f i * u i := rfl

theorem dotMap_injective : Function.Injective (dotMap : (ι → L) →ₗ[L] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  funext i
  have := congrArg (fun φ => φ (Pi.single i 1)) hf
  simpa [Pi.single_apply] using this

theorem perp_eq_comap (U : Submodule L (ι → L)) :
    perp U = U.dualAnnihilator.comap dotMap := by
  ext f
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator, dotMap_apply]
  rfl

theorem finrank_perp_add (U : Submodule L (ι → L)) :
    finrank L (perp U) + finrank L U = Fintype.card ι := by
  have hb : Function.Bijective (dotMap : (ι → L) →ₗ[L] _) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 dotMap_injective |>
      fun h => ⟨dotMap_injective, h⟩
  let eq := LinearEquiv.ofBijective _ hb
  have h1 : perp U = U.dualAnnihilator.comap (eq : (ι → L) →ₗ[L] _) := perp_eq_comap U
  have h2 : finrank L (U.dualAnnihilator.comap (eq : (ι → L) →ₗ[L] _)) =
      finrank L U.dualAnnihilator := by
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [h1, h2]; simp at h3; omega

theorem le_perp_perp (U : Submodule L (ι → L)) : U ≤ perp (perp U) := by
  intro u hu f hf
  have := hf u hu
  rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem perp_perp (U : Submodule L (ι → L)) : perp (perp U) = U := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_perp_perp U) ?_).symm
  have h1 := finrank_perp_add U
  have h2 := finrank_perp_add (perp U)
  omega

theorem perp_anti {U V : Submodule L (ι → L)} (h : U ≤ V) : perp V ≤ perp U :=
  fun f hf u hu => hf u (h hu)

end Pairing

section Semilinear

universe u

variable {L : Type*} [Field L]

/-- A semilinear bijection between two subspaces preserves the dimension. -/
theorem finrank_eq_of_semilinear {M M' : Type u} [AddCommGroup M] [Module L M] [AddCommGroup M']
    [Module L M'] (σ : L ≃+* L) (f : M →+ M') (hf : Function.Injective f)
    (hsmul : ∀ (c : L) x, f (c • x) = σ c • f x) (U : Submodule L M) (U' : Submodule L M')
    (hmap : ∀ x ∈ U, f x ∈ U') (hsurj : ∀ y ∈ U', ∃ x ∈ U, f x = y) :
    finrank L U = finrank L U' := by
  let g : ↥U →+ ↥U' :=
    { toFun := fun v => ⟨f (v : M), hmap v v.2⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · exact Subtype.ext (hf (congrArg Subtype.val h))
    · obtain ⟨x, hx, he⟩ := hsurj y y.2
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have h := rank_eq_of_equiv_equiv (σ : L → L) (AddEquiv.ofBijective (g : ↥U →+ ↥U') hg) σ.bijective
    (by intro r m; ext; simp [g, hsmul])
  unfold Module.finrank
  rw [h]

end Semilinear

section Act

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

open Castelnuovo.Q

variable (g : Symm L Γ)

theorem act_apply (f : Γ → L) (q : Γ) : g.act f q = g.σ (f (g.π.symm q)) := rfl

@[simp] theorem act_apply_π (f : Γ → L) (q : Γ) : g.act f (g.π q) = g.σ (f q) := by
  simp [Symm.act]

theorem act_mul (f f' : Γ → L) : g.act (f * f') = g.act f * g.act f' := by
  funext q; simp [Symm.act]

theorem act_add (f f' : Γ → L) : g.act (f + f') = g.act f + g.act f' := by
  funext q; simp [Symm.act]

theorem act_sub (f f' : Γ → L) : g.act (f - f') = g.act f - g.act f' := by
  funext q; simp [Symm.act]

theorem act_smul (c : L) (f : Γ → L) : g.act (c • f) = g.σ c • g.act f := by
  funext q; simp [Symm.act]

theorem act_one : g.act (1 : Γ → L) = 1 := by
  funext q; simp [Symm.act]

theorem act_zero : g.act (0 : Γ → L) = 0 := by
  funext q; simp [Symm.act]

/-- The inverse symmetry. -/
def inv : Symm L Γ := ⟨g.σ.symm, g.π.symm⟩

@[simp] theorem inv_act_act (f : Γ → L) : (inv g).act (g.act f) = f := by
  funext q; simp [Symm.act, inv]

@[simp] theorem act_inv_act (f : Γ → L) : g.act ((inv g).act f) = f := by
  funext q; simp [Symm.act, inv]

theorem act_injective : Function.Injective g.act := fun f f' h => by
  have := congrArg (inv g).act h; simpa using this

theorem mem_mapS {U : Submodule L (Γ → L)} {x : Γ → L} :
    x ∈ g.mapS U ↔ ∃ u ∈ U, g.act u = x := by
  simp [Symm.mapS, Symm.actₛₗ]

theorem act_mem_mapS {U : Submodule L (Γ → L)} {u : Γ → L} (hu : u ∈ U) : g.act u ∈ g.mapS U :=
  (mem_mapS g).2 ⟨u, hu, rfl⟩

theorem mem_mapS_iff {U : Submodule L (Γ → L)} {u : Γ → L} : g.act u ∈ g.mapS U ↔ u ∈ U := by
  refine ⟨fun h => ?_, act_mem_mapS g⟩
  obtain ⟨v, hv, he⟩ := (mem_mapS g).1 h
  rwa [← act_injective g he]

theorem finrank_mapS (U : Submodule L (Γ → L)) : finrank L (g.mapS U) = finrank L U :=
  (finrank_eq_of_semilinear g.σ
    { toFun := g.act, map_zero' := act_zero g, map_add' := act_add g }
    (act_injective g) (act_smul g) U (g.mapS U) (fun _ hx => act_mem_mapS g hx)
    (fun _ hy => (mem_mapS g).1 hy)).symm

theorem mapS_mul (U V : Submodule L (Γ → L)) : g.mapS (U * V) = g.mapS U * g.mapS V := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 hx
    refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [act_mul]; exact Submodule.mul_mem_mul (act_mem_mapS g ha) (act_mem_mapS g hb)
    · rw [act_add]; exact Submodule.add_mem _ ha hb
  · refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 ha
    obtain ⟨v, hv, rfl⟩ := (mem_mapS g).1 hb
    rw [← act_mul]; exact act_mem_mapS g (Submodule.mul_mem_mul hu hv)

theorem mapS_sq (U : Submodule L (Γ → L)) : g.mapS (U ^ 2) = g.mapS U ^ 2 := by
  rw [pow_two, pow_two, mapS_mul]

theorem dot_act (f f' : Γ → L) :
    ∑ q, g.act f q * g.act f' q = g.σ (∑ q, f q * f' q) := by
  rw [map_sum, ← Equiv.sum_comp g.π]
  simp [map_mul]

theorem mapS_perp (U : Submodule L (Γ → L)) : g.mapS (perp U) = perp (g.mapS U) := by
  apply le_antisymm
  · intro x hx w hw
    obtain ⟨f, hf, rfl⟩ := (mem_mapS g).1 hx
    obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 hw
    rw [dot_act, hf u hu, map_zero]
  · intro x hx
    rw [mem_mapS]
    refine ⟨(inv g).act x, fun u hu => ?_, act_inv_act g x⟩
    have h := hx (g.act u) (act_mem_mapS g hu)
    have : ∑ q, g.act ((inv g).act x) q * g.act u q = 0 := by simpa using h
    rw [dot_act] at this
    exact (map_eq_zero_iff _ g.σ.injective).1 this

theorem mapS_van (U : Submodule L (Γ → L)) (P : Finset Γ) :
    g.mapS (van U P) = van (g.mapS U) (P.map g.π.toEmbedding) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := (mem_mapS g).1 hx
    simp only [van, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply] at hf ⊢
    refine ⟨act_mem_mapS g hf.1, fun q hq => ?_⟩
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.1 hq
    simp [hf.2 q0 hq0]
  · intro x hx
    simp only [van, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply] at hx
    obtain ⟨f, hf, rfl⟩ := (mem_mapS g).1 hx.1
    refine act_mem_mapS g ?_
    simp only [van, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
    refine ⟨hf, fun q hq => ?_⟩
    have := hx.2 (g.π q) (Finset.mem_map_of_mem _ hq)
    rw [act_apply_π] at this
    exact (map_eq_zero_iff _ g.σ.injective).1 this

end Act

section Uniform

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

theorem mem_van {U : Submodule L (Γ → L)} {P : Finset Γ} {f : Γ → L} :
    f ∈ van U P ↔ f ∈ U ∧ ∀ q ∈ P, f q = 0 := by
  simp [van, Submodule.mem_iInf]

theorem van_eq_vanF (U : Submodule L (Γ → L)) (P : Finset Γ) :
    van U P = vanF (fun q => LinearMap.proj q) U P := rfl

theorem van_univ (U : Submodule L (Γ → L)) : van U Finset.univ = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  rw [mem_van] at hf
  rw [Submodule.mem_bot]; funext q; exact hf.2 q (Finset.mem_univ q)

theorem van_anti (U : Submodule L (Γ → L)) {P P' : Finset Γ} (h : P ⊆ P') : van U P' ≤ van U P :=
  vanF_anti _ U h

theorem van_le (U : Submodule L (Γ → L)) (P : Finset Γ) : van U P ≤ U := inf_le_left

/-- If imposing `q` drops the dimension, some element vanishing on `P` is nonzero at `q`. -/
theorem exists_ne_of_finrank_lt {U : Submodule L (Γ → L)} {P : Finset Γ} {q : Γ}
    (h : finrank L (van U (insert q P)) < finrank L (van U P)) : ∃ f ∈ van U P, f q ≠ 0 := by
  by_contra hc
  push_neg at hc
  have : van U P ≤ van U (insert q P) := by
    intro f hf
    rw [mem_van] at hf ⊢
    refine ⟨hf.1, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hc f (mem_van.2 hf)
    · exact hf.2 j hj
  have := Submodule.finrank_mono this
  omega

/-- Two subsets of `X` of the same size are exchanged by a permutation fixing the outside. -/
theorem exists_perm_map (X Q Q' : Finset Γ) (hQ : Q ⊆ X) (hQ' : Q' ⊆ X) (hc : Q.card = Q'.card) :
    ∃ π : Equiv.Perm Γ, Q.map π.toEmbedding = Q' ∧ ∀ x, x ∉ X → π x = x := by
  obtain ⟨π, hπ, hfix⟩ := exists_perm_into_within X Q Q' hQ hQ' hc.le
  refine ⟨π, ?_, hfix⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact hπ x hx
  · rw [Finset.card_map, hc]

/-- A permutation fixing the outside of `Y` preserves `Y`. -/
theorem mem_iff_of_fix {π : Equiv.Perm Γ} {Y : Finset Γ} (hπ : ∀ x, x ∉ Y → π x = x) (x : Γ) :
    π x ∈ Y ↔ x ∈ Y := by
  by_cases hx : x ∈ Y
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_contra h
    have := hπ (π x) h
    exact h (by rw [π.injective this]; exact hx)
  · rw [hπ x hx]

/-- Two subsets of `X` of the same size are exchanged by an even permutation fixing the outside
(`|X| ≥ 3`). -/
theorem exists_even_perm_map (X Q Q' : Finset Γ) (hQ : Q ⊆ X) (hQ' : Q' ⊆ X)
    (hc : Q.card = Q'.card) (hX : 3 ≤ X.card) :
    ∃ π : Equiv.Perm Γ, π ∈ alternatingGroup Γ ∧ Q.map π.toEmbedding = Q' ∧
      ∀ x, x ∉ X → π x = x := by
  obtain ⟨π, hπ, hfix⟩ := exists_perm_map X Q Q' hQ hQ' hc
  obtain ⟨c, hcX, hcQ, hA⟩ := exists_even_inside X Q hQ hX π
  refine ⟨π * c, hA, ?_, fun x hx => by rw [Equiv.Perm.mul_apply, hcX x hx, hfix x hx]⟩
  rw [← hπ]
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨c x, (hcQ x).2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.symm x, (hcQ _).1 (by rw [Equiv.apply_symm_apply]; exact hx),
      by rw [Equiv.apply_symm_apply]⟩

/-- Uniform columns from invariance under the even permutations of `X` (`|X| ≥ 3`). -/
theorem uniform_of_perm (U : Submodule L (Γ → L)) (X : Finset Γ) (hX : 3 ≤ X.card)
    (h : ∀ π : Equiv.Perm Γ, π ∈ alternatingGroup Γ → (∀ x, x ∉ X → π x = x) → ∀ Q ⊆ X,
      finrank L (van U (Q.map π.toEmbedding)) = finrank L (van U Q))
    {Q : Finset Γ} (hQ : Q ⊆ X) :
    finrank L U = finrank L (van U Q) + min Q.card (finrank L U - finrank L (van U X)) := by
  rw [van_eq_vanF, van_eq_vanF]
  refine rk_eq_min _ U X (fun Q1 Q2 h1 h2 hc => ?_) hQ
  obtain ⟨π, hπA, hπ, hfix⟩ := exists_even_perm_map X Q1 Q2 h1 h2 hc hX
  rw [← van_eq_vanF, ← van_eq_vanF, ← hπ, h π hπA hfix Q1 h1]

/-- Uniform columns on `X ⊆ B` from invariance under the even permutations preserving `B` and
`X` and fixing `B \ X` (`|B| ≤ d - 2`; the parity is corrected outside `B`). -/
theorem uniform_of_perm' (U : Submodule L (Γ → L)) (X B : Finset Γ) (hXB : X ⊆ B)
    (hB : B.card + 2 ≤ Fintype.card Γ)
    (h : ∀ π : Equiv.Perm Γ, π ∈ alternatingGroup Γ → (∀ x, π x ∈ B ↔ x ∈ B) →
      (∀ x, π x ∈ X ↔ x ∈ X) → (∀ x ∈ B, x ∉ X → π x = x) → ∀ Q ⊆ X,
      finrank L (van U (Q.map π.toEmbedding)) = finrank L (van U Q))
    {Q : Finset Γ} (hQ : Q ⊆ X) :
    finrank L U = finrank L (van U Q) + min Q.card (finrank L U - finrank L (van U X)) := by
  rw [van_eq_vanF, van_eq_vanF]
  refine rk_eq_min _ U X (fun Q1 Q2 h1 h2 hc => ?_) hQ
  obtain ⟨π, hπ, hfix⟩ := exists_perm_map X Q1 Q2 h1 h2 hc
  obtain ⟨c, hcB, hA⟩ := exists_even_outside B hB π
  have hπX := mem_iff_of_fix hfix
  have hcB' : ∀ x, c x ∈ B ↔ x ∈ B := fix_mem_iff hcB subset_rfl
  have hmap : Q1.map (π * c).toEmbedding = Q2 := by
    rw [← hπ]
    ext y
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hcB x (hXB (h1 hx))]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hcB x (hXB (h1 hx))]⟩
  rw [← van_eq_vanF, ← van_eq_vanF, ← hmap, eq_comm]
  refine h (π * c) hA (fun x => ?_) (fun x => ?_) (fun x hxB hxX => ?_) Q1 h1
  · rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ B
    · rw [hcB x hx]
      by_cases hxX : x ∈ X
      · exact ⟨fun _ => hx, fun _ => hXB ((hπX x).2 hxX)⟩
      · rw [hfix x hxX]
    · have hcx : c x ∉ B := (hcB' x).not.2 hx
      rw [hfix (c x) (fun h => hcx (hXB h))]
      exact ⟨fun h => absurd h hcx, fun h => absurd h hx⟩
  · rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ B
    · rw [hcB x hx, hπX]
    · have hcx : c x ∉ B := (hcB' x).not.2 hx
      rw [hfix (c x) (fun h => hcx (hXB h))]
      exact ⟨fun h => absurd (hXB h) hcx, fun h => absurd (hXB h) hx⟩
  · rw [Equiv.Perm.mul_apply, hcB x hxB, hfix x hxX]

/-- Uniform columns on `Γ` for a subspace preserved by the symmetries preserving `W`. -/
theorem uniform_of_full (S : Setting L Γ) (U : Submodule L (Γ → L))
    (hU : ∀ g : Symm L Γ, g.mapS S.W = S.W → g.mapS U = U) (Q : Finset Γ) :
    finrank L U = finrank L (van U Q) + min Q.card (finrank L U) := by
  have := uniform_of_perm U Finset.univ
    (by rw [Finset.card_univ]; have := S.five_le_card; omega)
    (fun π hπA _ Q _ => ?_) (Finset.subset_univ Q)
  · rwa [van_univ, finrank_bot, Nat.sub_zero] at this
  obtain ⟨g, hgπ, hgW⟩ := S.full' π hπA
  have h1 := mapS_van g U Q
  rw [hU g hgW] at h1
  rw [← hgπ, ← h1, finrank_mapS]

end Uniform

namespace Setting

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (S : Setting L Γ)

theorem mapS_W2 {g : Symm L Γ} (hg : g.mapS S.W = S.W) : g.mapS (S.W ^ 2) = S.W ^ 2 := by
  rw [mapS_sq, hg]

theorem mapS_Z {g : Symm L Γ} (hg : g.mapS S.W = S.W) : g.mapS S.Z = S.Z := by
  rw [Setting.Z, mapS_perp, Setting.mapS_W2 S hg]

theorem finrank_Z : finrank L S.Z + S.h = Fintype.card Γ := by
  have := finrank_perp_add (S.W ^ 2)
  rw [S.finrank_W2] at this
  exact this

theorem uniform_W (Q : Finset Γ) : S.r + 1 = finrank L (van S.W Q) + min Q.card (S.r + 1) := by
  have := uniform_of_full S S.W (fun g hg => hg) Q
  rwa [S.finrank_W] at this

theorem uniform_W2 (Q : Finset Γ) : S.h = finrank L (van (S.W ^ 2) Q) + min Q.card S.h := by
  have := uniform_of_full S (S.W ^ 2) (fun g hg => Setting.mapS_W2 S hg) Q
  rwa [S.finrank_W2] at this

theorem uniform_Z (Q : Finset Γ) :
    finrank L S.Z = finrank L (van S.Z Q) + min Q.card (finrank L S.Z) :=
  uniform_of_full S S.Z (fun g hg => Setting.mapS_Z S hg) Q

/-- A linear form vanishing at `r + 1` marked points is zero. -/
theorem W_eq_zero {f : Γ → L} (hf : f ∈ S.W) {Q : Finset Γ} (hQ : S.r + 1 ≤ Q.card)
    (h0 : ∀ q ∈ Q, f q = 0) : f = 0 := by
  have h := Setting.uniform_W S Q
  rw [min_eq_right hQ] at h
  have h1 : van S.W Q = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have : f ∈ van S.W Q := mem_van.2 ⟨hf, h0⟩
  rw [h1] at this
  exact (Submodule.mem_bot L).1 this

/-- Some linear form vanishes on `Q` (`|Q| ≤ r`) and not at a given further point. -/
theorem exists_W_ne {Q : Finset Γ} (hQ : Q.card ≤ S.r) {q : Γ} (hq : q ∉ Q) :
    ∃ f ∈ van S.W Q, f q ≠ 0 := by
  apply exists_ne_of_finrank_lt
  have h1 := Setting.uniform_W S Q
  have h2 := Setting.uniform_W S (insert q Q)
  rw [Finset.card_insert_of_notMem hq] at h2
  rw [min_eq_left (by omega)] at h1 h2
  omega

end Setting

end Castelnuovo.Q.Sec
