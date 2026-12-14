import Castelnuovo.TangentStep
import Castelnuovo.UniformSym

/-!
# Lemma `tangent`, second half: the tangent space has dimension at most two

Source: `linear_ranges.tex`, Lemma `tangent`. Points `P : ι → K^{r+1}` spanning the space, with
`h_Γ(2) ≤ 2r+1+γ`, `d ≥ 2r+2γ+3`, and full symmetry: every permutation of the labels is induced by
a field automorphism acting on coordinates. Project from `r-u` of them, `u ≥ γ+2`. Then at any
other point the tangent space of the quadrics through the projected points has dimension `≤ 2`
(projective dimension `≤ 1`).

The proof follows the source with one change: instead of a general pencil basis `a, b` and the
ratio `x = b/a`, it uses the pencil syzygies `x_j p + x_l p' = 0` directly. Then no general
position choice is needed (the source's parameter can be taken to be `0`).
-/

namespace Castelnuovo

open Module Submodule

section Restrict

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restriction to a finite set of labels. -/
def resT (T : Finset ι) : (ι → K) →ₗ[K] (T → K) :=
  LinearMap.pi fun t : T => LinearMap.proj (t : ι)

@[simp] theorem resT_apply (T : Finset ι) (f : ι → K) (t : T) : resT T f t = f t := rfl

/-- Injective restriction to `dim` labels is surjective. -/
theorem surj_of_inj (E : Submodule K (ι → K)) (T : Finset ι) (hc : T.card ≤ finrank K E)
    (hinj : ∀ f ∈ E, (∀ t ∈ T, f t = 0) → f = 0) :
    ∀ y : ι → K, ∃ f ∈ E, ∀ t ∈ T, f t = y t := by
  let R : E →ₗ[K] (T → K) := (resT T).comp E.subtype
  have hR : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (hinj f f.2 fun t ht => by
      have := congr_fun hf ⟨t, ht⟩
      simpa [R] using this)
  have hle := LinearMap.finrank_le_finrank_of_injective hR
  have hdim : finrank K E = finrank K (T → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle ⊢
    omega
  have hS : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hR
  intro y
  obtain ⟨f, hf⟩ := hS (fun t => y t)
  refine ⟨f, f.2, fun t ht => ?_⟩
  have := congr_fun hf ⟨t, ht⟩
  simpa [R] using this

/-- A space of functions supported on `A` surjects onto `dim` labels of `A`. -/
theorem exists_surj_subset (I : Submodule K (ι → K)) (A : Finset ι)
    (hI : ∀ f ∈ I, ∀ s, s ∉ A → f s = 0) :
    ∃ T1 : Finset ι, T1 ⊆ A ∧ finrank K I ≤ T1.card ∧
      ∀ y : ι → K, ∃ f ∈ I, ∀ t ∈ T1, f t = y t := by
  obtain ⟨T0, hT0, hinj⟩ := exists_small_inj I
  let T1 := T0.filter (· ∈ A)
  have hinj1 : ∀ f ∈ I, (∀ t ∈ T1, f t = 0) → f = 0 := by
    intro f hf h
    apply hinj f hf
    intro t ht
    by_cases hA : t ∈ A
    · exact h t (Finset.mem_filter.2 ⟨ht, hA⟩)
    · exact hI f hf t hA
  have hle : finrank K I ≤ T1.card := by
    let R : I →ₗ[K] (T1 → K) := (resT T1).comp I.subtype
    have hR : Function.Injective R := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      exact Subtype.ext (hinj1 f f.2 fun t ht => by
        have := congr_fun hf ⟨t, ht⟩
        simpa [R] using this)
    have := LinearMap.finrank_le_finrank_of_injective hR
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have hT1 : T1.card ≤ finrank K I := (Finset.card_filter_le _ _).trans hT0
  exact ⟨T1, fun t ht => (Finset.mem_filter.1 ht).2, hle, surj_of_inj I T1 hT1 hinj1⟩

/-- Functions vanishing on `Z`. -/
def vanish (Z : Finset ι) : Submodule K (ι → K) := LinearMap.ker (resT Z)

theorem mem_vanish {Z : Finset ι} {f : ι → K} : f ∈ vanish Z ↔ ∀ z ∈ Z, f z = 0 := by
  simp only [vanish, LinearMap.mem_ker]
  constructor
  · intro h z hz
    exact congr_fun h ⟨z, hz⟩
  · intro h
    funext z
    exact h z z.2

theorem finrank_inf_vanish (E : Submodule K (ι → K)) (Z : Finset ι)
    (hs : ∀ y : ι → K, ∃ f ∈ E, ∀ z ∈ Z, f z = y z) :
    finrank K (E ⊓ vanish Z : Submodule K (ι → K)) + Z.card = finrank K E := by
  have h := finrank_map_add_finrank_inf_ker (resT (K := K) Z) E
  have hmap : E.map (resT Z) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨f, hf, hfy⟩ := hs (fun s => if h : s ∈ Z then y ⟨s, h⟩ else 0)
    refine ⟨f, hf, ?_⟩
    funext z
    simp [hfy z z.2]
  rw [hmap, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  unfold vanish
  omega

/-- Cut a function down to `Z`. -/
def cut (Z : Finset ι) : (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun s => if s ∈ Z then LinearMap.proj s else 0

theorem cut_apply (Z : Finset ι) (f : ι → K) (s : ι) :
    cut Z f s = if s ∈ Z then f s else 0 := by
  unfold cut
  by_cases h : s ∈ Z <;> simp [h]

end Restrict

/-- Vanishing two-rowed minors force rank at most one. -/
theorem finrank_le_one_of_minors {K : Type*} [Field K] {κ : Type*} [Fintype κ]
    (S : Submodule K (κ → K))
    (h : ∀ σ ∈ S, ∀ σ' ∈ S, ∀ j l, σ j * σ' l = σ l * σ' j) : finrank K S ≤ 1 := by
  by_cases h0 : ∀ σ ∈ S, σ = 0
  · rw [(Submodule.eq_bot_iff S).2 h0, finrank_bot]
    omega
  push Not at h0
  obtain ⟨σ, hσ, hne⟩ := h0
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hle : S ≤ K ∙ σ := by
    intro σ' hσ'
    rw [Submodule.mem_span_singleton]
    refine ⟨σ' j / σ j, funext fun l => ?_⟩
    have := h σ hσ σ' hσ' j l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    linear_combination -this
  calc finrank K S ≤ finrank K (K ∙ σ) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton hne

section Model

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- Evaluation at the points of the linear form with coefficients `c`. -/
def evM (P : ι → Fin (r + 1) → K) : (Fin (r + 1) → K) →ₗ[K] (ι → K) where
  toFun c s := ∑ m, c m * P s m
  map_add' c c' := by
    funext s
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext s
    simp [Finset.mul_sum, mul_assoc]

theorem evM_apply (P : ι → Fin (r + 1) → K) (c : Fin (r + 1) → K) (s : ι) :
    evM P c s = ∑ m, c m * P s m := rfl

/-- The linear form with coefficients `c`. -/
def lc (c : Fin (r + 1) → K) : (Fin (r + 1) → K) →ₗ[K] K where
  toFun v := ∑ m, c m * v m
  map_add' v v' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_left_comm]

theorem lc_apply (c v : Fin (r + 1) → K) : lc c v = ∑ m, c m * v m := rfl

theorem lc_P (P : ι → Fin (r + 1) → K) (c : Fin (r + 1) → K) (s : ι) :
    lc c (P s) = evM P c s := rfl

/-- Coordinate evaluations. -/
def G1 (P : ι → Fin (r + 1) → K) : Set (ι → K) := Set.range fun m : Fin (r + 1) => fun s => P s m

/-- Products of two coordinate evaluations. -/
def G2 (P : ι → Fin (r + 1) → K) : Set (ι → K) :=
  Set.range fun mn : Fin (r + 1) × Fin (r + 1) => fun s => P s mn.1 * P s mn.2

theorem mem_span_G1 (P : ι → Fin (r + 1) → K) {f : ι → K} :
    f ∈ span K (G1 P) ↔ ∃ c, evM P c = f := by
  rw [G1, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨c, ?_⟩ <;> rw [← hc] <;> funext s <;>
    simp [evM_apply, Finset.sum_apply]

theorem evM_mul_mem (P : ι → Fin (r + 1) → K) (c c' : Fin (r + 1) → K) :
    evM P c * evM P c' ∈ span K (G2 P) := by
  have : evM P c * evM P c' = ∑ mn : Fin (r + 1) × Fin (r + 1),
      (c mn.1 * c' mn.2) • (fun s => P s mn.1 * P s mn.2) := by
    funext s
    simp only [Pi.mul_apply, evM_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun mn _ => Submodule.smul_mem _ _ (subset_span ⟨mn, rfl⟩)

theorem span_G2_le (P : ι → Fin (r + 1) → K) :
    span K (G2 P) ≤ LinearMap.range (evalQ K P) := by
  rw [span_le]
  rintro _ ⟨⟨m, n⟩, rfl⟩
  refine ⟨QuadraticMap.linMulLin (LinearMap.proj m) (LinearMap.proj n), ?_⟩
  funext s
  simp [QuadraticMap.linMulLin_apply]

theorem finrank_G2_le (P : ι → Fin (r + 1) → K) : finrank K (span K (G2 P)) ≤ h2 K P :=
  Submodule.finrank_mono (span_G2_le P)

variable (P : ι → Fin (r + 1) → K)

theorem G1_sym (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ s m, g (P s m) = P (π s) m) :
    ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ e ∈ G1 P, ∀ s, g (e s) = e (π s) := by
  intro π
  obtain ⟨g, hg⟩ := hsym π
  exact ⟨g, by rintro _ ⟨m, rfl⟩ s; exact hg s m⟩

theorem G2_sym (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ s m, g (P s m) = P (π s) m) :
    ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ e ∈ G2 P, ∀ s, g (e s) = e (π s) := by
  intro π
  obtain ⟨g, hg⟩ := hsym π
  exact ⟨g, by rintro _ ⟨⟨m, n⟩, rfl⟩ s; simp [map_mul, hg]⟩

theorem twist_evM (g : K ≃+* K) (π : Equiv.Perm ι) (hg : ∀ s m, g (P s m) = P (π s) m)
    (c : Fin (r + 1) → K) : ∃ c', evM P c' = fun s => g.symm (evM P c (π s)) :=
  (mem_span_G1 P).1 (span_symm_mem (G1 P) g π (by rintro _ ⟨m, rfl⟩ s; exact hg s m)
    ((mem_span_G1 P).2 ⟨c, rfl⟩))

theorem evM_injective (hspan : span K (Set.range P) = ⊤) : Function.Injective (evM P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have hker : span K (Set.range P) ≤ LinearMap.ker (lc c) := by
    rw [span_le]
    rintro _ ⟨s, rfl⟩
    show lc c (P s) = 0
    rw [lc_P, hc]
    rfl
  rw [hspan] at hker
  funext m
  have := hker (Submodule.mem_top : Pi.single m 1 ∈ ⊤)
  simpa [lc_apply, Pi.single_apply] using this

theorem finrank_G1 (hspan : span K (Set.range P) = ⊤) : finrank K (span K (G1 P)) = r + 1 := by
  have : span K (G1 P) = LinearMap.range (evM P) := by
    ext f
    rw [mem_span_G1, LinearMap.mem_range]
  rw [this, LinearMap.finrank_range_of_inj (evM_injective P hspan), Module.finrank_fin_fun]

/-- Linear general position: a linear form vanishing at `r+1` points is zero. -/
theorem lgp (hspan : span K (Set.range P) = ⊤)
    (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ s m, g (P s m) = P (π s) m)
    (T : Finset ι) (hT : r + 1 ≤ T.card) (c : Fin (r + 1) → K)
    (h : ∀ t ∈ T, evM P c t = 0) : c = 0 :=
  evM_injective P hspan (by
    rw [map_zero]
    exact up_inj (G1 P) (G1_sym P hsym) T (by rw [finrank_G1 P hspan]; exact hT) _
      ((mem_span_G1 P).2 ⟨c, rfl⟩) h)

end Model

section Core

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The pencil multiplication `(p, p') ↦ a p + b p'`. -/
def pencilMap (P : ι → Fin (r + 1) → K) (a b : ι → K) :
    (Fin (r + 1) → K) × (Fin (r + 1) → K) →ₗ[K] (ι → K) :=
  (LinearMap.mulLeft K a ∘ₗ evM P ∘ₗ LinearMap.fst K _ _) +
    (LinearMap.mulLeft K b ∘ₗ evM P ∘ₗ LinearMap.snd K _ _)

theorem pencilMap_apply (P : ι → Fin (r + 1) → K) (a b : ι → K)
    (x : (Fin (r + 1) → K) × (Fin (r + 1) → K)) :
    pencilMap P a b x = a * evM P x.1 + b * evM P x.2 := rfl

/-- **Core step.** For two vertices `j ≠ l` and a set `T` of `r-γ-1` other vertices containing
`C ∪ {i}`, there is a pencil syzygy `x_j p + x_l p' = 0` with `p, p'` vanishing on `C` and
`p'(i) = 1`. -/
theorem core (P : ι → Fin (r + 1) → K) (hspan : span K (Set.range P) = ⊤)
    (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ s m, g (P s m) = P (π s) m)
    {γ : ℕ} (hE2 : finrank K (span K (G2 P)) ≤ 2 * r + 1 + γ)
    (hd : 2 * r + 2 * γ + 3 ≤ Fintype.card ι)
    (B : Finset ι) (hB : B.card = r + 1) (X : ι → Fin (r + 1) → K)
    (hX : ∀ b ∈ B, ∀ b' ∈ B, evM P (X b) b' = if b' = b then 1 else 0)
    (j l : ι) (hj : j ∈ B) (hl : l ∈ B) (hjl : j ≠ l)
    (T : Finset ι) (hTZ : T ⊆ (B.erase j).erase l) (hT : T.card + γ + 1 = r)
    (C : Finset ι) (i : ι) (hCT : C ⊆ T) (hiT : i ∈ T) (hiC : i ∉ C) :
    ∃ c c' : Fin (r + 1) → K, evM P (X j) * evM P c + evM P (X l) * evM P c' = 0 ∧
      (∀ x ∈ C, evM P c x = 0 ∧ evM P c' x = 0) ∧ evM P c' i = 1 := by
  classical
  set Z := (B.erase j).erase l with hZdef
  have hmemZ : ∀ z, z ∈ Z ↔ z ≠ l ∧ z ≠ j ∧ z ∈ B := by
    intro z
    simp [hZdef]
  have hZB : Z ⊆ B := fun z hz => ((hmemZ z).1 hz).2.2
  have hjZ : j ∉ Z := fun h => ((hmemZ j).1 h).2.1 rfl
  have hlZ : l ∉ Z := fun h => ((hmemZ l).1 h).1 rfl
  have hZcard : Z.card + 2 = r + 1 := by
    have h1 := Finset.card_erase_of_mem hj
    have h2 : l ∈ B.erase j := Finset.mem_erase.2 ⟨hjl.symm, hl⟩
    have h3 := Finset.card_erase_of_mem h2
    have h4 : 2 ≤ B.card := Finset.one_lt_card.2 ⟨j, hj, l, hl, hjl⟩
    rw [hZdef]
    omega
  have hTle : T.card ≤ Z.card := Finset.card_le_card hTZ
  have hxjB : ∀ b ∈ B, evM P (X j) b = if b = j then 1 else 0 := fun b hb => hX j hj b hb
  have hxlB : ∀ b ∈ B, evM P (X l) b = if b = l then 1 else 0 := fun b hb => hX l hl b hb
  have hxjZ : ∀ z ∈ Z, evM P (X j) z = 0 := fun z hz => by
    rw [hxjB z (hZB hz), if_neg ((hmemZ z).1 hz).2.1]
  have hxlZ : ∀ z ∈ Z, evM P (X l) z = 0 := fun z hz => by
    rw [hxlB z (hZB hz), if_neg ((hmemZ z).1 hz).1]
  have hxjj : evM P (X j) j = 1 := by rw [hxjB j hj, if_pos rfl]
  have hxll : evM P (X l) l = 1 := by rw [hxlB l hl, if_pos rfl]
  have hxjl : evM P (X j) l = 0 := by rw [hxjB l hl, if_neg hjl.symm]
  have LGP := lgp P hspan hsym
  -- (L4) multiplication by `x_j` is injective on linear forms
  have L4 : ∀ c, evM P (X j) * evM P c = 0 → c = 0 := by
    intro c hc
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun s => evM P (X j) s ≠ 0)
    rw [Finset.card_univ] at hsplit
    have hS : r + 1 ≤ (Finset.univ.filter fun s => evM P (X j) s ≠ 0).card := by
      by_contra hlt
      push Not at hlt
      have hcomp : r + 1 ≤ (Finset.univ.filter fun s => ¬ evM P (X j) s ≠ 0).card := by omega
      have := LGP _ hcomp (X j) (fun t ht => by simpa using (Finset.mem_filter.1 ht).2)
      have h1 := hxjj
      rw [this, map_zero] at h1
      exact zero_ne_one h1
    apply LGP _ hS c
    intro t ht
    have h1 := congr_fun hc t
    simp only [Pi.mul_apply, Pi.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Finset.mem_filter.1 ht).2
  -- (L3) outside `Z`, `x_j` and `x_l` do not both vanish
  have L3 : ∀ y, y ∉ Z → evM P (X j) y ≠ 0 ∨ evM P (X l) y ≠ 0 := by
    intro y hy
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    by_cases hyj : y = j
    · rw [hyj, hxjj] at h1
      exact one_ne_zero h1
    by_cases hyl : y = l
    · rw [hyl, hxll] at h2
      exact one_ne_zero h2
    have hyB : y ∉ B.erase j := fun h => hy ((hmemZ y).2 ⟨hyl, hyj, Finset.mem_of_mem_erase h⟩)
    have hcard : r + 1 ≤ (insert y (B.erase j)).card := by
      rw [Finset.card_insert_of_notMem hyB, Finset.card_erase_of_mem hj, hB]
      omega
    have := LGP _ hcard (X j) (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact h1
      · rw [hxjB t (Finset.mem_of_mem_erase ht), if_neg (Finset.ne_of_mem_erase ht)])
    have h3 := hxjj
    rw [this, map_zero] at h3
    exact zero_ne_one h3
  -- (L2) a linear form vanishing on `Z` lies in the pencil
  have L2 : ∀ c, (∀ z ∈ Z, evM P c z = 0) → c = evM P c j • X j + evM P c l • X l := by
    intro c hc
    rw [← sub_eq_zero]
    apply LGP B (by omega)
    intro b hb
    simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hxjB b hb, hxlB b hb]
    by_cases hbj : b = j
    · rw [if_pos hbj, if_neg (fun h => hjl (hbj ▸ h)), hbj]
      ring
    by_cases hbl : b = l
    · rw [if_neg hbj, if_pos hbl, hbl]
      ring
    · rw [if_neg hbj, if_neg hbl, hc b ((hmemZ b).2 ⟨hbl, hbj, hb⟩)]
      ring
  -- the pencil map and the dimension of its kernel
  let Λ := pencilMap P (evM P (X j)) (evM P (X l))
  have hΛ : ∀ x, Λ x = evM P (X j) * evM P x.1 + evM P (X l) * evM P x.2 := fun x => rfl
  have hrange : LinearMap.range Λ ≤ span K (G2 P) ⊓ vanish Z := by
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, mem_vanish.2 fun z hz => ?_⟩
    · rw [hΛ]
      exact add_mem (evM_mul_mem P _ _) (evM_mul_mem P _ _)
    · rw [hΛ]
      simp [hxjZ z hz, hxlZ z hz]
  have hsurjZ : ∀ y : ι → K, ∃ f ∈ span K (G2 P), ∀ z ∈ Z, f z = y z := by
    intro y
    refine ⟨∑ z ∈ Z, y z • (evM P (X z) * evM P (X z)), Submodule.sum_mem _ fun z _ =>
      Submodule.smul_mem _ _ (evM_mul_mem P _ _), fun z hz => ?_⟩
    rw [Finset.sum_apply, Finset.sum_eq_single z]
    · simp [hX z (hZB hz) z (hZB hz)]
    · intro b hb hbz
      simp [hX b (hZB hb) z (hZB hz), Ne.symm hbz]
    · intro h
      exact absurd hz h
  have hdimE2 := finrank_inf_vanish (span K (G2 P)) Z hsurjZ
  have hA0 : r ≤ finrank K (LinearMap.ker Λ) + γ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Λ
    rw [Module.finrank_prod, Module.finrank_fin_fun] at h1
    have h2 := Submodule.finrank_mono hrange
    omega
  -- the second component cut to `Z`
  have hx0 : ((-X l, X j) : (Fin (r + 1) → K) × (Fin (r + 1) → K)) ∈ LinearMap.ker Λ := by
    rw [LinearMap.mem_ker, hΛ]
    funext s
    simp only [map_neg, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply]
    ring
  let ρ : LinearMap.ker Λ →ₗ[K] (ι → K) :=
    cut Z ∘ₗ evM P ∘ₗ LinearMap.snd K _ _ ∘ₗ (LinearMap.ker Λ).subtype
  have hρ : ∀ x : LinearMap.ker Λ, ρ x = cut Z (evM P x.1.2) := fun x => rfl
  have hker : LinearMap.ker ρ ≤ K ∙ (⟨_, hx0⟩ : LinearMap.ker Λ) := by
    rintro ⟨⟨c, c'⟩, hcc⟩ hx
    have hΛc : evM P (X j) * evM P c + evM P (X l) * evM P c' = 0 := LinearMap.mem_ker.1 hcc
    have hc'Z : ∀ z ∈ Z, evM P c' z = 0 := by
      intro z hz
      have := congr_fun (LinearMap.mem_ker.1 hx) z
      rw [hρ, cut_apply, if_pos hz] at this
      exact this
    have hc'l : evM P c' l = 0 := by
      have := congr_fun hΛc l
      simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, hxjl, hxll] at this
      simpa using this
    have hc' := L2 c' hc'Z
    rw [hc'l, zero_smul, add_zero] at hc'
    have hc : c = -(evM P c' j • X l) := by
      rw [eq_neg_iff_add_eq_zero]
      apply L4
      funext s
      have h := congr_fun hΛc s
      have h' : evM P c' s = evM P c' j * evM P (X j) s := by
        conv_lhs => rw [hc']
        simp
      simp only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply] at h ⊢
      rw [map_add, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h'] at h
      linear_combination h
    rw [Submodule.mem_span_singleton]
    refine ⟨evM P c' j, ?_⟩
    apply Subtype.ext
    show evM P c' j • ((-X l, X j) : (Fin (r + 1) → K) × (Fin (r + 1) → K)) = (c, c')
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst]
      rw [hc, smul_neg]
    · simp only [Prod.smul_snd]
      exact hc'.symm
  let I := LinearMap.range ρ
  have hIZ : ∀ f ∈ I, ∀ s, s ∉ Z → f s = 0 := by
    rintro _ ⟨x, rfl⟩ s hs
    rw [hρ, cut_apply, if_neg hs]
  have hIdim : r ≤ finrank K I + γ + 1 := by
    have h1 : finrank K I + finrank K (LinearMap.ker ρ) = finrank K (LinearMap.ker Λ) :=
      LinearMap.finrank_range_add_finrank_ker ρ
    have h2 := Submodule.finrank_mono hker
    have h3 : finrank K (K ∙ (⟨_, hx0⟩ : LinearMap.ker Λ)) ≤ 1 := by
      have := finrank_span_le_card (R := K) ({⟨_, hx0⟩} : Set (LinearMap.ker Λ))
      simpa using this
    omega
  obtain ⟨T1, hT1Z, hT1card, hT1surj⟩ := exists_surj_subset I Z hIZ
  have hTT1 : T.card ≤ T1.card := by omega
  -- twisting by a permutation fixing `j, l` fixes `x_j, x_l`
  have hfix : ∀ π : Equiv.Perm ι, (∀ x, x ∉ Z → π x = x) → ∀ g : K ≃+* K,
      (∀ s m, g (P s m) = P (π s) m) →
      ∀ a ∈ B, a ∉ Z → ∀ s, g.symm (evM P (X a) (π s)) = evM P (X a) s := by
    intro π hπ g hg a ha haZ
    obtain ⟨c, hc⟩ := twist_evM P g π hg (X a)
    have hcB : c = X a := by
      rw [← sub_eq_zero]
      apply LGP B (by omega)
      intro b hb
      rw [map_sub, Pi.sub_apply, sub_eq_zero, hc]
      have hπb : π b ∈ B := by
        by_cases hbZ : b ∈ Z
        · exact hZB (perm_mem_of_within hπ hbZ)
        · rw [hπ b hbZ]
          exact hb
      show g.symm (evM P (X a) (π b)) = evM P (X a) b
      rw [hX a ha (π b) hπb, hX a ha b hb]
      have hiff : π b = a ↔ b = a := by
        constructor
        · intro h
          rw [← hπ a haZ] at h
          exact π.injective h
        · intro h
          rw [h]
          exact hπ a haZ
      by_cases hba : b = a
      · rw [if_pos (hiff.2 hba), if_pos hba, map_one]
      · rw [if_neg (fun h => hba (hiff.1 h)), if_neg hba, map_zero]
    intro s
    have := congr_fun hc s
    rw [hcB] at this
    exact this.symm
  -- surjectivity onto `T` by symmetry
  have htrans : ∀ y : ι → K, ∃ c c' : Fin (r + 1) → K,
      evM P (X j) * evM P c + evM P (X l) * evM P c' = 0 ∧ ∀ t ∈ T, evM P c' t = y t := by
    intro y
    obtain ⟨π, hπT, hπZ⟩ := exists_perm_into_within Z T T1 hTZ hT1Z hTT1
    obtain ⟨g, hg⟩ := hsym π
    obtain ⟨f, hfI, hf⟩ := hT1surj (fun s => g (y (π.symm s)))
    obtain ⟨⟨⟨c₁, c₁'⟩, hx⟩, rfl⟩ := LinearMap.mem_range.1 hfI
    obtain ⟨c₂, hc₂⟩ := twist_evM P g π hg c₁
    obtain ⟨c₂', hc₂'⟩ := twist_evM P g π hg c₁'
    have hx' : evM P (X j) * evM P c₁ + evM P (X l) * evM P c₁' = 0 := LinearMap.mem_ker.1 hx
    refine ⟨c₂, c₂', ?_, fun t ht => ?_⟩
    · funext s
      have h0 := congr_fun hx' (π s)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at h0 ⊢
      have e1 : evM P c₂ s = g.symm (evM P c₁ (π s)) := congr_fun hc₂ s
      have e2 : evM P c₂' s = g.symm (evM P c₁' (π s)) := congr_fun hc₂' s
      rw [e1, e2, ← hfix π hπZ g hg j hj hjZ s, ← hfix π hπZ g hg l hl hlZ s,
        ← map_mul, ← map_mul, ← map_add, h0, map_zero]
    · have h1 := hf (π t) (hπT t ht)
      rw [hρ, cut_apply, if_pos (hT1Z (hπT t ht))] at h1
      simp only [Equiv.symm_apply_apply] at h1
      have e2 : evM P c₂' t = g.symm (evM P c₁' (π t)) := congr_fun hc₂' t
      rw [e2, h1, RingEquiv.symm_apply_apply]
  -- the final choice
  obtain ⟨c, c', hcc, hc'⟩ := htrans (Pi.single i 1)
  refine ⟨c, c', hcc, fun x hx => ?_, by simpa using hc' i hiT⟩
  have hxT : x ∈ T := hCT hx
  have hxi : x ≠ i := fun h => hiC (h ▸ hx)
  obtain ⟨e, e', hee, he'⟩ := htrans (Pi.single x 1)
  have hc'x : evM P c' x = 0 := by
    rw [hc' x hxT]
    simp [hxi]
  have he'x : evM P e' x = 1 := by
    rw [he' x hxT]
    simp
  let D := evM P c' * evM P e - evM P c * evM P e'
  have hDmem : D ∈ span K (G2 P) := sub_mem (evM_mul_mem P _ _) (evM_mul_mem P _ _)
  have hDY : ∀ y, y ∉ Z → D y = 0 := by
    intro y hy
    have e1 := congr_fun hcc y
    have e2 := congr_fun hee y
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at e1 e2
    show evM P c' y * evM P e y - evM P c y * evM P e' y = 0
    rcases L3 y hy with h | h
    · have : evM P (X j) y * (evM P c' y * evM P e y - evM P c y * evM P e' y) = 0 := by
        linear_combination (-(evM P e' y)) * e1 + (evM P c' y) * e2
      exact (mul_eq_zero.1 this).resolve_left h
    · have : evM P (X l) y * (evM P c' y * evM P e y - evM P c y * evM P e' y) = 0 := by
        linear_combination (evM P e y) * e1 - (evM P c y) * e2
      exact (mul_eq_zero.1 this).resolve_left h
  have hDT : ∀ t ∈ (T.erase i).erase x, D t = 0 := by
    intro t ht
    have htT : t ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
    have hti : t ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
    have htx : t ≠ x := Finset.ne_of_mem_erase ht
    show evM P c' t * evM P e t - evM P c t * evM P e' t = 0
    rw [hc' t htT, he' t htT]
    simp [hti, htx]
  have hS : 2 * r + 1 + γ ≤ (Zᶜ ∪ (T.erase i).erase x).card := by
    have hdisj : Disjoint Zᶜ ((T.erase i).erase x) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      exact (Finset.mem_compl.1 ht) (hTZ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht')))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl]
    have h2 : 1 < T.card := Finset.one_lt_card.2 ⟨i, hiT, x, hxT, Ne.symm hxi⟩
    have h1 : ((T.erase i).erase x).card + 2 = T.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxi, hxT⟩), Finset.card_erase_of_mem hiT]
      omega
    have hZle : Z.card ≤ Fintype.card ι := Finset.card_le_univ Z
    omega
  have hD0 : D = 0 := up_inj (G2 P) (G2_sym P hsym) _ (hE2.trans hS) D hDmem (fun t ht => by
    rcases Finset.mem_union.1 ht with h | h
    · exact hDY t (Finset.mem_compl.1 h)
    · exact hDT t h)
  have := congr_fun hD0 x
  change evM P c' x * evM P e x - evM P c x * evM P e' x = 0 at this
  rw [hc'x, he'x] at this
  refine ⟨?_, hc'x⟩
  linear_combination -this

end Core

section Main

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem polar_linMulLin {M : Type*} [AddCommGroup M] [Module K M] (f g : M →ₗ[K] K) (x y : M) :
    QuadraticMap.polar (QuadraticMap.linMulLin f g) x y = f x * g y + f y * g x := by
  simp only [QuadraticMap.polar, QuadraticMap.linMulLin_apply, map_add]
  ring

/-- **Lemma `tangent`, dimension bound.** After projecting a fully symmetric spanning set of `d`
points in `P^r` with `h_Γ(2) ≤ 2r+1+γ`, `d ≥ 2r+2γ+3`, from `r-u` of them (`u ≥ γ+2`), the
quadrics through the projected points have tangent space of dimension `≤ 2` (projective dimension
`≤ 1`) at every other point, and that point is not projected to zero. -/
theorem finrank_tang_le_two (P : ι → Fin (r + 1) → K) (hspan : span K (Set.range P) = ⊤)
    (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ s m, g (P s m) = P (π s) m)
    {γ u : ℕ} (hh2 : h2 K P ≤ 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ Fintype.card ι)
    (C : Finset ι) (hC : C.card + u = r) (hu : γ + 2 ≤ u) (i : ι) (hi : i ∉ C) :
    finrank K (tang K (projSet (K := K) P (C : Set ι)) i) ≤ 2 ∧ projSet (K := K) P (C : Set ι) i ≠ 0 := by
  classical
  have hE2 : finrank K (span K (G2 P)) ≤ 2 * r + 1 + γ := (finrank_G2_le P).trans hh2
  have LGP := lgp P hspan hsym
  -- vertices `B ⊇ C ∪ {i}`
  obtain ⟨B, hCB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (insert i C))
    (n := r + 1) (by rw [Finset.card_insert_of_notMem hi]; omega)
    (by rw [Finset.card_univ]; omega)
  have hiB : i ∈ B := hCB (Finset.mem_insert_self i C)
  have hCB' : ∀ x ∈ C, x ∈ B := fun x hx => hCB (Finset.mem_insert_of_mem hx)
  -- the dual basis of the vertices
  have hsurjB := surj_of_inj (span K (G1 P)) B (by rw [finrank_G1 P hspan, hB])
    (fun f hf h => by
      obtain ⟨c, rfl⟩ := (mem_span_G1 P).1 hf
      rw [LGP B (by omega) c h, map_zero])
  have hX0 : ∀ b, ∃ c : Fin (r + 1) → K, ∀ b' ∈ B, evM P c b' = if b' = b then 1 else 0 := by
    intro b
    obtain ⟨f, hf, hfy⟩ := hsurjB (Pi.single b 1)
    obtain ⟨c, rfl⟩ := (mem_span_G1 P).1 hf
    exact ⟨c, fun b' hb' => by rw [hfy b' hb', Pi.single_apply]⟩
  choose X hX using hX0
  -- descending linear forms to the quotient
  set U := span K (P '' (C : Set ι)) with hU
  have hdesc : ∀ c : Fin (r + 1) → K, (∀ x ∈ C, evM P c x = 0) → U ≤ LinearMap.ker (lc c) := by
    intro c hc
    rw [hU, span_le]
    rintro _ ⟨x, hx, rfl⟩
    show lc c (P x) = 0
    rw [lc_P]
    exact hc x hx
  have hXC : ∀ b ∈ B, b ∉ C → ∀ x ∈ C, evM P (X b) x = 0 := by
    intro b _ hbC x hx
    rw [hX b x (hCB' x hx), if_neg (fun h => hbC (by rw [← h]; exact hx))]
  set Q := projSet (K := K) P (C : Set ι) with hQ
  have hQs : ∀ s, Q s = U.mkQ (P s) := fun s => rfl
  -- the projected point is nonzero
  have hne : Q i ≠ 0 := by
    intro h0
    have h1 := congr_arg (U.liftQ (lc (X i)) (hdesc _ (hXC i hiB hi))) h0
    rw [hQs, Submodule.mkQ_apply, Submodule.liftQ_apply, map_zero, lc_P, hX i i hiB,
      if_pos rfl] at h1
    exact one_ne_zero h1
  refine ⟨?_, hne⟩
  -- the other vertices
  set R := B \ insert i C with hR
  have hRB : ∀ b ∈ R, b ∈ B ∧ b ∉ C ∧ b ≠ i := fun b hb =>
    ⟨(Finset.mem_sdiff.1 hb).1, fun h => (Finset.mem_sdiff.1 hb).2 (Finset.mem_insert_of_mem h),
      fun h => (Finset.mem_sdiff.1 hb).2 (by rw [h]; exact Finset.mem_insert_self i C)⟩
  -- one linear condition on the tangent space for each pair of other vertices
  have hpair : ∀ j ∈ R, ∀ l ∈ R, j ≠ l → ∃ α : K, ∀ τ : Fin (r + 1) → K,
      U.mkQ τ ∈ tang K Q i → α * lc (X j) τ + lc (X l) τ = 0 := by
    intro j hj l hl hjl
    obtain ⟨hjB, hjC, hji⟩ := hRB j hj
    obtain ⟨hlB, hlC, hli⟩ := hRB l hl
    have hsub : insert i C ⊆ (B.erase j).erase l := by
      intro x hx
      have hxj : x ≠ j := fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hx)
      have hxl : x ≠ l := fun h => (Finset.mem_sdiff.1 hl).2 (h ▸ hx)
      exact Finset.mem_erase.2 ⟨hxl, Finset.mem_erase.2 ⟨hxj, hCB hx⟩⟩
    have hZcard : ((B.erase j).erase l).card + 2 = r + 1 := by
      have h1 := Finset.card_erase_of_mem hjB
      have h3 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hjl, hlB⟩)
      have h4 : 2 ≤ B.card := Finset.one_lt_card.2 ⟨j, hjB, l, hlB, hjl⟩
      omega
    obtain ⟨T, hCT, hTZ, hT⟩ := Finset.exists_subsuperset_card_eq hsub (n := r - γ - 1)
      (by rw [Finset.card_insert_of_notMem hi]; omega) (by omega)
    obtain ⟨c, c', hcc, hcC, hc'i⟩ := core P hspan hsym hE2 hd B hB X (fun b _ => hX b)
      j l hjB hlB hjl T hTZ (by omega) C i (fun x hx => hCT (Finset.mem_insert_of_mem hx))
      (hCT (Finset.mem_insert_self i C)) hi
    refine ⟨evM P c i, fun τ hτ => ?_⟩
    let Lj := U.liftQ (lc (X j)) (hdesc _ (hXC j hjB hjC))
    let Ll := U.liftQ (lc (X l)) (hdesc _ (hXC l hlB hlC))
    let Lc := U.liftQ (lc c) (hdesc _ fun x hx => (hcC x hx).1)
    let Lc' := U.liftQ (lc c') (hdesc _ fun x hx => (hcC x hx).2)
    have hq : ∀ s, (QuadraticMap.linMulLin Lj Lc + QuadraticMap.linMulLin Ll Lc') (Q s) = 0 := by
      intro s
      have := congr_fun hcc s
      rw [hQs, QuadraticMap.add_apply, QuadraticMap.linMulLin_apply,
        QuadraticMap.linMulLin_apply]
      simp only [Lj, Ll, Lc, Lc', Submodule.mkQ_apply, Submodule.liftQ_apply]
      show evM P (X j) s * evM P c s + evM P (X l) s * evM P c' s = 0
      simpa using this
    have hpol := hτ _ hq
    rw [hQs, QuadraticMap.coeFn_add, QuadraticMap.polar_add, polar_linMulLin,
      polar_linMulLin] at hpol
    simp only [Lj, Ll, Lc, Lc', Submodule.mkQ_apply, Submodule.liftQ_apply, lc_P] at hpol
    rw [hX j i hiB, if_neg (Ne.symm hji), hX l i hiB, if_neg (Ne.symm hli), hc'i] at hpol
    linear_combination hpol
  -- the coordinates of the other vertices
  let Θ : ((Fin (r + 1) → K) ⧸ U) →ₗ[K] (R → K) :=
    LinearMap.pi fun b : R => U.liftQ (lc (X b)) (hdesc _ (hXC b (hRB b b.2).1 (hRB b b.2).2.1))
  have hΘ : ∀ τ (b : R), Θ (U.mkQ τ) b = lc (X b) τ := fun τ b => rfl
  have hsplit : finrank K ((tang K Q i).map Θ) +
      finrank K (tang K Q i ⊓ LinearMap.ker Θ : Submodule K _) = finrank K (tang K Q i) :=
    finrank_map_add_finrank_inf_ker Θ (tang K Q i)
  have hmap : finrank K ((tang K Q i).map Θ) ≤ 1 := by
    apply finrank_le_one_of_minors
    rintro _ ⟨τ1, hτ1, rfl⟩ _ ⟨τ2, hτ2, rfl⟩ j l
    obtain ⟨τ1, rfl⟩ := Submodule.mkQ_surjective U τ1
    obtain ⟨τ2, rfl⟩ := Submodule.mkQ_surjective U τ2
    simp only [hΘ]
    by_cases hjl : (j : ι) = l
    · rw [hjl]
    · obtain ⟨α, hα⟩ := hpair j j.2 l l.2 hjl
      have e1 := hα τ1 hτ1
      have e2 := hα τ2 hτ2
      linear_combination lc (X j) τ1 * e2 - lc (X j) τ2 * e1
  -- vertex functionals separate points
  have hsepB : ∀ v : Fin (r + 1) → K, (∀ b ∈ B, lc (X b) v = 0) → v = 0 := by
    let lcB : (Fin (r + 1) → K) →ₗ[K] (B → K) := LinearMap.pi fun b : B => lc (X b)
    have hsurj : Function.Surjective lcB := by
      intro y
      refine ⟨∑ b : B, y b • P b, funext fun b => ?_⟩
      show lc (X b) (∑ b' : B, y b' • P b') = y b
      rw [map_sum]
      simp only [map_smul, lc_P, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · rw [hX b b b.2, if_pos rfl, mul_one]
      · intro b' _ hb'
        rw [hX b b' b'.2, if_neg (fun h => hb' (Subtype.ext h)), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ b) h
    have hdim : finrank K (Fin (r + 1) → K) = finrank K (B → K) := by
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hB]
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
    intro v hv
    apply hinj
    rw [map_zero]
    funext b
    exact hv b b.2
  have hker : finrank K (tang K Q i ⊓ LinearMap.ker Θ : Submodule K _) ≤ 1 := by
    have hle : tang K Q i ⊓ LinearMap.ker Θ ≤ K ∙ U.mkQ (P i) := by
      rintro τ' ⟨-, hτ'⟩
      obtain ⟨τ, rfl⟩ := Submodule.mkQ_surjective U τ'
      have h0 : ∀ b ∈ R, lc (X b) τ = 0 := fun b hb =>
        congr_fun (LinearMap.mem_ker.1 hτ') ⟨b, hb⟩
      have hw : τ - lc (X i) τ • P i - ∑ x ∈ C, lc (X x) τ • P x = 0 := by
        apply hsepB
        intro b hb
        simp only [map_sub, map_smul, map_sum, lc_P, smul_eq_mul]
        have hsum : ∑ x ∈ C, lc (X x) τ * evM P (X b) x =
            if b ∈ C then lc (X b) τ else 0 := by
          by_cases hbC : b ∈ C
          · rw [if_pos hbC, Finset.sum_eq_single b]
            · rw [hX b b hb, if_pos rfl, mul_one]
            · intro x hx hxb
              rw [hX b x (hCB' x hx), if_neg hxb, mul_zero]
            · intro h
              exact absurd hbC h
          · rw [if_neg hbC]
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [hX b x (hCB' x hx), if_neg (fun h => hbC (by rw [← h]; exact hx)), mul_zero]
        rw [hsum, hX b i hiB]
        by_cases hbi : b = i
        · rw [if_pos hbi.symm, if_neg (fun h => hi (by rw [← hbi]; exact h)), hbi]
          ring
        by_cases hbC : b ∈ C
        · rw [if_neg (Ne.symm hbi), if_pos hbC]
          ring
        · have hbR : b ∈ R := Finset.mem_sdiff.2 ⟨hb, fun h => by
            rcases Finset.mem_insert.1 h with h | h
            · exact hbi h
            · exact hbC h⟩
          rw [if_neg (Ne.symm hbi), if_neg hbC, h0 b hbR]
          ring
      have hτeq : τ = lc (X i) τ • P i + ∑ x ∈ C, lc (X x) τ • P x := by
        rw [sub_sub, sub_eq_zero] at hw
        exact hw
      rw [Submodule.mem_span_singleton]
      refine ⟨lc (X i) τ, ?_⟩
      conv_rhs => rw [hτeq]
      rw [map_add, map_sum]
      have hz : ∑ x ∈ C, U.mkQ (lc (X x) τ • P x) = 0 := Finset.sum_eq_zero fun x hx => by
        have : U.mkQ (P x) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact subset_span ⟨x, hx, rfl⟩
        rw [map_smul, this, smul_zero]
      rw [hz, add_zero, map_smul]
    calc finrank K (tang K Q i ⊓ LinearMap.ker Θ : Submodule K _)
        ≤ finrank K (K ∙ U.mkQ (P i)) := Submodule.finrank_mono hle
      _ ≤ 1 := by
        have hne' : U.mkQ (P i) ≠ 0 := hne
        exact (finrank_span_singleton hne').le
  omega

/-- **Lemma `tangent`, consequence.** `h_{Γ_u}(2) ≤ h_{Γ_{u-1}}(2) + 2`, i.e. `γ_u ≤ γ_{u-1}`. -/
theorem h2_projSet_le (P : ι → Fin (r + 1) → K) (h2K : (2 : K) ≠ 0)
    (hspan : span K (Set.range P) = ⊤)
    (hsym : ∀ π : Equiv.Perm ι, ∃ g : K ≃+* K, ∀ s m, g (P s m) = P (π s) m)
    {γ u : ℕ} (hh2 : h2 K P ≤ 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ Fintype.card ι)
    (C : Finset ι) (hC : C.card + u = r) (hu : γ + 2 ≤ u) (i : ι) (hi : i ∉ C) :
    h2 K (projSet (K := K) P (C : Set ι)) ≤ h2 K (proj (K := K) (projSet (K := K) P (C : Set ι)) i) + 2 := by
  obtain ⟨h1, hne⟩ := finrank_tang_le_two P hspan hsym hh2 hd C hC hu i hi
  rw [h2_eq_h2_proj_add_tang h2K _ i hne]
  omega

end Main

end Castelnuovo
