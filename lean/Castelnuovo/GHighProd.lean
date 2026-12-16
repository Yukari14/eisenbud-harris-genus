import Castelnuovo.QSecBasic

/-!
# Genus paper, §3 (`secD_high.tex`): symmetric position under `A_d` and the product bound

* `AltSym U`: every even permutation of `Γ` is the permutation of a symmetry preserving `U`
  (symmetric position in the sense of the paper: the Galois image contains `A_d`).
* `AltSym.pow`: the Veronese re-embedding `W ↦ W^a` keeps this symmetry.
* `finrank_van_alt`: uniform columns for every set `Q` of points, when `d ≥ 3`.
* `prod_bound` (`(eq:high-prod)`, `[Q, §1]`): `dim AB ≥ min(d, dim A + dim B − 1)` for symmetric
  `A, B` containing `1`.
* `hilb W i = dim W^i`, with `hilb_mono`, `hilb_le`, `hilb_prod`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Castelnuovo.GHigh

open Module Castelnuovo.Q Castelnuovo.Q.Sec

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Symmetric position with monodromy containing the alternating group. -/
def AltSym (U : Submodule L (Γ → L)) : Prop :=
  ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.mapS U = U

/-- The Hilbert function `h_i = dim W^i`, as an integer. -/
noncomputable def hilb (W : Submodule L (Γ → L)) (i : ℕ) : ℤ := (finrank L ↥(W ^ i) : ℤ)

/-! ### Powers -/

theorem mapS_pow (g : Symm L Γ) (U : Submodule L (Γ → L)) {a : ℕ} (ha : 1 ≤ a) :
    g.mapS (U ^ a) = g.mapS U ^ a := by
  induction a, ha using Nat.le_induction with
  | base => rw [pow_one, pow_one]
  | succ n hn ih => rw [pow_succ, pow_succ, mapS_mul, ih]

theorem AltSym.pow {W : Submodule L (Γ → L)} (hW : AltSym W) {a : ℕ} (ha : 1 ≤ a) :
    AltSym (W ^ a) := fun π hπ => by
  obtain ⟨g, hgπ, hgW⟩ := hW π hπ
  exact ⟨g, hgπ, by rw [mapS_pow g W ha, hgW]⟩

theorem one_mem_pow {W : Submodule L (Γ → L)} (h1 : (1 : Γ → L) ∈ W) (a : ℕ) :
    (1 : Γ → L) ∈ W ^ a := by
  simpa using Submodule.pow_mem_pow (M := W) h1 a

theorem pow_mono {W : Submodule L (Γ → L)} (h1 : (1 : Γ → L) ∈ W) :
    Monotone (fun i : ℕ => W ^ i) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h1' : (1 : Submodule L (Γ → L)) ≤ W := Submodule.one_le.2 h1
  calc W ^ i = W ^ i * 1 := (mul_one _).symm
    _ ≤ W ^ i * W := mul_le_mul' le_rfl h1'
    _ = W ^ (i + 1) := (pow_succ _ _).symm

theorem finrank_le_card (U : Submodule L (Γ → L)) : finrank L U ≤ Fintype.card Γ := by
  simpa using Submodule.finrank_le U

theorem one_le_finrank {U : Submodule L (Γ → L)} [Nonempty Γ] (h1 : (1 : Γ → L) ∈ U) :
    1 ≤ finrank L U := by
  have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  rwa [finrank_span_singleton one_ne_zero] at this

/-! ### Uniform columns -/

/-- Rank–nullity for a submodule. -/
theorem finrank_map_add_inf_ker' {M N : Type*} [AddCommGroup M] [Module L M]
    [FiniteDimensional L M] [AddCommGroup N] [Module L N] [FiniteDimensional L N]
    (f : M →ₗ[L] N) (U : Submodule L M) :
    finrank L (U.map f) + finrank L ↥(U ⊓ LinearMap.ker f) = finrank L U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : finrank L ↥((LinearMap.ker f).comap U.subtype) =
      finrank L ↥(U ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  omega

/-- If all sets of the same size impose the same number of conditions, a set imposes
`min(|Q|, dim U)` conditions. -/
theorem uniform_of_sizes (U : Submodule L (Γ → L))
    (h : ∀ Q Q' : Finset Γ, Q.card = Q'.card → finrank L (van U Q) = finrank L (van U Q'))
    (Q : Finset Γ) :
    finrank L U = finrank L (van U Q) + min Q.card (finrank L U) := by
  have key := rk_eq_min (fun q : Γ => (LinearMap.proj q : (Γ → L) →ₗ[L] L)) U Finset.univ
    (fun Q1 Q2 _ _ hc => h Q1 Q2 hc) (Finset.subset_univ Q)
  change finrank L U = finrank L (van U Q) +
    min Q.card (finrank L U - finrank L (van U Finset.univ)) at key
  rwa [van_univ, finrank_bot, Nat.sub_zero] at key

theorem map_swap_eq {Q : Finset Γ} {a b : Γ} (h : a ∈ Q ↔ b ∈ Q) :
    Q.map (Equiv.swap a b).toEmbedding = Q := by
  ext y
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne y a with rfl | hya
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne y b with rfl | hyb
  · rw [Equiv.swap_apply_right]; exact h
  · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

/-- For `d ≥ 3`, two sets of the same size are exchanged by an even permutation. -/
theorem exists_alt_map (hd : 3 ≤ Fintype.card Γ) (Q Q' : Finset Γ) (hc : Q.card = Q'.card) :
    ∃ π ∈ alternatingGroup Γ, Q.map π.toEmbedding = Q' := by
  obtain ⟨π, hπ, -⟩ :=
    exists_perm_map Finset.univ Q Q' (Finset.subset_univ _) (Finset.subset_univ _) hc
  by_cases hs : Equiv.Perm.sign π = 1
  · exact ⟨π, hs, hπ⟩
  obtain ⟨a, b, hab, hQ⟩ : ∃ a b : Γ, a ≠ b ∧ (a ∈ Q ↔ b ∈ Q) := by
    by_cases h2 : 2 ≤ Q.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
      exact ⟨a, b, hab, iff_of_true ha hb⟩
    · have hc' : 1 < (Finset.univ \ Q).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc'
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
      exact ⟨a, b, hab, iff_of_false ha hb⟩
  refine ⟨π * Equiv.swap a b, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · exact absurd h hs
    · rw [h]; decide
  · have : Q.map (π * Equiv.swap a b).toEmbedding =
        (Q.map (Equiv.swap a b).toEmbedding).map π.toEmbedding := by
      rw [Finset.map_map]; rfl
    rw [this, map_swap_eq hQ, hπ]

/-- **Uniform columns** for every set of points (`d ≥ 3`). -/
theorem finrank_van_alt (U : Submodule L (Γ → L)) (hU : AltSym U)
    (hd : 3 ≤ Fintype.card Γ) (Q : Finset Γ) :
    finrank L (van U Q) = finrank L U - Q.card := by
  have h := uniform_of_sizes U (fun Q1 Q2 hc => ?_) Q
  · omega
  obtain ⟨π, hπA, hπ⟩ := exists_alt_map hd Q1 Q2 hc
  obtain ⟨g, hgπ, hgU⟩ := hU π hπA
  have h1 := mapS_van g U Q1
  rw [hgU, hgπ, hπ] at h1
  rw [← h1, finrank_mapS]

/-! ### The product bound -/

/-- **The product bound** `(eq:high-prod)`: `dim AB ≥ min(d, dim A + dim B − 1)`. -/
theorem prod_bound (A B : Submodule L (Γ → L)) (hA : AltSym A) (hB : AltSym B)
    (h1A : (1 : Γ → L) ∈ A) (h1B : (1 : Γ → L) ∈ B) (hd : 3 ≤ Fintype.card Γ) :
    min (Fintype.card Γ) (finrank L A + finrank L B - 1) ≤ finrank L ↥(A * B) := by
  classical
  have uA := finrank_van_alt A hA hd
  have uB := finrank_van_alt B hB hd
  have : Nonempty Γ := Fintype.card_pos_iff.1 (by omega)
  have hapos := one_le_finrank h1A
  have haD := finrank_le_card A
  -- `P`: `dim A − 1` points, `A(−P) = ⟨f⟩`
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Γ))
    (n := finrank L A - 1) (by rw [Finset.card_univ]; omega)
  have hvP : finrank L (van A P) = 1 := by rw [uA P, hP]; omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := van A P) (by
    intro h; rw [h, finrank_bot] at hvP; omega)
  -- zeros and non-zeros of `f`
  set Z := Finset.univ.filter (fun q => f q = 0) with hZdef
  set N := Finset.univ.filter (fun q => ¬ f q = 0) with hNdef
  have hZN : Z.card + N.card = Fintype.card Γ := by
    rw [hZdef, hNdef, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hZ : Z.card ≤ finrank L A - 1 := by
    by_contra hc
    obtain ⟨Q, hQZ, hQ⟩ := Finset.exists_subset_card_eq (s := Z) (n := finrank L A) (by omega)
    have h0 := uA Q
    rw [hQ, Nat.sub_self, Submodule.finrank_eq_zero] at h0
    have : f ∈ van A Q :=
      mem_van.2 ⟨(mem_van.1 hf).1, fun q hq => (Finset.mem_filter.1 (hQZ hq)).2⟩
    rw [h0] at this
    exact hf0 ((Submodule.mem_bot L).1 this)
  -- multiplication by `f`
  set φ : (Γ → L) →ₗ[L] (Γ → L) := LinearMap.mulLeft L f with hφ
  have himg : B.map φ ≤ van (A * B) P := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_van.2 ⟨Submodule.mul_mem_mul (mem_van.1 hf).1 hx, fun q hq => ?_⟩
    simp [hφ, (mem_van.1 hf).2 q hq]
  have hker : B ⊓ LinearMap.ker φ ≤ van B N := by
    rintro x ⟨hx, hx0⟩
    refine mem_van.2 ⟨hx, fun q hq => ?_⟩
    have h := congrFun (LinearMap.mem_ker.1 hx0) q
    simp only [hφ, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_left (Finset.mem_filter.1 hq).2
  have hrk := finrank_map_add_inf_ker' φ B
  have e1 := Submodule.finrank_mono himg
  have e2 := Submodule.finrank_mono hker
  have e3 := uB N
  -- `P` imposes independent conditions on `AB`, because `A ⊆ AB`
  have hAB : A ≤ A * B := fun x hx => by simpa using Submodule.mul_mem_mul hx h1B
  have hinf : van (A * B) P ⊓ A = van A P := by
    ext x
    simp only [Submodule.mem_inf, mem_van]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨hAB h3, h2⟩, h3⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (van (A * B) P) A
  rw [hinf, hvP] at hsup
  have e4 := Submodule.finrank_mono (sup_le (van_le (A * B) P) hAB)
  have hBD := finrank_le_card B
  omega

/-! ### The Hilbert function -/

section Hilb

variable {W : Submodule L (Γ → L)}

theorem hilb_mono (h1 : (1 : Γ → L) ∈ W) {i j : ℕ} (hij : i ≤ j) : hilb W i ≤ hilb W j := by
  unfold hilb
  exact_mod_cast Submodule.finrank_mono (pow_mono h1 hij)

theorem hilb_le (i : ℕ) : hilb W i ≤ Fintype.card Γ := by
  unfold hilb; exact_mod_cast finrank_le_card _

theorem hilb_one {r : ℕ} (hW : finrank L W = r + 1) : hilb W 1 = r + 1 := by
  unfold hilb; rw [pow_one, hW]; push_cast; ring

/-- The product bound for the Hilbert function, in the form used by `GNum`. -/
theorem hilb_prod (h1 : (1 : Γ → L) ∈ W) (hs : AltSym W) (hd : 3 ≤ Fintype.card Γ)
    (i l : ℕ) (hi : 1 ≤ i) (hl : 1 ≤ l) :
    min (Fintype.card Γ : ℤ) (hilb W i + hilb W l - 1) ≤ hilb W (i + l) := by
  have : Nonempty Γ := Fintype.card_pos_iff.1 (by omega)
  have h := prod_bound (W ^ i) (W ^ l) (hs.pow hi) (hs.pow hl) (one_mem_pow h1 i)
    (one_mem_pow h1 l) hd
  rw [← pow_add] at h
  have := one_le_finrank (one_mem_pow h1 i)
  unfold hilb
  omega

end Hilb

end Castelnuovo.GHigh
