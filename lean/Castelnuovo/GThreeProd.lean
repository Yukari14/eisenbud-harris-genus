import Castelnuovo.GThreeEnlarge

/-!
# §4 of the genus paper: the product bound and the hand-off to Theorem Q

* uniform columns from symmetry under even permutations: `Q.finrank_van_of_alt` (`QTanBasic`).
* `product_bound` (`[Q, §1]`): `dim U² ≥ 2 dim U - 1` if `U` has this symmetry, `1 ∈ U`,
  `dim U² < d` and `dim U ≤ d - 3`.
* `enlarge_Q`: the output of `enlarge` is a `Setting` of Theorem Q (symmetric position for `A_d`):
  `W = U`, `dim U = R + 1`, `dim U² = 2R + 1 + γ_U`, `γ_U ≤ R - 3`, `d ≥ 2(R + γ_U) + 4`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.GThree

open Module Castelnuovo.Q

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- **The product bound** `[Q, §1]`: `dim U² ≥ 2 dim U - 1`. -/
theorem product_bound (U : Submodule L (Γ → L))
    (hU : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.Stab U)
    (h1 : (1 : Γ → L) ∈ U) (hlt : finrank L ↥(U ^ 2) < Fintype.card Γ)
    (hsmall : finrank L U + 3 ≤ Fintype.card Γ) :
    2 * finrank L U ≤ finrank L ↥(U ^ 2) + 1 := by
  classical
  haveI : Nonempty Γ := Fintype.card_pos_iff.1 (by omega)
  have hupos : 1 ≤ finrank L U := by
    have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
    rwa [finrank_span_singleton one_ne_zero] at this
  have hunif : ∀ Q : Finset Γ, Q.card + 2 ≤ Fintype.card Γ →
      finrank L (van U Q) = finrank L U - Q.card :=
    fun Q _ => Castelnuovo.Q.finrank_van_of_alt U hU (by omega) Q
  -- `P`: `dim U - 1` points, `U(-P) = ⟨f⟩`
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Γ))
    (n := finrank L U - 1) (by rw [Finset.card_univ]; omega)
  have hvP : finrank L (van U P) = 1 := by rw [hunif P (by omega), hP]; omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := van U P) (by
    intro h; rw [h, finrank_bot] at hvP; omega)
  -- `f` has at most `dim U - 1` zeros
  set Z := Finset.univ.filter (fun q => f q = 0) with hZdef
  set N := Finset.univ.filter (fun q => ¬ f q = 0) with hNdef
  have hZN : Z.card + N.card = Fintype.card Γ := by
    rw [hZdef, hNdef, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hZ : Z.card ≤ finrank L U - 1 := by
    by_contra hc
    obtain ⟨Q, hQZ, hQ⟩ := Finset.exists_subset_card_eq (s := Z) (n := finrank L U) (by omega)
    have h0 := hunif Q (by omega)
    rw [hQ, Nat.sub_self, Submodule.finrank_eq_zero] at h0
    have : f ∈ van U Q :=
      mem_van.2 ⟨(mem_van.1 hf).1, fun q hq => (Finset.mem_filter.1 (hQZ hq)).2⟩
    rw [h0] at this
    exact hf0 ((Submodule.mem_bot L).1 this)
  -- `dim U² ≥ dim U²(-P) + |P|`, because `U ⊆ U²` and `P` is independent on `U`
  have hUU : U ≤ U ^ 2 := fun v hv => by
    rw [sq]; simpa using Submodule.mul_mem_mul h1 hv
  have hinf : van (U ^ 2) P ⊓ U = van U P := by
    ext v
    simp only [Submodule.mem_inf, mem_van]
    constructor
    · rintro ⟨⟨_, h⟩, hv⟩; exact ⟨hv, h⟩
    · rintro ⟨hv, h⟩; exact ⟨⟨hUU hv, h⟩, hv⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (van (U ^ 2) P) U
  rw [hinf, hvP] at hsup
  have hsupl := Submodule.finrank_mono (sup_le (van_le (U ^ 2) P) hUU)
  -- `f U ⊆ U²(-P)` and `dim f U ≥ min(|N|, dim U)`
  have hfU : U.map (LinearMap.mulLeft L f) ≤ van (U ^ 2) P := by
    rintro _ ⟨v, hv, rfl⟩
    refine mem_van.2 ⟨by rw [sq]; exact Submodule.mul_mem_mul (mem_van.1 hf).1 hv,
      fun q hq => ?_⟩
    simp [(mem_van.1 hf).2 q hq]
  have hfU' := Submodule.finrank_mono hfU
  have hfm := finrank_map_add_inf_ker U (LinearMap.mulLeft L f)
  obtain ⟨N', hN'N, hN'⟩ := Finset.exists_subset_card_eq (s := N)
    (n := min N.card (finrank L U)) (min_le_left _ _)
  have hker : U ⊓ LinearMap.ker (LinearMap.mulLeft L f) ≤ van U N' := by
    intro v hv
    obtain ⟨hvU, hvk⟩ := Submodule.mem_inf.1 hv
    refine mem_van.2 ⟨hvU, fun q hq => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hvk) q
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (Finset.mem_filter.1 (hN'N hq)).2
  have hk := Submodule.finrank_mono hker
  have hmin : min N.card (finrank L U) ≤ finrank L U := min_le_right _ _
  have hvN' := hunif N' (by omega)
  rw [hN'] at hvN'
  by_cases hNu : N.card ≤ finrank L U
  · rw [min_eq_left hNu] at hvN'
    omega
  · rw [min_eq_right (le_of_not_ge hNu)] at hvN'
    omega

/-- **§4.3, the generic case, in the parameters of Theorem Q.** -/
theorem enlarge_Q {W : Submodule L (Γ → L)} {r s : ℕ} {μ : Γ → L} (H : Hyp W r s μ) :
    (∃ S : Setting L Γ, W < S.W ∧ S.γ + 3 ≤ S.r ∧ 2 * (S.r + S.γ) + 4 ≤ Fintype.card Γ) ∨
    (finrank L ↥(W ^ 2) = 3 * r ∧ s + 1 = 2 * r ∧ 6 * r + 1 ≤ Fintype.card Γ ∧
      ∀ P : Submodule L (Γ → L), W ≤ P → P ≤ V W μ →
        finrank L P + finrank L ↥(W ^ 2) ≤ finrank L ↥(W * P) + (r + 1)) := by
  rcases enlarge H with ⟨U, hWU, hle, hlt, hU2, hsym⟩ | h
  · left
    have hstab : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.Stab U := by
      intro π hπ
      obtain ⟨g, hgπ, hg⟩ := hsym π hπ
      exact ⟨g, hgπ, fun u hu => by rw [← hg]; exact ⟨u, hu, rfl⟩⟩
    have h1 : (1 : Γ → L) ∈ U := hWU.le H.one_mem
    have hUU : U ≤ U ^ 2 := fun v hv => by
      rw [sq]; simpa using Submodule.mul_mem_mul h1 hv
    have ho := finrank_orth H.hμ0 (W ^ 2)
    have hm := Submodule.finrank_mono (hUU.trans hU2)
    have hy := H.h2
    have hr := H.two_le_r
    have hprod := product_bound U hstab h1 hlt (by omega)
    have hWlt := Submodule.finrank_lt_finrank_of_lt hWU
    rw [H.finrank_W] at hWlt
    have hs2 := H.hs2
    have hd := H.hd
    -- `U` in symmetric position: a `Setting` with `r = dim U - 1`
    let S : Setting L Γ :=
      { W := U, r := finrank L U - 1, γ := finrank L ↥(U ^ 2) + 1 - 2 * finrank L U,
        one_mem := h1, finrank_W := by omega, finrank_W2 := by omega, hγ := by omega,
        full := fun π hπ => hsym π (by convert hπ) }
    refine ⟨S, hWU, ?_, ?_⟩
    · show finrank L ↥(U ^ 2) + 1 - 2 * finrank L U + 3 ≤ finrank L U - 1; omega
    · show 2 * (finrank L U - 1 + (finrank L ↥(U ^ 2) + 1 - 2 * finrank L U)) + 4 ≤
        Fintype.card Γ
      omega
  · exact Or.inr h

end Castelnuovo.GThree
