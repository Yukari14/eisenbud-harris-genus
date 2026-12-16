import Castelnuovo.QSkeleton

/-!
# Theorem Q: symmetric position with alternating monodromy

`Setting.full` asks only for the even permutations (the Galois image contains `A_d`, as in the
manuscripts). The lemmas here turn a permutation into an even one with the same behaviour where
it matters, by composing with one transposition:

* `exists_even_outside`: correct the parity by a transposition of two points outside `B`;
* `exists_even_inside`: correct the parity by a transposition preserving a set `Q ⊆ X` and fixing
  the outside of `X` (needs `|X| ≥ 3`).

Bounds on `d` available in every `Setting`: `2r + 1 + γ ≤ d`, hence `d ≥ 5`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

section Perm

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

theorem sign_mul_swap_of_not_mem {π : Equiv.Perm Γ} (hπ : π ∉ alternatingGroup Γ) {a b : Γ}
    (hab : a ≠ b) : π * Equiv.swap a b ∈ alternatingGroup Γ := by
  rw [Equiv.Perm.mem_alternatingGroup] at hπ ⊢
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · exact absurd h hπ
  · rw [h]; decide

/-- A permutation fixing `B` pointwise preserves membership in any subset of `B`. -/
theorem fix_mem_iff {c : Equiv.Perm Γ} {B : Finset Γ} (hc : ∀ x ∈ B, c x = x) {Y : Finset Γ}
    (hY : Y ⊆ B) (x : Γ) : c x ∈ Y ↔ x ∈ Y := by
  by_cases hx : x ∈ B
  · rw [hc x hx]
  · have hcx : c x ∉ B := fun h => hx (by
      have := hc _ h
      rw [c.injective this] at h; exact h)
    exact ⟨fun h => absurd (hY h) hcx, fun h => absurd (hY h) hx⟩

/-- Parity correction outside `B`. -/
theorem exists_even_outside (B : Finset Γ) (hB : B.card + 2 ≤ Fintype.card Γ)
    (π : Equiv.Perm Γ) :
    ∃ c : Equiv.Perm Γ, (∀ x ∈ B, c x = x) ∧ π * c ∈ alternatingGroup Γ := by
  by_cases hπ : π ∈ alternatingGroup Γ
  · exact ⟨1, fun _ _ => rfl, by simpa using hπ⟩
  · have h2 : 1 < Bᶜ.card := by rw [Finset.card_compl]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    refine ⟨Equiv.swap a b, fun x hx => Equiv.swap_apply_of_ne_of_ne ?_ ?_,
      sign_mul_swap_of_not_mem hπ hab⟩
    · rintro rfl; exact (Finset.mem_compl.1 ha) hx
    · rintro rfl; exact (Finset.mem_compl.1 hb) hx

/-- Parity correction inside `X`, preserving `Q ⊆ X`. -/
theorem exists_even_inside (X Q : Finset Γ) (hQX : Q ⊆ X) (hX : 3 ≤ X.card)
    (π : Equiv.Perm Γ) :
    ∃ c : Equiv.Perm Γ, (∀ x, x ∉ X → c x = x) ∧ (∀ x, c x ∈ Q ↔ x ∈ Q) ∧
      π * c ∈ alternatingGroup Γ := by
  by_cases hπ : π ∈ alternatingGroup Γ
  · exact ⟨1, fun _ _ => rfl, fun _ => Iff.rfl, by simpa using hπ⟩
  · -- two points both in `Q` or both in `X \ Q`
    obtain ⟨a, b, hab, haX, hbX, hQ⟩ : ∃ a b, a ≠ b ∧ a ∈ X ∧ b ∈ X ∧ (a ∈ Q ↔ b ∈ Q) := by
      by_cases hq : 1 < Q.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hq
        exact ⟨a, b, hab, hQX ha, hQX hb, ⟨fun _ => hb, fun _ => ha⟩⟩
      · have hc : (X \ Q).card = X.card - Q.card := Finset.card_sdiff_of_subset hQX
        have h2 : 1 < (X \ Q).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
        rw [Finset.mem_sdiff] at ha hb
        exact ⟨a, b, hab, ha.1, hb.1, ⟨fun h => absurd h ha.2, fun h => absurd h hb.2⟩⟩
    refine ⟨Equiv.swap a b, fun x hx => Equiv.swap_apply_of_ne_of_ne ?_ ?_, fun x => ?_,
      sign_mul_swap_of_not_mem hπ hab⟩
    · rintro rfl; exact hx haX
    · rintro rfl; exact hx hbX
    · rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact hQ.symm
      · subst h2; exact hQ
      · exact Iff.rfl

end Perm

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Setting

variable (S : Setting L Γ)

/-- `full` for the ambient decidable equality. -/
theorem full' : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.mapS S.W = S.W := by
  intro π hπ
  apply S.full π
  convert hπ

theorem two_le_r : 2 ≤ S.r := by have := S.hγ; omega

/-- `dim W² ≤ d`. -/
theorem card_ge : 2 * S.r + 1 + S.γ ≤ Fintype.card Γ := by
  have := Submodule.finrank_le (S.W ^ 2)
  rw [Module.finrank_fintype_fun_eq_card, S.finrank_W2] at this
  exact this

include S in
theorem five_le_card : 5 ≤ Fintype.card Γ := by
  have := S.card_ge; have := S.two_le_r; omega

/-- A symmetry agreeing on `B` with a given permutation `σ` (`|B| ≤ d - 2`). -/
theorem exists_sym_on (B : Finset Γ) (hB : B.card + 2 ≤ Fintype.card Γ) (σ : Equiv.Perm Γ) :
    ∃ g : Symm L Γ, g.mapS S.W = S.W ∧ ∃ c : Equiv.Perm Γ, (∀ x ∈ B, c x = x) ∧ g.π = σ * c := by
  obtain ⟨c, hc, hA⟩ := exists_even_outside B hB σ
  obtain ⟨g, hgπ, hgW⟩ := S.full' _ hA
  exact ⟨g, hgW, c, hc, hgπ⟩

/-- A set of at most `r` points leaves at least two points outside. -/
theorem card_add_two_le {B : Finset Γ} (hB : B.card ≤ S.r) : B.card + 2 ≤ Fintype.card Γ := by
  have := S.card_ge; have := S.two_le_r; omega

/-- A symmetry preserving `B` and acting on `B` as a given `B`-preserving permutation `σ`. -/
theorem exists_sym_pres (B : Finset Γ) (hB : B.card + 2 ≤ Fintype.card Γ) (σ : Equiv.Perm Γ)
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ B) :
    ∃ g : Symm L Γ, g.mapS S.W = S.W ∧ (∀ x, g.π x ∈ B ↔ x ∈ B) ∧ ∀ x ∈ B, g.π x = σ x := by
  obtain ⟨g, hgW, c, hc, hgπ⟩ := S.exists_sym_on B hB σ
  refine ⟨g, hgW, fun x => ?_, fun x hx => ?_⟩
  · rw [hgπ, Equiv.Perm.mul_apply, hσ, fix_mem_iff hc subset_rfl]
  · rw [hgπ, Equiv.Perm.mul_apply, hc x hx]

end Setting

end Castelnuovo.Q
