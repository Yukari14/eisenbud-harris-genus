import Castelnuovo.QTanCaseII

/-!
# Theorem Q, Proposition `s4-16` in relation form

Source: `sec4.tex`, Proposition `s4-16` and its proof.

A quadric of `Q_Σ` (`Σ = H \ I`) is written, after expanding in the basis `a, (b_l)` of `W`, as a
relation `a w₀ + ∑_{j ∈ I} b_j w_j = 0` between functions on `Γ`. Formula (eq:s4-dG) says that
its derivative along `ξ_p` is `w₀(p) + ∑_j w_j(p) ξ_p(b_j)`, and `ξ_p(b_j) = ρ(p, j)`. The
proposition is that this vanishes for `p ∈ Σ - o`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Frame

variable (F : Frame L Γ) {o : Γ}

/-- The witnesses of §4.1, in case I or case II. -/
theorem wit (ho : o ∈ F.H) {I : Finset Γ} (hI : I ⊆ F.H.erase o) (hIβ : I.card ≤ F.β o)
    {q : Γ} (hq : q ∈ F.H.erase o) (hqI : q ∉ I) : F.WitP o I q := by
  by_cases hc : F.β o ≤ F.κ o ∧ F.β o + 2 ≤ F.S.r - 1 - F.S.γ + F.κ o
  · exact F.witI ho hc hI hIβ hq hqI
  · exact F.witII ho hc hI hIβ hq hqI

/-- **Proposition `s4-16`**, relation form. -/
theorem sixteen (ho : o ∈ F.H) {I : Finset Γ} (hI : I ⊆ F.H.erase o) (hIβ : I.card ≤ F.β o)
    {w₀ : Γ → L} (hw₀ : w₀ ∈ F.S.W) {w : Γ → Γ → L} (hw : ∀ j ∈ I, w j ∈ F.S.W)
    (hrel : F.a * w₀ + ∑ j ∈ I, F.b j * w j = 0) {p : Γ} (hp : p ∈ F.H.erase o)
    (hpI : p ∉ I) : w₀ p + ∑ j ∈ I, w j p * F.ρ p j = 0 := by
  obtain ⟨v, y, hP1, hvo, hyI, hP3, hP4, hq⟩ := F.wit ho hI hIβ hp hpI
  have hIH : ∀ j ∈ I, j ∈ F.H := fun j hj => Finset.mem_of_mem_erase (hI hj)
  have hwjj : ∀ j ∈ I, w j j = 0 := by
    intro j hj
    have := congrFun hrel j
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.zero_apply,
      F.a_H (hIH j hj), zero_mul, zero_add] at this
    rwa [Finset.sum_eq_single j (fun j' hj' hne => by
        rw [F.b_ne (hIH j' hj') (hIH j hj) (Ne.symm hne), zero_mul])
      (fun h => absurd hj h), F.b_self (hIH j hj), one_mul] at this
  have hP1' : ∀ x ∈ F.S.W, ∑ q, x q * (v * y) q = 0 := fun x hx => by
    rw [← hP1 x hx]; exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  have hb_a : ∀ j ∈ I, F.prB (F.b j * F.a) (v * y) = 0 := by
    intro j hj
    rw [mul_comm, F.prB_a, hP1' _ (F.b_W j), F.sum_H_b (hIH j hj), Pi.mul_apply, hyI j hj,
      mul_zero, sub_zero]
  have hbw : ∀ j ∈ I, F.prB (F.b j * w j) (v * y) =
      -∑ l ∈ F.H, w j l * F.ρ l j * (v l * y l) := by
    intro j hj
    conv_lhs => rw [F.expand (hw j hj)]
    rw [mul_add, Finset.mul_sum, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
      mul_smul_comm, map_smul, LinearMap.smul_apply, hb_a j hj, smul_zero, zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hlj : l = j
    · subst hlj; rw [hwjj l hj]; ring
    · rw [eq_neg_of_add_eq_zero_left (hP3 j hj l hl hlj)]; ring
  have hsum : ∑ x ∈ F.H, (w₀ x + ∑ j ∈ I, w j x * F.ρ x j) * (v x * y x) = 0 := by
    have h0 : F.prB (F.a * w₀ + ∑ j ∈ I, F.b j * w j) (v * y) = 0 := by
      rw [hrel, map_zero, LinearMap.zero_apply]
    rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, F.prB_a, hP1' _ hw₀,
      Finset.sum_congr rfl hbw, Finset.sum_neg_distrib] at h0
    have e : ∑ x ∈ F.H, (w₀ x + ∑ j ∈ I, w j x * F.ρ x j) * (v x * y x) =
        ∑ x ∈ F.H, w₀ x * (v * y) x + ∑ j ∈ I, ∑ l ∈ F.H, w j l * F.ρ l j * (v l * y l) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Pi.mul_apply]
      rw [Finset.sum_comm]
    rw [e]
    linear_combination -h0
  rw [Finset.sum_eq_single p] at hsum
  · exact (mul_eq_zero.1 hsum).resolve_right hq
  · intro x hx hxp
    by_cases hxo : x = o
    · rw [hxo, hvo, zero_mul, mul_zero]
    by_cases hxI : x ∈ I
    · rw [hyI x hxI, mul_zero, mul_zero]
    · rw [hP4 x (Finset.mem_erase.2 ⟨hxo, hx⟩) hxI hxp, mul_zero]
  · intro h; exact absurd (Finset.mem_of_mem_erase hp) h

end Frame

end Castelnuovo.Q
