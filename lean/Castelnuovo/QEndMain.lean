import Castelnuovo.QEndArc

/-!
# Theorem Q, end of §8: the final contradiction

Input: the conclusion of `SecondOrder` (`value2 ξ_p = 0` on `I₂ ∩ singAt p` for every `p`).

The §6 count (`Six.Data.count`) is run with the jet algebra `L[ε]/(ε³)` in place of `L[ε]`:
the jets are those of `s/α` along the second-order arcs `s(p) + ε ξ_p(s) + ε² η_p(s)`, where `η_p`
exists by `exists_eta` (no input beyond `SecondOrder`'s conclusion). This gives
`3d + 3 dim 𝒦 ≤ 4h`, and `dim 𝒦 ≥ dim W = r + 1` (the pairs `(βx, -αx)`), so
`3d ≤ 4h - 3(r+1) = 5r + 1 + 4γ`, against `d = 2r + 2γ + 3 + 2ε` from `Standing`.

Deviation from the paper: `N ≥ 3` (the multiplicity of the scheme at `p`) is not formed; the
length-3 jet quotient `∏_p L[ε]/(ε³)` (dimension `3d`) is used directly, exactly as `L[ε]` was in
`sixBound`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module TensorProduct Castelnuovo.Q.End

open scoped Castelnuovo.Q.Six

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Setting

variable (S : Setting L Γ)

/-- **Theorem Q, final contradiction** (end of §8 against the §6 length bound). -/
theorem false_of_all (h : S.Standing) (hC : S.CubicGen) (hIso : S.Isolated)
    (ξ : Γ → Module.Dual L S.W) (hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p)
    (h2 : ∀ p, ∀ G ∈ I2 S.W ⊓ singAt S.W p, value2 S.W (ξ p) G = 0) : False := by
  obtain ⟨α, β, hα, cub⟩ := hC
  choose η hη using fun p => exists_eta S.W p S.one_mem (ξ p) (h2 p)
  let D : Six.Data L Γ (T3 L) :=
    { W := S.W, α := α, β := β, hα := hα, cub := cub, h := S.h, hh := S.finrank_A2_h,
      jα := jet S.W ξ η α hα, jα_self := jet_self S.W ξ η α hα,
      hj2 := fun Q hQ => by
        rw [gj2_jet, gj2_arc_I2 S.W ξ η (fun p => (hξ p).1) hη Q hQ, zero_mul]
      ev0 := ev3, ev0_j := ev3_jet S.W ξ η α hα,
      unit := fun _ hz => isUnit_of_ev3 hz }
  -- the jets of `A₂` fill `L[ε]/(ε³)` at every point
  have hR : ∀ p, Function.Surjective fun u : Six.A2 S.W => D.Et u p := by
    intro p
    obtain ⟨x, hx0, hxξ⟩ := S.xp_of (hξ p).2
    obtain ⟨w, hw, hjx⟩ := jet_eps S.W ξ η α hα p x hx0 hxξ
    let V := LinearMap.range (LinearMap.proj p ∘ₗ D.Et)
    have m1 : (1 : T3 L) ∈ V := by
      refine ⟨Submodule.Quotient.mk (α ⊗ₜ α), ?_⟩
      show Six.gj2 (jet S.W ξ η α hα) (α ⊗ₜ α) p = 1
      rw [Six.gj2_tmul, jet_self]; simp
    have m2 : ε3 * w ∈ V := by
      refine ⟨Submodule.Quotient.mk (α ⊗ₜ x), ?_⟩
      show Six.gj2 (jet S.W ξ η α hα) (α ⊗ₜ x) p = ε3 * w
      rw [Six.gj2_tmul, jet_self, Pi.mul_apply, Pi.one_apply, one_mul, hjx]
    have m3 : (ε3 * w) ^ 2 ∈ V := by
      refine ⟨Submodule.Quotient.mk (x ⊗ₜ x), ?_⟩
      show Six.gj2 (jet S.W ξ η α hα) (x ⊗ₜ x) p = (ε3 * w) ^ 2
      rw [Six.gj2_tmul, Pi.mul_apply, hjx, sq]
    exact LinearMap.range_eq_top.1 (span_top hw V m1 m2 m3)
  have hcount := D.count hIso (S.sep_of h) hR
  have hk := D.k_ge
  have hW : finrank L D.W = S.r + 1 := S.finrank_W
  have hDh : D.h = 2 * S.r + 1 + S.γ := rfl
  have hd := h.card
  rw [Module.finrank_pi_fintype] at hcount
  simp only [finrank_T3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcount
  omega

end Setting

end Castelnuovo.Q
