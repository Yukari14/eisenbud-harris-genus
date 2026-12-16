import Castelnuovo.QSixBound
import Castelnuovo.QTanUniform

/-!
# Theorem Q, §6: the bound `3 m₃ ≥ 2h - d` (eq:25)

Paper: `sec6.tex`, Proposition `s6-m3`, first inequality of (eq:25), which is the hypothesis
`2h ≤ 3 m₃ + d` consumed by `Setting.SecondOrder`.

Hypotheses beyond `Standing`: `CubicGen` (§5, (eq:21)) and `Isolated` (Lemma `s6-isolated`),
both stated in `QSixDefs.lean`.

Deviation from the paper: the paper first proves `N = 2` (Proposition `s6-double`) and then reads
(eq:24) with `D = ∏_p 𝒪_{X,p}`. Here the same Smith-form argument is run with
`D₂ = ∏_p 𝒪_{X,p}/𝔪_p²` in place of `D` (dimension `2d`, a quotient of `D` because `N ≥ 2`), and
the torsion length is bounded by counting dimensions of degree-truncated pieces
(`QSixTorsion.torsion_count`) rather than by the Smith normal form. `N = 2` is not needed.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Castelnuovo.Q

open Module TensorProduct
open scoped Castelnuovo.Q.Six

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

theorem Six.finrank_A2 (W : Submodule L (Γ → L)) : finrank L (Six.A2 W) = finrank L ↥(W ^ 2) := by
  have hr : LinearMap.range (mulMap W) = W ^ 2 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨G, rfl⟩
      induction G using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rw [sq]; simpa [mulMap] using Submodule.mul_mem_mul a.2 b.2
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · rw [sq, Submodule.mul_le]
      intro a ha b hb
      exact ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, by simp [mulMap]⟩
  rw [← hr]
  exact (mulMap W).quotKerEquivRange.finrank_eq

namespace Setting

variable (S : Setting L Γ)

theorem finrank_A2_h : finrank L (Six.A2 S.W) = S.h := by
  rw [Six.finrank_A2, S.finrank_W2]; rfl

/-- Two marked points are separated by a linear form. -/
theorem sep_of (h : S.Standing) :
    ∀ p q, p ≠ q → ∃ z : S.W, (z : Γ → L) p = 0 ∧ (z : Γ → L) q ≠ 0 := by
  intro p q hpq
  by_contra hcon
  simp only [not_exists, not_and, not_not, ne_eq] at hcon
  have hle : van S.W {p} ≤ van S.W {p, q} := by
    intro z hz
    obtain ⟨hzW, hzp⟩ := mem_van.1 hz
    refine mem_van.2 ⟨hzW, fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hzp t (Finset.mem_singleton_self t)
    · rw [Finset.mem_singleton.1 ht]
      exact hcon ⟨z, hzW⟩ (hzp p (Finset.mem_singleton_self p))
  have h1 := Submodule.finrank_mono hle
  rw [S.finrank_van_W, S.finrank_van_W, Finset.card_singleton,
    Finset.card_insert_of_notMem (by simpa using hpq), Finset.card_singleton] at h1
  have := h.three_le_r
  omega

/-- A direction that is not a multiple of `ev_p` is not killed by `W(-p)`. -/
theorem xp_of {p : Γ} {ξ : Module.Dual L S.W} (hξ : ξ ∉ L ∙ ev S.W p) :
    ∃ x : S.W, (x : Γ → L) p = 0 ∧ ξ x ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not, ne_eq] at hcon
  apply hξ
  let one : S.W := ⟨1, S.one_mem⟩
  refine Submodule.mem_span_singleton.2 ⟨ξ one, LinearMap.ext fun x => ?_⟩
  have h0 := hcon (x - ((x : Γ → L) p) • one) (by simp [one])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  rw [LinearMap.smul_apply, h0, smul_eq_mul, mul_comm]
  rfl

/-- **§6, Proposition `s6-m3`, lower bound in (eq:25)**: `3 m₃ ≥ 2h - d`, for tangent directions
`ξ_p` (not multiples of the evaluation), under cubic generation and isolation. -/
theorem sixBound (h : S.Standing) (hC : S.CubicGen) (hIso : S.Isolated)
    (ξ : Γ → Module.Dual L S.W) (hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p) :
    2 * S.h ≤ 3 * m3 S.W ξ + Fintype.card Γ := by
  obtain ⟨α, β, hα, cub⟩ := hC
  let D : Six.Data L Γ (Six.Dn L) :=
    { W := S.W, α := α, β := β, hα := hα, cub := cub, h := S.h, hh := S.finrank_A2_h,
      jα := Six.jα S.W ξ α, jα_self := Six.jα_self S.W ξ hα,
      hj2 := fun Q hQ => Six.j2_I2 α (fun p => (hξ p).1) hQ,
      ev0 := Six.φ0,
      ev0_j := fun s p => by rw [Six.jα_apply, Six.φ0_dn]
      unit := fun z hz => by
        obtain ⟨a, b, rfl⟩ := Six.exists_dn z
        rw [Six.φ0_dn] at hz
        exact Six.dn_isUnit hz b }
  -- the jets of `A₂` fill `L[ε]` at every point
  have hR : ∀ p, Function.Surjective fun u : Six.A2 S.W => D.Et u p := by
    intro p z
    obtain ⟨x, hx0, hxξ⟩ := S.xp_of (hξ p).2
    set c := (ξ p x * (α : Γ → L) p - (x : Γ → L) p * ξ p α) / (α : Γ → L) p ^ 2
    have hc : c ≠ 0 := by
      simp only [c, hx0, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero hxξ (hα p)) (pow_ne_zero _ (hα p))
    obtain ⟨a, b, rfl⟩ := Six.exists_dn z
    refine ⟨a • Submodule.Quotient.mk (α ⊗ₜ α) + (b / c) • Submodule.Quotient.mk (α ⊗ₜ x), ?_⟩
    show D.Et _ p = _
    rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Six.Data.Et_mk,
      Six.Data.Et_mk, Six.gj2_tmul, Six.gj2_tmul, Pi.mul_apply, Pi.mul_apply]
    show a • (Six.jα S.W ξ α α p * Six.jα S.W ξ α α p) +
      (b / c) • (Six.jα S.W ξ α α p * Six.jα S.W ξ α x p) = _
    rw [Six.jα_self S.W ξ hα, Pi.one_apply, one_mul, one_mul, Six.jα_apply, hx0, zero_div,
      ← Six.dn_one, Six.dn_smul, Six.dn_smul, Six.dn_add]
    congr 1
    · ring
    · rw [show (ξ p x * (α : Γ → L) p - 0 * ξ p α) / (α : Γ → L) p ^ 2 = c by simp only [c, hx0],
        div_mul_cancel₀ b hc]
      ring
  have hcount := D.count hIso (S.sep_of h) hR
  have hDh : D.h = S.h := rfl
  -- `k + χ₂ = 2h` with `χ₂ = d + m₃`
  have hk : D.k + (Fintype.card Γ + m3 S.W ξ) = 2 * S.h := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D.j3b ∘ₗ D.P)
    have h2 : LinearMap.range (D.j3b ∘ₗ D.P) = LinearMap.range (Six.j3 S.W ξ α) := by
      rw [LinearMap.range_comp, D.P_surj, Submodule.map_top, Six.Data.j3b,
        Submodule.range_liftQ]
      rfl
    rw [h2, Six.finrank_range_j3 ξ hα h.cube, Module.finrank_prod, D.hh] at h1
    have : D.k = finrank L (LinearMap.ker (D.j3b ∘ₗ D.P)) := rfl
    omega
  rw [Module.finrank_pi_fintype] at hcount
  simp only [Six.finrank_Dn, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcount
  omega

end Setting

end Castelnuovo.Q
