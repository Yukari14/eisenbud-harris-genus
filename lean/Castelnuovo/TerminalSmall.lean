import Castelnuovo.Numerics
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-!
# Lemma `terminal`, the range `t < 2g`

Source: `linear_ranges.tex`, Section 7, Lemma `terminal`, first paragraph of the proof:
"For `0 ≤ t < 2g` subtract the kernel of restriction from `V^j`. By Clifford and
Riemann–Roch, `d − h_Γ(j) ≤ B − 1 − t + h⁰(jL − Γ) ≤ B − ⌈t/2⌉`." (and `t < 0` by Bézout).

Function-field form. `F / k` is an algebraic function field with exact constant field `k`
(TauCeti's `IsFunctionField` and `IsIntegrallyClosedIn`), `k` infinite. `H` plays `jL`,
`Γ` the section divisor, `V ⊆ L(H)` the series `V^j`. The number of conditions that `Γ`
imposes on `V` is `dim V − dim (V ∩ L(H − Γ))`: the kernel of restriction to `Γ` consists of the
sections vanishing on `Γ`. Riemann–Roch, Riemann's theorem and Clifford come from TauCeti
(local port of v4.34.0, Stichtenoth's route).
-/

namespace Castelnuovo

open Module TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- `ℓ(D) ≤ ⌊deg D / 2⌋ + 1` for `0 ≤ deg D < 2g`, and `ℓ(D) = 0` for `deg D < 0`:
the joint consequence of Clifford and Riemann–Roch used in Lemma `terminal`. -/
theorem dim_le_of_degree_lt_two_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [Infinite k] (D : Divisor k F)
    (ht : Divisor.degree D < 2 * (genus k F : ℤ)) :
    (Divisor.dim D : ℤ) ≤ max 0 (Divisor.degree D / 2 + 1) := by
  rcases lt_or_ge (Divisor.degree D) 0 with hneg | hnn
  · rw [Divisor.dim_eq_zero_of_degree_neg hF hneg]; simp
  rcases le_or_gt (Divisor.degree D) (2 * (genus k F : ℤ) - 2) with hle | hgt
  · have := Divisor.two_mul_dim_le_degree_add_two hF hex hnn hle
    have : (Divisor.dim D : ℤ) ≤ Divisor.degree D / 2 + 1 := by omega
    exact this.trans (le_max_right _ _)
  · -- `deg D = 2g − 1`: Riemann–Roch with `deg (W − D) = −1`.
    obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
    have hRR := hW D
    have hdegW := hW.degree_eq hF hex
    have hWD : Divisor.degree (W - D) < 0 := by
      rw [map_sub, hdegW]; omega
    rw [Divisor.dim_eq_zero_of_degree_neg hF hWD] at hRR
    have : (Divisor.dim D : ℤ) ≤ Divisor.degree D / 2 + 1 := by push_cast at hRR; omega
    exact this.trans (le_max_right _ _)

/-- **Lemma `terminal`, range `t < 2g`.** If `V ⊆ L(H)` has `dim V ≥ deg H + 1 − B` and
`t = deg H − deg Γ < 2g`, then the number of conditions that `Γ` fails to impose on `V` is at
most `w(B, t) = max(0, B − 1 − t, B − ⌈t/2⌉)`. -/
theorem terminal_small (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Infinite k]
    (H Γ : Divisor k F) (V : Submodule k F) (hV : V ≤ riemannRochSpace H) (B : ℤ)
    (hVdim : Divisor.degree H + 1 - B ≤ (finrank k V : ℤ))
    (ht : Divisor.degree H - Divisor.degree Γ < 2 * (genus k F : ℤ)) :
    Divisor.degree Γ -
        ((finrank k V : ℤ) - finrank k (V ⊓ riemannRochSpace (H - Γ) : Submodule k F)) ≤
      wTerm B (Divisor.degree H - Divisor.degree Γ) := by
  haveI := finiteDimensional_riemannRochSpace hF (H - Γ)
  have hker : finrank k (V ⊓ riemannRochSpace (H - Γ) : Submodule k F) ≤
      Divisor.dim (H - Γ) := by
    rw [Divisor.dim_def]; exact Submodule.finrank_mono inf_le_right
  have hdeg : Divisor.degree (H - Γ) = Divisor.degree H - Divisor.degree Γ := map_sub _ _ _
  have hl := dim_le_of_degree_lt_two_genus hF hex (H - Γ) (by rw [hdeg]; exact ht)
  rw [hdeg] at hl
  unfold wTerm
  have hker' : (finrank k (V ⊓ riemannRochSpace (H - Γ) : Submodule k F) : ℤ) ≤
      Divisor.dim (H - Γ) := by exact_mod_cast hker
  set t := Divisor.degree H - Divisor.degree Γ
  rcases lt_or_ge t 0 with htn | htn
  · have h0 : (Divisor.dim (H - Γ) : ℤ) ≤ 0 := by
      have := le_max_iff.1 hl; omega
    have : Divisor.degree Γ - ((finrank k V : ℤ) -
        finrank k (V ⊓ riemannRochSpace (H - Γ) : Submodule k F)) ≤ B - 1 - t := by omega
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : (Divisor.dim (H - Γ) : ℤ) ≤ t / 2 + 1 := by
      rcases le_max_iff.1 hl with h | h <;> omega
    have : Divisor.degree Γ - ((finrank k V : ℤ) -
        finrank k (V ⊓ riemannRochSpace (H - Γ) : Submodule k F)) ≤ B - (t + 1) / 2 := by omega
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))

end Castelnuovo
