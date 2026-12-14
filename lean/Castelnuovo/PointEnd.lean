import Castelnuovo.TerminalLemma

/-!
# End of the point theorem

Source: `linear_ranges.tex`, Section 7, "End of the point theorem". For the curve recovered in
Section 6 (degree `e = r + β`, `2β ≤ r`, `h_D(1) = r + 1`, `h_D(2) ≥ 2e + 1 − β`), if `2e ≥ d`
then Lemma `terminal` with `j = 2`, `B = β` gives `h_Γ(2) ≥ 2r + γ + 2` whenever
`d ≥ 2r + 2γ + 3`. This contradicts `h_Γ(2) = 2r + 1 + γ`, so `2e < d`.
-/

namespace Castelnuovo

open Module TauCeti WithZero AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem wTerm_le_of {B t X : ℤ} (h0 : 0 ≤ X) (h1 : B - 1 - t ≤ X) (h2 : B - (t + 1) / 2 ≤ X) :
    wTerm B t ≤ X :=
  max_le h0 (max_le h1 h2)

/-- **End of the point theorem.** With `e = deg H = r + β`, `2β ≤ r`, `β = g + c`,
`dim V = r + 1`, `dim V² ≥ 2e + 1 − β`, a reduced `Γ` of degree `d ≥ 2r + 2γ + 3` and `2e ≥ d`,
the number of conditions `Γ` imposes on `V²` is at least `2r + γ + 2`. -/
theorem point_end (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Infinite k]
    (hdeg : ∀ P : Place k F, P.degree = 1)
    {H : Divisor k F} (hH : 0 ≤ H) {V : Submodule k F} (hV : V ≤ riemannRochSpace H)
    (hbpf : ∀ P : Place k F, ¬ V ≤ riemannRochSpace (H - WeilDivisor.ofPoint P))
    {r β γ c : ℕ} (hr : 2 ≤ r) (hβc : (β : ℤ) = genus k F + c) (h2β : 2 * β ≤ r)
    (he : Divisor.degree H = r + β)
    (hV1 : finrank k V = r + 1)
    (hV2 : 2 * Divisor.degree H + 1 - β ≤ finrank k ↥(V ^ 2))
    {Γ : Divisor k F} (hΓ0 : 0 ≤ Γ) (hΓ1 : ∀ P, Γ.coeff P ≤ 1)
    (hd : 2 * (r : ℤ) + 2 * γ + 3 ≤ Divisor.degree Γ)
    (h2e : Divisor.degree Γ ≤ 2 * Divisor.degree H)
    (hsym : ∀ Z, IsLeast {Z | CommonSupport (2 • H) (V ^ 2) c Z} Z →
      ∀ P ∈ Γ.support, ∀ Q ∈ Γ.support, Z.coeff P = Z.coeff Q) :
    2 * (r : ℤ) + γ + 2 ≤
      (finrank k ↥(V ^ 2) : ℤ) - finrank k ↥(V ^ 2 ⊓ riemannRochSpace (2 • H - Γ)) := by
  have hg0 : (0 : ℤ) ≤ genus k F := Int.natCast_nonneg _
  have hV1' : V ^ 1 = V := pow_one V
  have key := terminal hF hex hdeg hH hV hbpf (a := 1) (b := 1) le_rfl le_rfl (by norm_num) c
    hΓ0 hΓ1
    (by rw [hV1', hV1, he]; push_cast; omega)
    (by rw [hV1', hV1, he]; push_cast; omega)
    (by push_cast; omega)
    (by rw [he]; push_cast; omega)
    (by rw [he]; push_cast; omega)
    (by omega)
    hsym
  have hw : wTerm (genus k F + c) (((1 + 1 : ℕ) : ℤ) * Divisor.degree H - Divisor.degree Γ) ≤
      Divisor.degree Γ - (2 * r + γ + 2) := by
    rw [he] at h2e ⊢
    apply wTerm_le_of <;> push_cast <;> omega
  have : ((1 + 1 : ℕ) • H) = 2 • H := rfl
  rw [this] at key
  have : V ^ (1 + 1) = V ^ 2 := rfl
  rw [this] at key
  linarith

end Castelnuovo
