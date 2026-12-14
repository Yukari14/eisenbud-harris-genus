import Castelnuovo.PtsCTwoStep
import Castelnuovo.PtsBFull

/-!
# Theorem `pts`, case (C): the curves at the projected levels

Source: `eh_large_ranges.tex`, §6 "Restoring the coordinates", first paragraph: for any choice of
centres `J` (`|J| = r - u`) with `u ≥ γ + 1`, `4 ⌊B_*⌋ < u` and `d - r ≥ 3u + 1 + ⌈3⌊B_*⌋/2⌉`,
part (A) applies to the projected point set over `k_J`, giving a curve of degree
`≤ u + ⌊B_*⌋` through it (`exists_curve_level`). The linear series is the normalized projected
series `a⁻¹ W_J ∋ 1`.
-/

namespace Castelnuovo.PtsC

open Module Castelnuovo.Sym Castelnuovo.PtsA

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

open scoped Classical

/-- **Part (A) at a projected level.** -/
theorem exists_curve_level (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    {w : Fin (r + 1) → F} (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) < r)
    {u : ℕ} (hu : γ + 1 ≤ u) (hu2 : 2 ≤ u)
    (hA : 4 * (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) < u)
    (hdu : 3 * u + 1 + (3 * (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) + 1) / 2
      ≤ finrank k F - r)
    (J : Finset (F →ₐ[k] Ω)) (hJ : J.card + u = r) {τ : F →ₐ[k] Ω} (hτ : τ ∉ J) :
    ∃ a ∈ WJ w J τ, a ≠ 0 ∧ ∃ h1 : (1 : FJ J τ) ∈ (WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹),
      finrank (kJ J) ↥((WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹)) = u + 1 ∧
      CurveThrough ((WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹)) h1
        (u + (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ))) := by
  set B := 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) with hB
  have hWJ := finrank_WJ hsym hw J hτ (by omega) (by omega)
  have hFJ := finrank_FJ hsym J hτ
  have hne : WJ w J τ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hWJ; omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha0' : a⁻¹ ≠ 0 := inv_ne_zero ha0
  set W' := (WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹) with hW'
  have h1 : (1 : FJ J τ) ∈ W' := ⟨a, ha, by simp [inv_mul_cancel₀ ha0]⟩
  have hW'd : finrank (kJ J) W' = u + 1 := by
    rw [hW', finrank_map_mulLeft ha0']; omega
  have hW'2 : finrank (kJ J) ↥(W' * W') = finrank (kJ J) ↥(WJ w J τ * WJ w J τ) := by
    rw [hW', PtsBFull.map_mulLeft_mul, finrank_map_mulLeft (mul_ne_zero ha0' ha0')]
  have hup := finrank_WJ_mul_le hsym hw hwW hW2 hd hr hu J hJ hτ
  have hlow := finrank_mul_ge_of_symmetric (isSymmetric_FJ hsym J hτ) hne hne
  -- `γ_u := dim W'² - (2u+1)`
  obtain ⟨γu, hγu⟩ : ∃ γu, finrank (kJ J) ↥(W' * W') = 2 * u + 1 + γu :=
    ⟨finrank (kJ J) ↥(W' * W') - (2 * u + 1), by rw [hW'2]; omega⟩
  have hγB : γu ≤ B := by rw [hW'2] at hγu; omega
  have hcur := UPT.pts_A_of_upt (isSymmetric_FJ hsym J hτ) hupt W' h1 hu2 hW'd hγu
    (by omega) (by
      have : (3 * γu + 1) / 2 ≤ (3 * B + 1) / 2 := Nat.div_le_div_right (by omega)
      omega)
  exact ⟨a, ha, ha0, h1, hW'd, PtsB.curveThrough_mono hcur (by omega)⟩

end Castelnuovo.PtsC
