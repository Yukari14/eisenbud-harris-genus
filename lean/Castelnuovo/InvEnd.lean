import Castelnuovo.PtsEnd

/-!
# The quadratic inverse theorem: the final degree reduction

`eh_large_ranges.tex`, §4, end of the proof of Theorem `thm:inverse` ("Every quadric through
`Γ`, evaluated on the lift, gives a section of degree at most `2b_* < d` … the reduction at the
beginning of §`ss:flag` completes the proof").

`curveThrough_reduce`: a curve of degree `E` with `2E < d` through the points, where
`h_Γ(1) = r + 1`, `h_Γ(2) = 2r + 1 + γ` and `γ ≤ r − 2`, has degree at most `r + γ`.
Bézout makes the evaluation of the curve's quadrics injective, so `dim V² ≤ 2r + 1 + γ`;
Lemma `mix` for `V · V` gives `dim V² ≥ r + 1 + min(e, 2r − 1)`, and `3r > 2r + 1 + γ`.
-/

namespace Castelnuovo.Inverse

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.Sym
  Castelnuovo.PtsA Castelnuovo.PtsEnd

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem curveThrough_reduce [CharZero k] [FiniteDimensional k F] (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ E : ℕ}
    (hW : finrank k W = r + 1) (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hγ : γ + 2 ≤ r)
    (hd : 2 * E < finrank k F) (hcur : CurveThrough W h1 E) : CurveThrough W h1 (r + γ) := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  set V : Submodule k K := LinearMap.range L with hVdef
  haveI : FiniteDimensional k V := LinearMap.finiteDimensional_range L
  have h1V : (1 : K) ∈ V := ⟨⟨1, h1⟩, hL1⟩
  have hV0 : V ≠ ⊥ := fun h0 => one_ne_zero ((Submodule.mem_bot k).mp (h0 ▸ h1V))
  have hVG : V ≤ riemannRochSpace G := by rintro _ ⟨s, rfl⟩; exact hLG s
  obtain ⟨G₀, hG₀⟩ := exists_least_pole hK hV0 hVG
  have hG₀nn : 0 ≤ G₀ := PtsB.nonneg_of_one_mem (hG₀.1 h1V)
  have hG₀𝔓 : G₀.coeff 𝔓 = 0 := by
    obtain ⟨v, hvV, hv0, hvP⟩ := PtsB.exists_attains hG₀ 𝔓
    obtain ⟨s, rfl⟩ := hvV
    obtain ⟨hint, -⟩ := hLρ s
    have h1 := (𝔓.mem_integers_iff_ord_nonneg).mp hint
    have h2 := WeilDivisor.coeff_nonneg hG₀nn 𝔓
    omega
  have hLinj : Function.Injective L := by
    intro a b hab
    obtain ⟨ha, hρa⟩ := hLρ a
    obtain ⟨hb, hρb⟩ := hLρ b
    apply Subtype.ext
    rw [← hρa, ← hρb]
    congr 1
    exact Subtype.ext hab
  have hV1 : finrank k V = r + 1 := by
    rw [hVdef, LinearMap.finrank_range_of_inj hLinj, hW]
  have hdegG₀ : Divisor.degree G₀ ≤ (E : ℤ) :=
    (Divisor.degree_le_of_le (hG₀.2 hVG)).trans hdegG
  have hdegnn : 0 ≤ Divisor.degree G₀ := Divisor.degree_nonneg hG₀nn
  -- Bézout: the quadrics of the curve inject into `W²`
  have hbot : V ^ 2 ⊓ riemannRochSpace (2 • G₀ - WeilDivisor.ofPoint 𝔓) = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨-, hfL⟩
    rw [Submodule.mem_bot]
    by_contra hf0
    have h𝔓 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfL 𝔓
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hG₀𝔓,
      WeilDivisor.coeff_ofPoint_self] at h𝔓
    have hpos : 0 < 𝔓.ord f := by omega
    have hlt1 : 𝔓.valuation f < 1 := (𝔓.valuation_lt_one_iff_ord_pos hf0).mpr hpos
    have hfGG : f ∈ riemannRochSpace (G₀ + G₀) := by
      rw [← two_nsmul]
      exact riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg 𝔓)) hfL
    have hdegN : 2 * Divisor.degree G₀ < 𝔓.degree := by
      rw [degree_eq_of_surjective hρ]; omega
    exact hf0 (eq_zero_of_vanish hK hG₀nn 𝔓 hdegN hfGG hlt1)
  have hsq := finrank_sq_le hK hρ hLρ hG₀.1 hG₀𝔓
  rw [← hVdef, hbot, finrank_bot, zero_add, hW2] at hsq
  -- Lemma `mix` for `V · V`
  have hgenV : IntermediateField.adjoin k (V : Set K) = ⊤ := by
    rw [hVdef, LinearMap.coe_range]; exact hgen
  have hm := UPT.mixBound_of_upt hupt K hK hKk V V G₀ h1V le_rfl hgenV hG₀
  rw [hV1, ← pow_two] at hm
  have hβ : (Divisor.degree G₀).toNat ≤ r + γ := by
    rcases min_cases (Divisor.degree G₀).toNat (r + 1 - 1 + min (r + 1) (r + 1 - 1) - 1) with
      ⟨h4, _⟩ | ⟨h4, _⟩
    · rw [h4] at hm; omega
    · rw [h4] at hm
      have : min (r + 1) (r + 1 - 1) = r := by omega
      rw [this] at hm
      omega
  exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G₀, hρ, hL1, hLρ, hgen,
    by omega, fun w => hG₀.1 ⟨w, rfl⟩⟩

end Castelnuovo.Inverse
