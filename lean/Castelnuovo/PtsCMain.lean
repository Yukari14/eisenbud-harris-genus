import Castelnuovo.PtsCDesc
import Castelnuovo.PtsEnd

/-!
# Theorem `pts`, case (C)

Assembly: level curves at levels `b, b + 1, b + 2` (`exists_lvl`, `b = 4B + 1`), restoration of
the coordinates of `J₀` (`exists_restored`), the Galois action (`exists_aut`), descent to `k`
(`curveThrough_of_aut`), and the final degree bound (`PtsEnd.pts_end`).
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
open scoped Classical

section Main

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]

local notation "Ω" => AlgebraicClosure k

/-- **Theorem `pts`, case (C), with the level `b` as a parameter.** -/
theorem pts_C_of_b (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hW : finrank k W = r + 1)
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ)
    (hd : 2 * r + 2 * γ + 3 ≤ finrank k F) {b : ℕ} (hγb : γ + 2 ≤ b) (hb2 : 2 ≤ b)
    (hBb : 4 * BB k F r γ < b) (hbr : b < r)
    (hdr : 3 * b + 7 + (3 * BB k F r γ + 1) / 2 ≤ finrank k F - r) :
    CurveThrough W h1 (r + γ) := by
  set B := BB k F r γ with hB
  -- coordinates
  let bW : Basis (Fin (r + 1)) k W := Module.finBasisOfFinrankEq k W hW
  set w : Fin (r + 1) → F := fun m => (bW m : F) with hwdef
  have hw : LinearIndependent k w :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hwW : Submodule.span k (Set.range w) = W := by
    have : Set.range w = W.subtype '' Set.range bW := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, bW.span_eq, Submodule.map_subtype_top]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Fin (r + 1) → k, ∑ m, c₁ m • w m = 1 := by
    rw [← hwW] at h1
    exact (Submodule.mem_span_range_iff_exists_fun k).mp h1
  -- the set `J₀` and its dual forms
  have hdF : finrank k F = Fintype.card (F →ₐ[k] Ω) := (card_emb).symm
  obtain ⟨J₀, -, hJ₀c⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (F →ₐ[k] Ω)))
    (n := r - b) (by rw [Finset.card_univ, ← hdF]; omega)
  have hJ₀ : J₀.card + b = r := by omega
  obtain ⟨lm, hlam⟩ := exists_dual hsym hw J₀ (by omega)
  -- level curves
  obtain ⟨K', _, k', _, _, ε, Φ, G, P, C₀⟩ := exists_lvl hsym hupt hw hwW hW2 hd (by omega)
    (u := b) (by omega) (by omega) (by omega) (by omega) hlam J₀ subset_rfl hJ₀
  have hlvl : ∀ J ⊆ J₀, ∀ u, J.card + u = r → b + 1 ≤ u → u ≤ b + 2 →
      ∃ (K₁ : Type) (_ : Field K₁) (k₁ : Type) (_ : Field k₁) (_ : Algebra k₁ K₁)
        (ε₁ : Ω →+* k₁) (Φ₁ : MvPolynomial (Fin (r + 1)) Ω →+* K₁) (G₁ : Divisor k₁ K₁)
        (P₁ : (F →ₐ[k] Ω) → Place k₁ K₁), IsLvl w lm J (u + BB k F r γ) ε₁ Φ₁ G₁ P₁ :=
    fun J hJ u hu hu1 hu2 => exists_lvl hsym hupt hw hwW hW2 hd (by omega) (by omega) (by omega)
      (by omega) (by omega) hlam J hJ hu
  -- restoration
  obtain ⟨Φr, Gr, Pr, c, hrest⟩ := exists_restored hlam hsym hw hwW hW2 hd (by omega) hJ₀
    (by omega) (by omega) (by omega) hlvl C₀
  -- the normalizing form
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card (J := J₀) (by omega)
  obtain ⟨ν, hνJ, hν'⟩ := exists_nu hlam
    (fun J hJ σ hσ => piJ_ne_zero hsym hw lm hJ hσ) (by omega) hi₀
  have hν : lc ν (pts k w i₀) = 1 := by
    have := hν' ∅ (Finset.empty_subset _)
    rwa [piJ_empty] at this
  have hΦν : Φ (linPoly ν) ≠ 0 :=
    C₀.curve.linPoly_ne hi₀ (by rw [hν' J₀ subset_rfl]; exact one_ne_zero)
  have hgen : Subfield.closure (Set.range
      (deh ((algebraMap k' K').comp ε) (Φr.comp (substL (projF w lm J₀))) ν)) = ⊤ := by
    rw [hrest]; exact C₀.gen_deh hΦν
  have hJne : J₀.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hσ₀ : (Finset.univ : Finset (F →ₐ[k] Ω)).Nonempty := Finset.univ_nonempty_iff.mpr
    ⟨IsAlgClosed.lift⟩
  obtain ⟨σ₁, -⟩ := hσ₀
  have hc₁Φ : Φr (linPoly fun m => algebraMap k Ω (c₁ m)) ≠ 0 := by
    refine c.curve.linPoly_ne (Finset.notMem_empty σ₁) ?_
    beta_reduce
    rw [piJ_empty, lc_hat_pts, hc₁, map_one]
    exact one_ne_zero
  have hΦrν : Φr (linPoly ν) ≠ 0 :=
    c.curve.linPoly_ne (Finset.notMem_empty i₀) (by beta_reduce; rw [piJ_empty, hν]; exact one_ne_zero)
  -- descent
  have hcur : CurveThrough W h1 (r + B) :=
    curveThrough_of_aut hsym hw hwW h1 (by omega) hc₁ c.surj c.hK c.hdeg c.curve.hC c.curve.mem
      c.degG (fun σ => by
        obtain ⟨h, hh⟩ := c.curve.near_lin (Finset.notMem_empty σ)
        refine ⟨h, fun c' => ?_⟩
        have := hh c'
        beta_reduce at this
        rwa [piJ_empty] at this) hΦrν (c.gen_deh hΦrν)
      (fun g => exists_aut hlam hsym hw hwW hW2 hd hJ₀ (by omega) hJne (by omega) hνJ hi₀ hν c
        hgen hc₁Φ g)
  exact PtsEnd.pts_end hsym hupt W h1 (by omega) hW hW2 hd (by omega) hcur


/-- **Theorem `pts`, case (C).** With `B = 2γ + ⌊(2γ+1)² / (d - 2r - 1 - γ)⌋`, if
`r ≥ 4B + 3` and `d - r ≥ 12B + 10 + ⌈3B/2⌉`, then the points lie on a curve of degree
at most `r + γ`. -/
theorem pts_C (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hW : finrank k W = r + 1)
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hγ : 1 ≤ γ)
    (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 4 * BB k F r γ + 3 ≤ r)
    (hdr : 12 * BB k F r γ + 10 + (3 * BB k F r γ + 1) / 2 ≤ finrank k F - r) :
    CurveThrough W h1 (r + γ) := by
  have hBγ : 2 * γ ≤ BB k F r γ := by unfold BB; exact Nat.le_add_right _ _
  exact pts_C_of_b hsym hupt W h1 hW hW2 hd (b := 4 * BB k F r γ + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- **Theorem `pts`, case (C), excess zero** (Castelnuovo's lemma in point form): for
`d ≥ 2r + 3`, `r ≥ 3` and `d - r ≥ 13`, a symmetric point with `dim W² = 2r + 1` lies on a
curve of degree at most `r`. -/
theorem pts_C_zero (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r : ℕ} (hW : finrank k W = r + 1)
    (hW2 : finrank k ↥(W * W) = 2 * r + 1) (hd : 2 * r + 3 ≤ finrank k F) (hr : 3 ≤ r)
    (hdr : 13 ≤ finrank k F - r) : CurveThrough W h1 r := by
  have hB : BB k F r 0 = 0 := by
    unfold BB
    rw [Nat.div_eq_of_lt (by omega)]
  have := pts_C_of_b hsym hupt W h1 hW (γ := 0) (by simpa using hW2) (by omega) (b := 2)
    (by omega) le_rfl (by omega) (by omega) (by rw [hB]; omega)
  simpa using this
/-- **Corollary.** For `r ≥ 24γ + 3` and `d - r ≥ 81γ + 10`. -/
theorem pts_C' (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hW : finrank k W = r + 1)
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hγ : 1 ≤ γ)
    (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 24 * γ + 3 ≤ r) (hdr : 81 * γ + 10 ≤ finrank k F - r) :
    CurveThrough W h1 (r + γ) := by
  have hq : (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) ≤ 4 * γ := by
    apply Nat.div_le_of_le_mul
    have hD : γ + 2 ≤ finrank k F - 2 * r - 1 - γ := by omega
    have : (2 * γ + 1) ^ 2 ≤ (γ + 2) * (4 * γ) := by nlinarith
    exact this.trans (Nat.mul_le_mul_right _ hD)
  have hB : BB k F r γ ≤ 6 * γ := by rw [BB]; omega
  exact pts_C hsym hupt W h1 hW hW2 hγ hd (by omega) (by omega)

end Main

end Castelnuovo.PtsC
