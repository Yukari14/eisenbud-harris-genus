import Castelnuovo.PtsCRest5

/-!
# Theorem `pts`, case (C): the Galois action on the restored curve

For `g ∈ Aut(Ω/k)` the conjugate `Φ ∘ g⁻¹` of a curve through all the points is again a curve
through all the points (`IsLvl.twist`), with the places permuted. By `lvl_equiv` it is isomorphic
to the original one; the isomorphism (`exists_aut`) is `g⁻¹`-semilinear on the constants, fixes
the ratios of `k`-rational coordinates, and preserves the places over the points fixed by `g`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Twist

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

variable {w : Fin (r + 1) → F}
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)

variable {k' K : Type} [Field k'] [Field K] [Algebra k' K] {ε : AlgebraicClosure k →+* k'}
  {Φ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K} {G : Divisor k' K}
  {P : (F →ₐ[k] AlgebraicClosure k) → Place k' K}

theorem map_linPoly' (f : Ω →+* Ω) (c : Fin (r + 1) → Ω) :
    MvPolynomial.map f (linPoly c) = linPoly (fun m => f (c m)) := by
  simp [linPoly, map_sum]

/-- **The Galois conjugate of a curve through all the points.** -/
theorem IsLvl.twist {e : ℕ} (c : IsLvl w lm ∅ e ε Φ G P) (g : Ω ≃ₐ[k] Ω) :
    IsLvl w lm ∅ e (ε.comp g.symm.toAlgHom.toRingHom)
      (Φ.comp (MvPolynomial.map g.symm.toAlgHom.toRingHom)) G
      (fun τ => P (g.symm.toAlgHom.comp τ)) where
  hK := c.hK
  hdeg := c.hdeg
  surj := fun x => by
    obtain ⟨a, rfl⟩ := c.surj x
    exact ⟨g a, by simp⟩
  curve := by
    refine ⟨fun a => ?_, fun m => ?_, fun σ hσ => c.curve.ne σ hσ, fun σ _ => ?_⟩
    · rw [RingHom.comp_apply, map_C, c.curve.hC]; rfl
    · rw [RingHom.comp_apply, map_X]; exact c.curve.mem m
    · obtain ⟨h, hh⟩ := c.curve.near (g.symm.toAlgHom.comp σ) (Finset.notMem_empty _)
      refine ⟨h, fun m => ?_⟩
      have := hh m
      simp only [piJ_empty, pts] at this ⊢
      unfold Near at this ⊢
      rw [RingHom.comp_apply, map_X]
      simpa using this
  degG := c.degG
  lam := fun p hp => absurd hp (Finset.notMem_empty p)
  gen := by
    rw [eq_top_iff, ← c.gen]
    apply Subfield.closure_mono
    rintro _ ⟨z, rfl⟩
    refine ⟨MvPolynomial.map g.toAlgHom.toRingHom z, ?_⟩
    rw [RingHom.comp_apply, MvPolynomial.map_map]
    congr 1
    have : g.symm.toAlgHom.toRingHom.comp g.toAlgHom.toRingHom = RingHom.id Ω := by
      ext a; simp
    rw [this, MvPolynomial.map_id]
  one := by
    obtain ⟨ν₁, h⟩ := c.one
    refine ⟨fun m => g (ν₁ m), ?_⟩
    rw [RingHom.comp_apply, map_linPoly']
    convert h using 3
    funext m
    simp

include hlam in
/-- **The Galois action on the restored curve.** -/
theorem exists_aut (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    {b e : ℕ} (hJ₀ : J₀.card + b = r) (hb : γ + 1 ≤ b) (hJne : J₀.Nonempty)
    (hnum : 2 * e < finrank k F + J₀.card - 1)
    {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0) {i₀ : F →ₐ[k] Ω}
    (hi₀ : i₀ ∉ J₀) (hν : lc ν (pts k w i₀) = 1)
    (c : IsLvl w lm ∅ e ε Φ G P)
    (hgen : Subfield.closure (Set.range
      (deh ((algebraMap k' K).comp ε) (Φ.comp (substL (projF w lm J₀))) ν)) = ⊤)
    {c₁ : Fin (r + 1) → k} (hc₁ : Φ (linPoly fun m => algebraMap k Ω (c₁ m)) ≠ 0)
    (g : Ω ≃ₐ[k] Ω) :
    ∃ E : K ≃+* K, (∀ a, E (algebraMap k' K (ε a)) = algebraMap k' K (ε (g.symm a))) ∧
      (∀ c₀ : Fin (r + 1) → k, E (Φ (linPoly fun m => algebraMap k Ω (c₀ m)) /
          Φ (linPoly fun m => algebraMap k Ω (c₁ m))) =
        Φ (linPoly fun m => algebraMap k Ω (c₀ m)) /
          Φ (linPoly fun m => algebraMap k Ω (c₁ m))) ∧
      ∀ σ : F →ₐ[k] Ω, g.symm.toAlgHom.comp σ = σ → ∀ z, (P σ).valuation (E z) =
        (P σ).valuation z := by
  set ι := (algebraMap k' K).comp ε with hι
  have hC := c.curve.hC'
  set ct := c.twist g with hct
  obtain ⟨E, hE⟩ := lvl_equiv hlam hsym hw hwW hW2 hd hJ₀ hb hJne hnum hνJ hi₀ hν c hgen ct
  set Φ' := Φ.comp (MvPolynomial.map g.symm.toAlgHom.toRingHom) with hΦ'
  set ι' := (algebraMap k' K).comp (ε.comp g.symm.toAlgHom.toRingHom) with hι'
  have hC' := ct.curve.hC'
  have hconst : ∀ a, E (ι a) = ι' a := by
    intro a
    have := hE (C a)
    rwa [deh_C, deh_C] at this
  have hΦν : Φ (linPoly ν) ≠ 0 :=
    c.curve.linPoly_ne (Finset.notMem_empty i₀) (by rw [piJ_empty, hν]; exact one_ne_zero)
  have hΦ'ν : Φ' (linPoly ν) ≠ 0 :=
    ct.curve.linPoly_ne (Finset.notMem_empty i₀) (by rw [piJ_empty, hν]; exact one_ne_zero)
  have hlin : ∀ c₀, E (Φ (linPoly c₀) / Φ (linPoly ν)) = Φ' (linPoly c₀) / Φ' (linPoly ν) := by
    intro c₀
    have := hE (linPoly c₀)
    rwa [deh_linPoly hC, deh_linPoly hC'] at this
  have hrat : ∀ c₀ : Fin (r + 1) → k, Φ' (linPoly fun m => algebraMap k Ω (c₀ m)) =
      Φ (linPoly fun m => algebraMap k Ω (c₀ m)) := by
    intro c₀
    rw [hΦ', RingHom.comp_apply, map_linPoly']
    congr 2
    funext m
    exact g.symm.commutes (c₀ m)
  refine ⟨E, hconst, fun c₀ => ?_, fun σ hσ z => ?_⟩
  · have e0 := hlin fun m => algebraMap k Ω (c₀ m)
    have e1 := hlin fun m => algebraMap k Ω (c₁ m)
    rw [hrat] at e0 e1
    rw [← div_div_div_cancel_right₀ hΦν, map_div₀, e0, e1, div_div_div_cancel_right₀ hΦ'ν,
      div_div_div_cancel_right₀ hΦν]
  · -- the place over `σ`
    have hrep : ∀ c₀, Φ' (linPoly c₀) = (Φ' (linPoly ν) / E (Φ (linPoly ν))) * E (Φ (linPoly c₀)) := by
      intro c₀
      have h1 := hlin c₀
      have hE0 : E (Φ (linPoly ν)) ≠ 0 := (map_ne_zero E).mpr hΦν
      rw [map_div₀, div_eq_div_iff hE0 hΦ'ν] at h1
      field_simp
      linear_combination -h1
    have hnear : NearPt ((fun τ => P (g.symm.toAlgHom.comp τ)) σ) ι' Φ' (pts k w σ) := by
      obtain ⟨h, hh⟩ := ct.curve.near σ (Finset.notMem_empty σ)
      refine ⟨h, fun m => ?_⟩
      have := hh m
      beta_reduce at this
      rwa [piJ_empty] at this
    beta_reduce at hnear
    rw [hσ] at hnear
    have hQ := nearPt_rep c.surj hconst hrep hnear
    have hu := lvl_uniq hlam hsym hw hwW hW2 hd hJ₀ hb hJne hnum hνJ hν c hgen σ hQ
    have := pullQ_valuation c.surj E hconst (P σ) z
    rw [hu] at this
    exact this.symm

end Twist

end Castelnuovo.PtsC
