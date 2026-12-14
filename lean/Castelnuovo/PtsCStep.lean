import Castelnuovo.PtsCLvl

/-!
# Theorem `pts`, case (C): one restored coordinate

`step`: the curve at level `J.erase p` is isomorphic to the curve at level `J` with the
coordinate `λ_p` restored: `Φ_J(ℓ_c) + c(x_p) y = h · e(Φ_{J∖p}(ℓ_c))`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Step

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

variable (hsym : IsSymmetric k F) {w : Fin (r + 1) → F} (hw : LinearIndependent k w)
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)

include hsym hw hlam in
/-- **One restored coordinate.** -/
theorem step {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : BB k F r γ < r)
    {J : Finset (F →ₐ[k] Ω)} (hJJ : J ⊆ J₀) {u : ℕ} (hJ : J.card + u = r) (hu : γ + 2 ≤ u)
    (huB : BB k F r γ < u) {p : F →ₐ[k] Ω} (hp : p ∈ J) {e₁ e₂ : ℕ}
    (hn₁ : 2 * e₁ < finrank k F - J.card) (hn₂ : 2 * e₂ < finrank k F - J.card + 1)
    {k₁ K₁ : Type} [Field k₁] [Field K₁] [Algebra k₁ K₁] {ε₁ : Ω →+* k₁}
    {Φ₁ : MvPolynomial (Fin (r + 1)) Ω →+* K₁} {G₁ : Divisor k₁ K₁}
    {P₁ : (F →ₐ[k] Ω) → Place k₁ K₁} (C₁ : IsLvl w lm J e₁ ε₁ Φ₁ G₁ P₁)
    {k₂ K₂ : Type} [Field k₂] [Field K₂] [Algebra k₂ K₂] {ε₂ : Ω →+* k₂}
    {Φ₂ : MvPolynomial (Fin (r + 1)) Ω →+* K₂} {G₂ : Divisor k₂ K₂}
    {P₂ : (F →ₐ[k] Ω) → Place k₂ K₂} (C₂ : IsLvl w lm (J.erase p) e₂ ε₂ Φ₂ G₂ P₂) :
    ∃ (e : K₂ ≃+* K₁) (h y : K₁), h ≠ 0 ∧
      (∀ a, e (algebraMap k₂ K₂ (ε₂ a)) = algebraMap k₁ K₁ (ε₁ a)) ∧
      ∀ c, Φ₁ (linPoly c) + algebraMap k₁ K₁ (ε₁ (lc c (pts k w p))) * y =
        h * e (Φ₂ (linPoly c)) := by
  set ι₁ := (algebraMap k₁ K₁).comp ε₁ with hι₁
  set ι₂ := (algebraMap k₂ K₂).comp ε₂ with hι₂
  have hJe : J.erase p ⊆ J₀ := (Finset.erase_subset p J).trans hJJ
  have hJcard : (J.erase p).card + 1 = J.card := Finset.card_erase_add_one hp
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by
    rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  -- the projected curve
  set Ψ := Φ₂.comp (substL (projF w lm J)) with hΨ
  have cΨ : IsCurve ε₂ Ψ G₂ P₂ {σ | σ ∉ J} (fun σ => piJ w lm J (pts k w σ)) := by
    have h1 := C₂.curve.subst (projF w lm J) (piJ w lm J) (fun c x => lc_projF J c x)
      (S' := {σ | σ ∉ J}) (fun σ hσ h => hσ (Finset.mem_of_mem_erase h)) (fun σ hσ => by
        show piJ w lm J (piJ w lm (J.erase p) (pts k w σ)) ≠ 0
        rw [piJ_piJ hlam hJJ (Finset.erase_subset p J)]
        exact piJ_ne_zero hsym hw lm (by omega) hσ)
    have hv : (fun σ => piJ w lm J (piJ w lm (J.erase p) (pts k w σ))) =
        fun σ => piJ w lm J (pts k w σ) :=
      funext fun σ => piJ_piJ hlam hJJ (Finset.erase_subset p J) _
    rw [hv] at h1
    exact h1
  -- the normalizing form
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card (J := J) (by omega)
  obtain ⟨σ₂, hσ₂, hσ₂i⟩ := exists_two_notMem (J := J) (by omega) i₀
  obtain ⟨ν₀, hν₀⟩ := exists_norm (piJ_ne_zero hsym hw lm (J := J) (by omega) hi₀)
  set ν := projF w lm J ν₀ with hνdef
  have hνJ : ∀ q ∈ J, lc ν (pts k w q) = 0 := fun q hq => by
    rw [hνdef, lc_projF, piJ_pts hlam hJJ hq, map_zero]
  have hν : lc ν (piJ w lm J (pts k w i₀)) = 1 := by
    rw [hνdef, lc_projF, piJ_piJ hlam hJJ subset_rfl]; exact hν₀
  -- Tool T
  have hS₁ : ∀ σ, piJ w lm J (pts k w σ) ≠ 0 → σ ∈ {σ | σ ∉ J} :=
    fun σ h hσ => h (piJ_pts hlam hJJ hσ)
  have hq₁ := C₁.quad hsym hw hlam hJJ (by omega) hn₁
  have hq₂ : ∀ q : QuadraticForm Ω (Fin (r + 1) → Ω),
      (∀ s, q (piJ w lm J (pts k w s)) = 0) → Ψ (quadPoly q) = 0 := fun q hq =>
    C₂.bezout hsym hw hlam (Finset.erase_subset p J) hJJ (by omega)
      (by rw [← hJcard]; omega) q hq
  have htang := finrank_tang_piJ hsym hw hh2 hd hlam hJJ hJ hu hi₀
  have hli := piJ_li2 hsym hw lm (J := J) (by omega) hi₀ hσ₂ (Ne.symm hσ₂i)
  have hker := ker_deh_eq two_ne_zero C₁.curve cΨ hS₁ hS₁ hq₁ hq₂ hi₀ hi₀ hν htang hli
  have hΦ₁ν : Φ₁ (linPoly ν) ≠ 0 := C₁.curve.linPoly_ne hi₀ (by rw [hν]; exact one_ne_zero)
  obtain ⟨e₀, he₀⟩ := exists_hom_of_ker_eq _ _ hker
    (ratio_of_closure_eq_top _ (C₁.gen_deh hΦ₁ν))
  -- the relation
  obtain ⟨q, hq, σ₃, hσ₃, hpol⟩ := exists_rel hsym hw hwW hW2 hd hr hlam hJJ hJ (by omega) huB hp
  obtain ⟨c₀, hc₀⟩ := exists_lc_eq ((QuadraticMap.polarBilin q (pts k w p)).comp (piL w lm J))
  have hc₀' : ∀ y, lc c₀ y = QuadraticMap.polar q (pts k w p) (piJ w lm J y) := fun y => by
    rw [hc₀]; simp [piL_apply]
  have hqp : q (pts k w p) = 0 := by
    have := hq p
    rwa [piJ_pts_self hlam hJe (hJJ hp) (Finset.notMem_erase p J)] at this
  have hrel := rel_poly hlam hJJ hp q hqp hc₀'
  have hc₀J : ∀ q' ∈ J, lc c₀ (pts k w q') = 0 := fun q' hq' => by
    rw [hc₀', piJ_pts hlam hJJ hq', QuadraticMap.polar_zero_right]
  have hpc₀ : projF w lm J c₀ = c₀ := projF_eq_self hc₀J
  have hpν : projF w lm J ν = ν := projF_eq_self hνJ
  have hΨlin : ∀ c, Ψ (linPoly c) = Φ₂ (linPoly (projF w lm J c)) := fun c => by
    rw [hΨ, RingHom.comp_apply, substL_linPoly _ (piJ w lm J) (fun c x => lc_projF J c x)]
  have hΦ₂dec : ∀ c, Φ₂ (linPoly c) =
      Ψ (linPoly c) + ι₂ (lc c (pts k w p)) * Φ₂ (linPoly (lm p)) := by
    intro c
    rw [hΨlin]
    conv_lhs => rw [linPoly_decomp w lm J c]
    rw [map_add, map_sum, Finset.sum_eq_single p]
    · rw [map_mul, C₂.curve.hC]; rfl
    · intro q' hq' hq'p
      rw [map_mul, C₂.lam q' (Finset.mem_erase.mpr ⟨hq'p, hq'⟩), mul_zero]
    · intro h; exact absurd hp h
  have hΨc₀ : Ψ (linPoly c₀) ≠ 0 := cΨ.linPoly_ne hσ₃ (by
    show lc c₀ (piJ w lm J (pts k w σ₃)) ≠ 0
    rw [hc₀', piJ_piJ hlam hJJ subset_rfl]; exact hpol)
  have hlamp : Φ₂ (linPoly (lm p)) = -Ψ (quadPoly q) / Ψ (linPoly c₀) := by
    have h0 : Φ₂ (substL (projF w lm (J.erase p)) (quadPoly q)) = 0 :=
      C₂.bezout hsym hw hlam subset_rfl hJe (by omega) (by rw [Nat.sub_self]; omega) q hq
    rw [hrel, map_add, map_mul] at h0
    have e1 : Φ₂ (linPoly c₀) = Ψ (linPoly c₀) := by rw [hΨlin, hpc₀]
    have e2 : Φ₂ (substL (projF w lm J) (quadPoly q)) = Ψ (quadPoly q) := rfl
    rw [e1, e2] at h0
    rw [eq_div_iff hΨc₀]
    linear_combination h0
  have hΨν : Ψ (linPoly ν) ≠ 0 := cΨ.linPoly_ne hi₀ (by rw [hν]; exact one_ne_zero)
  have hΦ₂ν : Φ₂ (linPoly ν) = Ψ (linPoly ν) := by rw [hΨlin, hpν]
  -- surjectivity
  obtain ⟨ν₂, hν₂⟩ := C₂.one
  have hgenΨ : Subfield.closure (Set.range (deh ι₂ Ψ ν)) = ⊤ := by
    refine closure_deh_top C₂.curve.hC' cΨ.hC' C₂.gen hν₂ hΨν (fun c => ?_)
    have e1 : Φ₂ (linPoly c) / Ψ (linPoly ν) = deh ι₂ Ψ ν (linPoly c) -
        deh ι₂ Ψ ν (C (lc c (pts k w p))) * deh ι₂ Ψ ν (quadPoly q) /
          deh ι₂ Ψ ν (linPoly c₀) := by
      rw [deh_linPoly cΨ.hC', deh_C, deh_quadPoly cΨ.hC', deh_linPoly cΨ.hC', hΦ₂dec, hlamp]
      field_simp
      ring
    rw [e1]
    have hm : ∀ f, deh ι₂ Ψ ν f ∈ Subfield.closure (Set.range (deh ι₂ Ψ ν)) :=
      fun f => Subfield.subset_closure ⟨f, rfl⟩
    exact sub_mem (hm _) (div_mem (mul_mem (hm _) (hm _)) (hm _))
  have hsurj : Function.Surjective e₀ := by
    have hle : Subfield.closure (Set.range (deh ι₂ Ψ ν)) ≤ e₀.fieldRange := by
      rw [Subfield.closure_le]
      rintro _ ⟨f, rfl⟩
      exact ⟨_, he₀ f⟩
    intro y
    exact hle (hgenΨ ▸ Subfield.mem_top y)
  set E₀ := RingEquiv.ofBijective e₀ ⟨e₀.injective, hsurj⟩ with hE₀
  have hE₀a : ∀ x, E₀ x = e₀ x := fun x => rfl
  have hι : ∀ a, E₀.symm (ι₂ a) = ι₁ a := by
    intro a
    apply E₀.injective
    rw [RingEquiv.apply_symm_apply, hE₀a]
    have := he₀ (C a)
    rw [deh_C, deh_C] at this
    exact this.symm
  have hA0 : E₀.symm (Φ₂ (linPoly ν)) ≠ 0 := by
    rw [hΦ₂ν]; exact (map_ne_zero _).mpr hΨν
  refine ⟨E₀.symm, Φ₁ (linPoly ν) / E₀.symm (Φ₂ (linPoly ν)),
    Φ₁ (linPoly ν) * E₀.symm (Φ₂ (linPoly (lm p)) / Φ₂ (linPoly ν)),
    div_ne_zero hΦ₁ν hA0, fun a => hι a, fun c => ?_⟩
  have h1 := he₀ (linPoly c)
  rw [deh_linPoly C₁.curve.hC', deh_linPoly cΨ.hC'] at h1
  have h2 : Φ₁ (linPoly c) / Φ₁ (linPoly ν) = E₀.symm (Ψ (linPoly c) / Ψ (linPoly ν)) := by
    rw [← h1, ← hE₀a, RingEquiv.symm_apply_apply]
  rw [div_eq_iff hΦ₁ν, map_div₀, ← hΦ₂ν] at h2
  have hc' : E₀.symm (Φ₂ (linPoly c)) =
      E₀.symm (Ψ (linPoly c)) + ι₁ (lc c (pts k w p)) * E₀.symm (Φ₂ (linPoly (lm p))) := by
    rw [hΦ₂dec c, map_add, map_mul, hι]
  rw [h2, map_div₀, hc']
  show _ + ι₁ (lc c (pts k w p)) * _ = _
  field_simp

end Step

end Castelnuovo.PtsC
