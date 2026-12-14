import Castelnuovo.PtsCAlg
import Castelnuovo.EnlargeSym

/-!
# Theorem `pts`, case (C): base change of a curve to a prescribed algebraic closure

* `bezout`: a function in `L(D)` vanishing to total order `> deg D` at distinct places is `0`.
* `exists_bc`: a curve through `W' ⊆ F₀` over `k₀` (with `F₀/k₀` symmetric), base changed to the
  algebraic closure: a function field `K'` over an algebraically closed `k'`, an identification
  `ε : Ω → k'` of a prescribed algebraic closure `Ω` of `k₀`, and for every `k₀`-embedding
  `ψ : F₀ → Ω` a place `P ψ` where the lift takes the values `ψ`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry Castelnuovo.Enlarge Castelnuovo.EnlargeSym Castelnuovo.PtsA
  Castelnuovo.Sym
open scoped Classical

section Bezout

variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K]

theorem coeff_sum_ofPoint (S : Finset (Place k' K)) (m : Place k' K → ℕ) (Q : Place k' K) :
    (∑ R ∈ S, (m R : ℤ) • WeilDivisor.ofPoint R).coeff Q = if Q ∈ S then (m Q : ℤ) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, WeilDivisor.coeff_add, ih, WeilDivisor.coeff_zsmul,
      coeff_ofPoint_ite]
    by_cases hQa : Q = a
    · subst hQa; simp [ha]
    · simp [Ne.symm hQa, hQa]

/-- **Bézout on a curve.** -/
theorem bezout (hK : IsFunctionField k' K) (hdeg : ∀ Q : Place k' K, Q.degree = 1)
    {D : Divisor k' K} {f : K} (hf : f ∈ riemannRochSpace D) (S : Finset (Place k' K))
    (m : Place k' K → ℕ) (hm : ∀ Q ∈ S, f ≠ 0 → -D.coeff Q + m Q ≤ Q.ord f)
    (hS : Divisor.degree D < ∑ Q ∈ S, (m Q : ℤ)) : f = 0 := by
  by_contra hf0
  set D' : Divisor k' K := D - ∑ Q ∈ S, (m Q : ℤ) • WeilDivisor.ofPoint Q with hD'
  have hsum := coeff_sum_ofPoint S m
  have hmem : f ∈ riemannRochSpace D' := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
    intro Q
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf Q
    rw [hD', WeilDivisor.coeff_sub, hsum]
    split_ifs with hQ
    · have := hm Q hQ hf0; linarith
    · linarith
  have hdeg' : Divisor.degree D' < 0 := by
    have e1 : Divisor.degree D' = Divisor.degree D - ∑ Q ∈ S, (m Q : ℤ) := by
      rw [hD', map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [map_zsmul, Divisor.degree_ofPoint, hdeg, smul_eq_mul, Nat.cast_one, mul_one]
    rw [e1]; linarith
  have := Enlarge.riemannRochSpace_eq_bot_of_degree_neg hK hdeg'
  rw [this] at hmem
  exact hf0 ((Submodule.mem_bot k').mp hmem)

end Bezout

section BC

variable {k₀ F₀ : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [FiniteDimensional k₀ F₀]
variable [CharZero k₀]
variable {Ωb : Type} [Field Ωb] [Algebra k₀ Ωb] [IsAlgClosure k₀ Ωb]

/-- **Base change of a curve through a symmetric point.** -/
theorem exists_bc (hsym : IsSymmetric k₀ F₀) {W' : Submodule k₀ F₀} {h1 : (1 : F₀) ∈ W'}
    {e : ℕ} (hcur : CurveThrough W' h1 e) :
    ∃ (K' : Type) (_ : Field K') (k' : Type) (_ : Field k') (_ : Algebra k' K')
      (_ : Algebra k₀ K'),
      IsFunctionField k' K' ∧ (∀ Q : Place k' K', Q.degree = 1) ∧
      ∃ (ε : Ωb →+* k') (L : W' →ₗ[k₀] K') (G : Divisor k' K')
        (P : (F₀ →ₐ[k₀] Ωb) → Place k' K'),
        Function.Surjective ε ∧ (∀ c : k₀, algebraMap k' K' (ε (algebraMap k₀ Ωb c)) = algebraMap k₀ K' c) ∧
        L ⟨1, h1⟩ = 1 ∧ Divisor.degree G ≤ e ∧ (∀ w, L w ∈ riemannRochSpace G) ∧
        (∀ ψ w, Near (P ψ) ((algebraMap k' K').comp ε) (L w) (ψ w)) ∧
        IntermediateField.adjoin k' (Set.range L) = ⊤ := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  obtain ⟨F', k', hac, hint, h⟩ := UPT.exists_algClosed_compositum (k := k₀) K
  haveI := hac
  haveI := hint
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k₀ k').injective
  haveI : Algebra.IsSeparable k₀ k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.IsAlgebraic K F' := isAlgebraic_of_constantCompositum_eq_top (k := k₀) h
  haveI : Algebra.IsIntegral K F' := inferInstance
  haveI : ∀ P : Place k₀ K, Finite {P' : Place k' F' // P'.restrict k₀ K = P} := fun P =>
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK h P).to_subtype
  have hK' : IsFunctionField k' F' := hK.of_constantCompositum_eq_top h
  haveI : Module.IsTorsionFree k₀ k' := DivisionSemiring.to_moduleIsTorsionFree
  haveI : IsAlgClosure k₀ k' := ⟨inferInstance, inferInstance⟩
  haveI : Normal k₀ k' := IsAlgClosure.normal k₀ k'
  have hdeg : ∀ Q : Place k' F', Q.degree = 1 := fun Q =>
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hK'
  have hsym' := symm_of_isSymmetric hsym (IsAlgClosure.equiv k₀ k' (AlgebraicClosure k₀))
  obtain ⟨E, P, hP, hPE, -⟩ := exists_marks hKk h hK hdeg hsym' hρ
  let ε : Ωb ≃ₐ[k₀] k' := IsAlgClosure.equiv k₀ Ωb k'
  let L' : W' →ₗ[k₀] F' := (IsScalarTower.toAlgHom k₀ K F').toLinearMap ∘ₗ L
  refine ⟨F', inferInstance, k', inferInstance, inferInstance, inferInstance, hK', hdeg,
    ε.toRingHom, L', Divisor.conorm k' F' G,
    fun ψ => P (E.symm ((ε : Ωb →ₐ[k₀] k').comp ψ)), ε.surjective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    show algebraMap k' F' (ε (algebraMap k₀ Ωb c)) = _
    rw [ε.commutes, ← IsScalarTower.algebraMap_apply]
  · show algebraMap K F' (L ⟨1, h1⟩) = 1
    rw [hL1, map_one]
  · rw [Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h G]; exact hdegG
  · intro w
    rw [riemannRochSpace_conorm_eq_span hKk h hK G]
    exact Submodule.subset_span ⟨L w, hLG w, rfl⟩
  · intro ψ w
    obtain ⟨hw, hρw⟩ := hLρ w
    have := resEmb_spec h (hP (E.symm ((ε : Ωb →ₐ[k₀] k').comp ψ))) (hdeg _) hρ ⟨L w, hw⟩
    rw [hρw, hPE, Equiv.apply_symm_apply] at this
    exact this
  · apply eq_top_iff.mpr
    intro x hx0; clear hx0
    set M := IntermediateField.adjoin k' (Set.range L') with hM
    have hK_le : ∀ y : K, algebraMap K F' y ∈ M := by
      intro y
      have hy : y ∈ IntermediateField.adjoin k₀ (Set.range L) := hgen ▸ IntermediateField.mem_top
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        obtain ⟨w, rfl⟩ := hz
        exact IntermediateField.subset_adjoin _ _ ⟨w, rfl⟩
      | algebraMap c =>
        rw [← IsScalarTower.algebraMap_apply k₀ K F', IsScalarTower.algebraMap_apply k₀ k' F']
        exact M.algebraMap_mem _
      | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | inv a _ ha => rw [map_inv₀]; exact M.inv_mem ha
      | mul a b _ _ ha hb => rw [map_mul]; exact M.mul_mem ha hb
    have hx : x ∈ constantCompositum K k' F' := h ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨c, rfl⟩ := hz
      exact M.algebraMap_mem c
    | algebraMap y => exact hK_le y
    | add a b _ _ ha hb => exact M.add_mem ha hb
    | inv a _ ha => exact M.inv_mem ha
    | mul a b _ _ ha hb => exact M.mul_mem ha hb

end BC

end Castelnuovo.PtsC
