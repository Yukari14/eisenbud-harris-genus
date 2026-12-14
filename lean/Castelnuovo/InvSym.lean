import Castelnuovo.InvBatch
import Castelnuovo.EnlargeSym

/-!
# The quadratic inverse theorem: Lemma `enlarge` along a good chain at a symmetric point

Source: `eh_large_ranges.tex`, §4, "Batches and the end of the proof".

`Castelnuovo.EnlargeSym.curveThrough_enlarge` with the hypothesis `2c + λ < r` (used there for
the phase one / phase two lift and for the final degree count) replaced by a good chain from `S`
to `W` over the algebraic closure (`GoodChainBar`), lifted batch by batch
(`Castelnuovo.Inverse.enlarge_chain`).

The final degree count (`mix`) gives `deg ≤ r + c + λ` only when the hyperplane section of the
new curve has at most `s + r − 1` points; otherwise it gives `2s + r − 1 ≤ dim SW`. This case is
excluded by the hypothesis `hcase` (either `dim SW + 2 ≤ 2s + r`, or the a priori bound
`e + T ≤ D` on the degree of the lift). `curveThrough_chain_max` needs no such hypothesis.
-/

namespace Castelnuovo.Inverse

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.Sym
  Castelnuovo.PtsA Castelnuovo.ConstGalois Castelnuovo.EnlargeSym
open scoped Classical TensorProduct

section Main

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The body of `curveThrough_chain_le`, over an abstract constant field extension. -/
theorem curveThrough_chain_core {k' K K' : Type} [Field k'] [Field K] [Field K']
    [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
    [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
    [Algebra.IsIntegral K K'] [IsAlgClosed k'] [Algebra.IsIntegral k k'] [CharZero k]
    [CharZero k'] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (hK : IsFunctionField k K) (hKk : IsIntegrallyClosedIn k K)
    (h : constantCompositum K k' K' = ⊤) {W S : Submodule k F} (hSW : S ≤ W)
    (h1S : (1 : F) ∈ S) (h1W : (1 : F) ∈ W) {r c lam e s D : ℕ} (hc : 1 ≤ c)
    (hS : finrank k S = s) (hsc : s + c = r + 1) (hW : finrank k W = r + 1)
    (hSWm : finrank k ↥(S * W) ≤ 2 * r + 1 + lam) (hchain : GoodChainBar k S W)
    (h2s : e + 1 ≤ 2 * s)
    (hdA : 3 * e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hdB : e + 2 * ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hD : r + c + lam ≤ D) (hd2 : 2 * D < finrank k F)
    (hcase : finrank k ↥(S * W) + 2 ≤ 2 * s + r ∨
      e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) ≤ D)
    {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F} {L : S →ₗ[k] K} {G : Divisor k K}
    (hρ : Function.Surjective ρ) (hL1 : L ⟨1, h1S⟩ = 1)
    (hLρ : ∀ s : S, ∃ h : L s ∈ 𝔓.integers, ρ ⟨L s, h⟩ = s)
    (hgen : IntermediateField.adjoin k (Set.range L) = ⊤) (hdegG : Divisor.degree G ≤ e)
    (hLG : ∀ s, L s ∈ riemannRochSpace G) : CurveThrough W h1W D := by
  obtain ⟨Sg, hSgdef⟩ : ∃ Sg, finrank k ↥(S * W) - finrank k ↥(S * S) = Sg := ⟨_, rfl⟩
  rw [hSgdef] at hdA hdB hcase
  haveI : Algebra.IsSeparable k F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  -- the exact pole divisor of the given lift
  set V : Submodule k K := LinearMap.range L with hVdef
  haveI : FiniteDimensional k V := LinearMap.finiteDimensional_range L
  have h1V : (1 : K) ∈ V := ⟨⟨1, h1S⟩, hL1⟩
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
  have hdegG₀ : Divisor.degree G₀ ≤ e :=
    (Divisor.degree_le_of_le (hG₀.2 hVG)).trans hdegG
  have hdegG₀nn : 0 ≤ Divisor.degree G₀ := Divisor.degree_nonneg hG₀nn
  set e₀ := (Divisor.degree G₀).toNat with he₀
  have he₀' : Divisor.degree G₀ = e₀ := (Int.toNat_of_nonneg hdegG₀nn).symm
  have he₀e : e₀ ≤ e := by omega
  -- the constant field extension
  haveI : ∀ P : Place k K, Finite {P' : Place k' K' // P'.restrict k K = P} := fun P =>
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK h P).to_subtype
  have hK' : IsFunctionField k' K' := hK.of_constantCompositum_eq_top h
  haveI : Module.IsTorsionFree k k' := DivisionSemiring.to_moduleIsTorsionFree
  haveI : IsAlgClosure k k' := ⟨inferInstance, inferInstance⟩
  haveI : Normal k k' := IsAlgClosure.normal k k'
  haveI : IsGalois k k' := {}
  have hdeg : ∀ Q : Place k' K', Q.degree = 1 := fun Q =>
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hK'
  have hsym' := symm_of_isSymmetric hsym (IsAlgClosure.equiv k k' (AlgebraicClosure k))
  -- the `d` marks
  obtain ⟨E, P, hP, hPE, hPg⟩ := exists_marks hKk h hK hdeg hsym' hρ
  have hPinj : Function.Injective P := by
    intro i j hij
    apply E.injective
    rw [← hPE i, ← hPE j]
    exact resEmb_congr h hij _ _ _ _ hρ
  let vec : F →ₐ[k] (Fin (finrank k F) → k') := AlgHom.pi (fun i => E i)
  have hli : ∀ {ι : Type} {v : ι → F}, LinearIndependent k v →
      LinearIndependent k' (fun i => vec.toLinearMap (v i)) := by
    intro ι v hv
    have h1 := linearIndependent_valVec (Ω := k') hv
    have h2 := h1.map' (LinearEquiv.funCongrLeft k' k' E).toLinearMap (LinearEquiv.ker _)
    have heq : (fun i => vec.toLinearMap (v i)) =
        (LinearEquiv.funCongrLeft k' k' E).toLinearMap ∘ (fun i => valVec k k' (v i)) := by
      funext i m
      simp [vec, valVec, LinearEquiv.funCongrLeft_apply]
    rw [heq]; exact h2
  have hdim : ∀ U : Submodule k F,
      finrank k' (Submodule.span k' (vec.toLinearMap '' U)) = finrank k U :=
    fun U => finrank_span_image vec.toLinearMap hli U
  have hLint : ∀ (s : S) i, (P i).valuation
      (algebraMap K K' (L s) - algebraMap k' K' (vec.toLinearMap s i)) < 1 := by
    intro s i
    obtain ⟨hs, hρs⟩ := hLρ s
    have := resEmb_spec h (hP i) (hdeg _) hρ ⟨L s, hs⟩
    rw [hρs, hPE i] at this
    exact this
  -- the starting map `σ` on the span of the values of `S`
  obtain ⟨σ, hσdom, hσval⟩ :=
    exists_sigma vec.toLinearMap hli S ((IsScalarTower.toAlgHom k K K').toLinearMap ∘ₗ L)
  have hσval' : ∀ (s : S) (hs : vec.toLinearMap s ∈ σ.domain),
      σ ⟨_, hs⟩ = algebraMap K K' (L s) := by
    intro s hs; rw [hσval s hs]; rfl
  set G' := Divisor.conorm k' K' G₀ with hG'def
  have hGP : ∀ i, G'.coeff (P i) = 0 := by
    intro i
    rw [Divisor.coeff_conorm, hP i, hG₀𝔓, mul_zero]
  have he' : Divisor.degree G' = e₀ := by
    rw [Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h G₀, he₀']
  have hLG' : ∀ s : S, algebraMap K K' (L s) ∈ riemannRochSpace G' := by
    intro s
    rw [hG'def, riemannRochSpace_conorm_eq_span hKk h hK G₀]
    exact Submodule.subset_span ⟨L s, hG₀.1 ⟨s, rfl⟩, rfl⟩
  have hσ : FitsOn P G' 0 σ := by
    have key : ∀ x (hx : x ∈ Submodule.span k' (vec.toLinearMap '' S)) (hx' : x ∈ σ.domain),
        Fits P G' 0 (σ ⟨x, hx'⟩) x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro hx'
        obtain ⟨s, hs, rfl⟩ := hx
        rw [hσval' ⟨s, hs⟩ hx']
        refine ⟨by rw [add_zero]; exact hLG' ⟨s, hs⟩, fun i => ?_⟩
        rw [WeilDivisor.coeff_zero, zero_sub]
        exact le_exp_neg_one_of_lt_one (hLint ⟨s, hs⟩ i)
      | zero =>
        intro hx'
        have : (⟨0, hx'⟩ : σ.domain) = 0 := rfl
        rw [this, LinearPMap.map_zero]
        exact fits_zero G' 0
      | add x y hx hy ihx ihy =>
        intro hxy'
        have hx' : x ∈ σ.domain := hσdom ▸ hx
        have hy' : y ∈ σ.domain := hσdom ▸ hy
        have : (⟨x + y, hxy'⟩ : σ.domain) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [this, LinearPMap.map_add]
        exact (ihx hx').add (ihy hy')
      | smul a x hx ihx =>
        intro hax'
        have hx' : x ∈ σ.domain := hσdom ▸ hx
        have : (⟨a • x, hax'⟩ : σ.domain) = a • ⟨x, hx'⟩ := rfl
        rw [this, LinearPMap.map_smul]
        exact (ihx hx').smul a
    intro t
    exact key t (hσdom ▸ t.2) t.2
  have h1mem : vec.toLinearMap 1 ∈ σ.domain := by
    rw [hσdom]; exact Submodule.subset_span ⟨1, h1S, rfl⟩
  have hσ1 : σ ⟨_, h1mem⟩ = 1 := by
    rw [hσval' ⟨1, h1S⟩ h1mem, hL1, map_one]
  have hbir : Birational (LinearMap.range σ.toFun) := by
    refine ⟨1, ⟨⟨_, h1mem⟩, hσ1⟩, one_ne_zero, ?_⟩
    rw [eq_top_iff, ← adjoin_image_eq_top_of_constantCompositum_eq_top hgen h]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    have hs : vec.toLinearMap s ∈ σ.domain := by
      rw [hσdom]; exact Submodule.subset_span ⟨s, s.2, rfl⟩
    exact ⟨algebraMap K K' (L s), ⟨⟨_, hs⟩, hσval' s hs⟩, div_one _⟩
  -- the numerical hypotheses of `enlarge`
  -- the numerical hypotheses of `enlarge_chain`
  set Wb := Submodule.span k' (vec.toLinearMap '' W) with hWbdef
  have hσs : finrank k' σ.domain = s := by rw [hσdom, hdim]; exact hS
  have hSb : finrank k' σ.domain + c = r + 1 := by rw [hσs]; exact hsc
  have hWb : finrank k' Wb = r + 1 := by rw [hdim]; exact hW
  have hmulspan : ∀ X Y : Submodule k F,
      Submodule.span k' (vec.toLinearMap '' X) * Submodule.span k' (vec.toLinearMap '' Y) =
        Submodule.span k' (vec.toLinearMap '' ↑(X * Y)) := by
    intro X Y
    apply le_antisymm
    · rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨a * b, Submodule.mul_mem_mul ha hb, ?_⟩
      simp [map_mul]
    · rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.mul_induction_on (C := fun z => vec.toLinearMap z ∈
          Submodule.span k' (vec.toLinearMap '' X) * Submodule.span k' (vec.toLinearMap '' Y))
        hz (fun a ha b hb => by
          have e1 : vec.toLinearMap (a * b) = vec.toLinearMap a * vec.toLinearMap b := by
            simp [map_mul]
          rw [e1]
          exact Submodule.mul_mem_mul (Submodule.subset_span ⟨a, ha, rfl⟩)
            (Submodule.subset_span ⟨b, hb, rfl⟩))
        (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  have hSWb : finrank k' ↥(σ.domain * Wb) = finrank k ↥(S * W) := by
    rw [hσdom, hWbdef, hmulspan, hdim]
  have hSSb : finrank k' ↥(σ.domain * σ.domain) = finrank k ↥(S * S) := by
    rw [hσdom, hmulspan, hdim]
  have hSWbm : finrank k' ↥(σ.domain * Wb) ≤ 2 * r + 1 + lam := by rw [hSWb]; exact hSWm
  have hSg' : finrank k' ↥(σ.domain * Wb) ≤ finrank k' ↥(σ.domain * σ.domain) + Sg := by
    rw [hSWb, hSSb]; omega
  have h2s' : e₀ + 1 ≤ 2 * finrank k' σ.domain := by rw [hσs]; omega
  have hd' : 3 * e₀ + ((e₀ + 1 - finrank k' σ.domain) + 3 * Sg) < finrank k F := by
    rw [hσs]; omega
  have hcase' : finrank k' ↥(σ.domain * Wb) + 2 ≤ 2 * finrank k' σ.domain + r ∨
      e₀ + ((e₀ + 1 - finrank k' σ.domain) + 3 * Sg) ≤ D := by
    rw [hσs, hSWb]
    rcases hcase with h' | h'
    · left; omega
    · right; omega
  -- the good chain in the value model
  have hchain' : GoodChain k' σ.domain Wb := by
    let Φ : k' ⊗[k] F →ₐ[k'] (Fin (finrank k F) → k') :=
      Algebra.TensorProduct.lift (Algebra.ofId k' _) vec (fun _ _ => Commute.all _ _)
    have hΦ : ∀ m : F, Φ (Algebra.TensorProduct.includeRight m) = vec m := by
      intro m
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul]
    have hΦinj : Function.Injective Φ := by
      let B := Module.finBasis k F
      let Bt := Algebra.TensorProduct.basis k' B
      have hli' : LinearIndependent k' (fun i => Φ (Bt i)) := by
        have e1 : (fun i => Φ (Bt i)) = fun i => vec.toLinearMap (B i) := by
          funext i
          rw [Algebra.TensorProduct.basis_apply, ← Algebra.TensorProduct.includeRight_apply, hΦ]
          rfl
        rw [e1]; exact hli B.linearIndependent
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [← Bt.sum_repr x] at hx ⊢
      rw [map_sum] at hx
      simp only [map_smul] at hx
      have h0 := Fintype.linearIndependent_iff.mp hli' _ hx
      simp [h0]
    have hmap : ∀ X : Submodule k F, (bc k' X).map Φ.toLinearMap =
        Submodule.span k' (vec.toLinearMap '' X) := by
      intro X
      rw [bc, Submodule.map_span, ← Set.image_comp]
      congr 1
      apply Set.image_congr
      intro m _
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
      exact hΦ m
    have h1 := (hchain k').map Φ hΦinj
    rw [hmap, hmap, ← hσdom] at h1
    exact h1
  let cE : (k' ≃ₐ[k] k') → Equiv.Perm (F →ₐ[k] k') := fun g =>
    { toFun := fun φ => (g : k' →ₐ[k] k').comp φ
      invFun := fun φ => (g.symm : k' →ₐ[k] k').comp φ
      left_inv := fun φ => by ext; simp
      right_inv := fun φ => by ext; simp }
  let πg : (k' ≃ₐ[k] k') → Equiv.Perm (Fin (finrank k F)) := fun g =>
    E.trans ((cE g).trans E.symm)
  have hπg : ∀ g l, placeEquiv hKk h g (P l) = P (πg g l) := fun g l => hPg g l
  have hπvec : ∀ g (u : F) l, vec.toLinearMap u (πg g l) = g (vec.toLinearMap u l) := by
    intro g u l
    simp [πg, cE, vec]
  have hTinv : ∀ (g : k' ≃ₐ[k] k') (t : Fin (finrank k F) → k'), t ∈ Wb →
      (fun l => g.symm (t (πg g l))) ∈ Wb := by
    intro g t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      have : (fun l => g.symm (vec.toLinearMap u (πg g l))) = vec.toLinearMap u := by
        funext l; rw [hπvec]; simp
      rw [this]; exact Submodule.subset_span ⟨u, hu, rfl⟩
    | zero =>
      have : (fun l => g.symm ((0 : Fin (finrank k F) → k') (πg g l))) = 0 := by
        funext l; simp
      rw [this]; exact zero_mem _
    | add x y _ _ hx hy =>
      have : (fun l => g.symm ((x + y) (πg g l))) =
          (fun l => g.symm (x (πg g l))) + (fun l => g.symm (y (πg g l))) := by
        funext l; simp
      rw [this]; exact add_mem hx hy
    | smul a x _ hx =>
      have : (fun l => g.symm ((a • x) (πg g l))) = g.symm a • (fun l => g.symm (x (πg g l))) := by
        funext l; simp
      rw [this]; exact Submodule.smul_mem _ _ hx
  have htrG' : ∀ g, tr hKk h g G' = G' := by
    intro g
    apply tr_eq_self
    intro Q
    rw [hG'def, Divisor.coeff_conorm, Divisor.coeff_conorm, restrict_placeEquiv,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h]
  have hgal : ∀ τ : (Fin (finrank k F) → k') →ₗ.[k'] K', σ ≤ τ → τ.domain = Wb →
      ∀ R : Divisor k' K', IsLeast {R | 0 ≤ R ∧ FitsOn P G' R τ} R →
        Divisor.degree R ≤ (((e₀ + 1 - finrank k' σ.domain) + 3 * Sg : ℕ) : ℤ) → ∀ i j, R.coeff (P i) = R.coeff (P j) := by
    intro τ _ hτdom R hR hRdeg i j
    obtain ⟨g, hg⟩ := hsym' (Equiv.swap (E i) (E j))
    have hgi : πg g i = j := by
      show E.symm ((g : k' →ₐ[k] k').comp (E i)) = j
      rw [hg, Equiv.swap_apply_left, Equiv.symm_apply_apply]
    have hR0 : 0 ≤ R := hR.1.1
    have hfitsR : FitsOn P G' (tr hKk h g R) τ := by
      intro t
      have ht : (t : Fin (finrank k F) → k') ∈ Wb := hτdom ▸ t.2
      have hs : (fun l => g.symm ((t : Fin (finrank k F) → k') (πg g l))) ∈ τ.domain := by
        have := hTinv g _ ht
        rwa [← hτdom] at this
      have h1 := fits_galAct hKk h g (πg g) (hπg g) (htrG' g) (hR.1.2 ⟨_, hs⟩)
        (t' := (t : Fin (finrank k F) → k')) (fun l => by simp)
      have h2 := hR.1.2 t
      have heq := Fits.eq hK' hdeg hPinj hGP h2 h1 (by
        have := degree_sup_le hR0 (tr_nonneg hKk h g hR0)
        rw [degree_tr hKk h hdeg] at this
        omega)
      rw [heq]; exact h1
    have hle : R ≤ tr hKk h g R := hR.2 ⟨tr_nonneg hKk h g hR0, hfitsR⟩
    have hReq : R = tr hKk h g R :=
      Divisor.eq_of_le_of_degree_eq hK' hle (degree_tr hKk h hdeg g R).symm
    calc R.coeff (P i) = (tr hKk h g R).coeff (placeEquiv hKk h g (P i)) :=
          (coeff_tr hKk h g R (P i)).symm
      _ = R.coeff (P j) := by rw [← hReq, hπg, hgi]
  -- apply `enlarge_chain` over `k̄`
  obtain ⟨τ, hστ, hτdom, hτint, G'', hG''r, hG''deg⟩ :=
    enlarge_chain hK' hdeg hPinj hGP he' hσ hbir hchain' hc hSb hWb hSWbm hSg' h2s' hd' hgal
      (hupt k' K' hK') hD hcase'
  -- Galois descent of the enlarged map
  have hmem : ∀ w : W, vec.toLinearMap w ∈ τ.domain := fun w => by
    rw [hτdom]; exact Submodule.subset_span ⟨w, w.2, rfl⟩
  have hτσ : ∀ (s : S) (hs : vec.toLinearMap s ∈ τ.domain),
      τ ⟨_, hs⟩ = algebraMap K K' (L s) := by
    intro s hs
    have hs' : vec.toLinearMap s ∈ σ.domain := by
      rw [hσdom]; exact Submodule.subset_span ⟨s, s.2, rfl⟩
    rw [← hσval' s hs']
    exact (hστ.2 (x := ⟨_, hs'⟩) (y := ⟨_, hs⟩) rfl).symm
  have h1τ : τ ⟨_, hmem ⟨1, h1W⟩⟩ = 1 := by
    rw [hτσ ⟨1, h1S⟩, hL1, map_one]
  have hG''0 : 0 ≤ G'' := PtsB.nonneg_of_one_mem (hG''r ⟨_, h1τ⟩)
  have hfits0 : ∀ w : W, Fits P 0 G'' (τ ⟨_, hmem w⟩) (vec.toLinearMap w) := by
    intro w
    refine ⟨by rw [zero_add]; exact hG''r ⟨_, rfl⟩, fun i => ?_⟩
    refine le_trans (le_exp_neg_one_of_lt_one (hτint ⟨_, hmem w⟩ i)) ?_
    rw [WithZero.exp_le_exp]
    have := WeilDivisor.coeff_nonneg hG''0 (P i)
    omega
  have hfix : ∀ (w : W) (g : k' ≃ₐ[k] k'),
      galAct hKk h g (τ ⟨_, hmem w⟩) = τ ⟨_, hmem w⟩ := by
    intro w g
    have h1 := fits_galAct hKk h g (πg g) (hπg g) (map_zero _) (hfits0 w)
      (t' := vec.toLinearMap w) (fun l => hπvec g w l)
    have heq := Fits.eq hK' hdeg hPinj (fun i => rfl) (hfits0 w) h1 (by
      have := degree_sup_le hG''0 (tr_nonneg hKk h g hG''0)
      rw [degree_tr hKk h hdeg] at this
      rw [map_zero, zero_add]
      omega)
    exact heq.symm
  have hdesc : ∀ w : W, ∃ y : K, algebraMap K K' y = τ ⟨_, hmem w⟩ := fun w =>
    exists_eq_of_fixed hKk h _ (hfix w)
  choose Lf hLf using hdesc
  have hLf_add : ∀ x y : W, Lf (x + y) = Lf x + Lf y := by
    intro x y
    apply (algebraMap K K').injective
    rw [map_add, hLf, hLf, hLf, ← LinearPMap.map_add]
    congr 1
    apply Subtype.ext
    simp
  have hLf_smul : ∀ (a : k) (x : W), Lf (a • x) = a • Lf x := by
    intro a x
    apply (algebraMap K K').injective
    have e1 : (⟨vec.toLinearMap ↑(a • x), hmem (a • x)⟩ : τ.domain) =
        (algebraMap k k' a) • ⟨vec.toLinearMap x, hmem x⟩ := by
      apply Subtype.ext; funext m; simp [Algebra.smul_def]
    rw [hLf, e1, LinearPMap.map_smul, Algebra.smul_def a (Lf x), map_mul, hLf,
      Algebra.smul_def, ← IsScalarTower.algebraMap_apply k k' K',
      ← IsScalarTower.algebraMap_apply k K K']
  let L' : W →ₗ[k] K :=
    { toFun := Lf
      map_add' := hLf_add
      map_smul' := fun a x => by simp only [RingHom.id_apply]; exact hLf_smul a x }
  have hL'alg : ∀ w : W, algebraMap K K' (L' w) = τ ⟨_, hmem w⟩ := hLf
  have hL'S : ∀ s : S, L' ⟨s, hSW s.2⟩ = L s := by
    intro s
    apply (algebraMap K K').injective
    rw [hL'alg]
    exact hτσ s _
  have hL'1 : L' ⟨1, h1W⟩ = 1 := by
    have := hL'S ⟨1, h1S⟩
    rw [hL1] at this
    exact this
  have hd0 : 0 < finrank k F := Module.finrank_pos
  let i₀ : Fin (finrank k F) := ⟨0, hd0⟩
  have hL'lift : ∀ w : W, ∃ hw : L' w ∈ 𝔓.integers, ρ ⟨L' w, hw⟩ = w := by
    intro w
    have hint := hτint ⟨_, hmem w⟩ i₀
    rw [← hL'alg w] at hint
    have hle : (P i₀).valuation (algebraMap K K' (L' w)) ≤ 1 := by
      have e2 : algebraMap K K' (L' w) = (algebraMap K K' (L' w) -
          algebraMap k' K' (vec.toLinearMap w i₀)) + algebraMap k' K' (vec.toLinearMap w i₀) := by
        ring
      rw [e2]
      exact (Valuation.map_add _ _ _).trans (max_le hint.le (val_const_le_one _ _))
    have hmemI : L' w ∈ 𝔓.integers := by
      rw [val_algebraMap_of_restrict h (hP i₀)] at hle
      exact (𝔓.mem_integers_iff).mpr hle
    refine ⟨hmemI, ?_⟩
    have hinj : Function.Injective (E i₀) := (E i₀).toRingHom.injective
    apply hinj
    conv_lhs => rw [← hPE i₀, resEmb_apply]
    exact evalAt_eq hint
  have hL'gen : IntermediateField.adjoin k (Set.range L') = ⊤ := by
    rw [eq_top_iff, ← hgen]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨s, hSW s.2⟩, hL'S s⟩
  -- the exact pole divisor of the new lift
  set V' : Submodule k K := LinearMap.range L' with hV'def
  haveI : FiniteDimensional k V' := LinearMap.finiteDimensional_range L'
  have h1V' : (1 : K) ∈ V' := ⟨⟨1, h1W⟩, hL'1⟩
  have hV'0 : V' ≠ ⊥ := fun h0 => one_ne_zero ((Submodule.mem_bot k).mp (h0 ▸ h1V'))
  obtain ⟨D0, hD0⟩ := exists_le_riemannRochSpace hK V'
  obtain ⟨GK, hGK⟩ := exists_least_pole hK hV'0 hD0
  have hcon := isLeast_conorm hK hKk h V' GK hGK
  have hbcle : UPT.bc k' K' V' ≤ riemannRochSpace G'' := by
    rw [UPT.bc, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    show algebraMap K K' (L' w) ∈ riemannRochSpace G''
    rw [hL'alg]
    exact hG''r ⟨_, rfl⟩
  have hGKle : Divisor.conorm k' K' GK ≤ G'' := hcon.2 hbcle
  have hdegGK : Divisor.degree GK ≤ ((D : ℕ) : ℤ) := by
    have h1 := Divisor.degree_le_of_le hGKle
    rw [Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h GK] at h1
    exact h1.trans hG''deg
  exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L', GK, hρ, hL'1, hL'lift, hL'gen,
    hdegGK, fun w => hGK.1 ⟨w, rfl⟩⟩

/-- **Lemma `enlarge` along a good chain**, with a degree bound `D ≥ r + c + λ` and the
hypothesis `hcase` excluding the long-hyperplane-section case of the final count. -/
theorem curveThrough_chain_le [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) {W S : Submodule k F} (hSW : S ≤ W) (h1S : (1 : F) ∈ S)
    (h1W : (1 : F) ∈ W) {r c lam e s D : ℕ} (hc : 1 ≤ c) (hS : finrank k S = s)
    (hsc : s + c = r + 1) (hW : finrank k W = r + 1)
    (hSWm : finrank k ↥(S * W) ≤ 2 * r + 1 + lam) (hchain : GoodChainBar k S W)
    (h2s : e + 1 ≤ 2 * s)
    (hdA : 3 * e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hdB : e + 2 * ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hD : r + c + lam ≤ D) (hd2 : 2 * D < finrank k F)
    (hcase : finrank k ↥(S * W) + 2 ≤ 2 * s + r ∨
      e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) ≤ D)
    (hcur : CurveThrough S h1S e) : CurveThrough W h1W D := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  obtain ⟨F', k', hac, hint, h⟩ := UPT.exists_algClosed_compositum (k := k) K
  haveI := hac
  haveI := hint
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.IsAlgebraic K F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  haveI : Algebra.IsIntegral K F' := inferInstance
  exact curveThrough_chain_core hsym hupt hK hKk h hSW h1S h1W hc hS hsc hW hSWm hchain h2s
    hdA hdB hD hd2 hcase hρ hL1 hLρ hgen hdegG hLG

/-- **Lemma `enlarge` along a good chain at a symmetric point**: a curve of degree `e` through
`S ⊆ W` gives a curve of degree at most `r + c + λ` through `W`, provided the hyperplane section
count closes (`hcase`). -/
theorem curveThrough_chain [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) {W S : Submodule k F} (hSW : S ≤ W) (h1S : (1 : F) ∈ S)
    (h1W : (1 : F) ∈ W) {r c lam e s : ℕ} (hc : 1 ≤ c) (hS : finrank k S = s)
    (hsc : s + c = r + 1) (hW : finrank k W = r + 1)
    (hSWm : finrank k ↥(S * W) ≤ 2 * r + 1 + lam) (hchain : GoodChainBar k S W)
    (h2s : e + 1 ≤ 2 * s)
    (hdA : 3 * e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hdB : e + 2 * ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hd2 : 2 * (r + c + lam) < finrank k F)
    (hcase : finrank k ↥(S * W) + 2 ≤ 2 * s + r ∨
      e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) ≤ r + c + lam)
    (hcur : CurveThrough S h1S e) : CurveThrough W h1W (r + c + lam) :=
  curveThrough_chain_le hsym hupt hSW h1S h1W hc hS hsc hW hSWm hchain h2s hdA hdB le_rfl hd2 hcase
    hcur

/-- **Lemma `enlarge` along a good chain, unconditional form**: the degree is at most
`max (r + c + λ) (e + T)`, `T = (e + 1 − s) + 3 (dim SW − dim S²)`. -/
theorem curveThrough_chain_max [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) {W S : Submodule k F} (hSW : S ≤ W) (h1S : (1 : F) ∈ S)
    (h1W : (1 : F) ∈ W) {r c lam e s : ℕ} (hc : 1 ≤ c) (hS : finrank k S = s)
    (hsc : s + c = r + 1) (hW : finrank k W = r + 1)
    (hSWm : finrank k ↥(S * W) ≤ 2 * r + 1 + lam) (hchain : GoodChainBar k S W)
    (h2s : e + 1 ≤ 2 * s)
    (hdA : 3 * e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hdB : e + 2 * ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))) <
      finrank k F)
    (hd2 : 2 * (r + c + lam) < finrank k F)
    (hd3 : 2 * (e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S)))) <
      finrank k F)
    (hcur : CurveThrough S h1S e) :
    CurveThrough W h1W
      (max (r + c + lam) (e + ((e + 1 - s) + 3 * (finrank k ↥(S * W) - finrank k ↥(S * S))))) :=
  curveThrough_chain_le hsym hupt hSW h1S h1W hc hS hsc hW hSWm hchain h2s hdA hdB
    (le_max_left _ _) (by omega) (Or.inr (le_max_right _ _)) hcur

end Main

/-- The numerical hypotheses of `curveThrough_chain` in the application. -/
theorem chain_numerics {r γ d s c lam SW S2 gS e : ℕ} (hr : 2 ≤ r) (hγr : γ + 2 ≤ r)
    (hd : 7 * (r + γ) + 2 ≤ d) (hsc : s + c = r + 1) (hc : 1 ≤ c) (hcl : c + lam ≤ γ)
    (hSW : SW ≤ 2 * r + 1 + lam) (hSW' : 2 * r + 1 ≤ SW) (hS2 : S2 = 2 * (s - 1) + 1 + gS)
    (hs : 3 ≤ s) (hgS : gS ≤ lam) (hgS' : gS + 2 ≤ s - 1) (hS2SW : S2 ≤ SW)
    (he : e ≤ s - 1 + gS) :
    e + 1 ≤ 2 * s ∧ 3 * e + ((e + 1 - s) + 3 * (SW - S2)) < d ∧
      e + 2 * ((e + 1 - s) + 3 * (SW - S2)) < d ∧ 2 * (r + c + lam) < d ∧
      2 * (e + ((e + 1 - s) + 3 * (SW - S2))) < d := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.curveThrough_chain
#print axioms Castelnuovo.Inverse.curveThrough_chain_max
