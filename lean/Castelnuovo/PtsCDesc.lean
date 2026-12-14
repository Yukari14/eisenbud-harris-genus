import Castelnuovo.PtsCTwist

/-!
# Theorem `pts`, case (C): descent of the restored curve to `k`

A curve over `Ω` through all the points `pts σ`, with a Galois action (`exists_aut`) fixing the
ratios of `k`-rational coordinates and preserving the places over points fixed by the Galois
element, descends: `K_k = k(L(W))` inside its function field is a function field over `k` with
exact constants, the place over `σ₀` restricts to a place with residue field `F`, and the least
pole divisor of `L(W)` has degree at most that of the curve (`curveThrough_of_aut`).
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Desc

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

theorem lc_hat_pts (w : Fin (r + 1) → F) (c : Fin (r + 1) → k) (σ : F →ₐ[k] Ω) :
    lc (fun m => algebraMap k Ω (c m)) (pts k w σ) = σ (∑ m, c m • w m) := by
  rw [lc_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Algebra.smul_def]
  rfl

/-- **Descent.** -/
theorem curveThrough_of_aut (hsym : IsSymmetric k F) {w : Fin (r + 1) → F}
    (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) (h1 : (1 : F) ∈ W) (hr : 1 ≤ r)
    {c₁ : Fin (r + 1) → k} (hc₁ : ∑ m, c₁ m • w m = 1)
    {k' K : Type} [Field k'] [Field K] [Algebra k' K] {ε : Ω →+* k'}
    (hε : Function.Surjective ε) (hK : IsFunctionField k' K)
    (hdeg : ∀ Q : Place k' K, Q.degree = 1)
    {Φ : MvPolynomial (Fin (r + 1)) Ω →+* K} (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c))
    {G : Divisor k' K} {e : ℕ} (hmem : ∀ m, Φ (X m) ∈ riemannRochSpace G)
    (hdegG : Divisor.degree G ≤ e) {P : (F →ₐ[k] Ω) → Place k' K}
    (hnear : ∀ σ, ∃ h : K, ∀ c, Near (P σ) ((algebraMap k' K).comp ε) (h * Φ (linPoly c))
      (lc c (pts k w σ)))
    {ν : Fin (r + 1) → Ω} (hν : Φ (linPoly ν) ≠ 0)
    (hgen : Subfield.closure (Set.range (deh ((algebraMap k' K).comp ε) Φ ν)) = ⊤)
    (haut : ∀ g : Ω ≃ₐ[k] Ω, ∃ E : K ≃+* K,
      (∀ a, E (algebraMap k' K (ε a)) = algebraMap k' K (ε (g.symm a))) ∧
      (∀ c₀ : Fin (r + 1) → k, E (Φ (linPoly fun m => algebraMap k Ω (c₀ m)) /
          Φ (linPoly fun m => algebraMap k Ω (c₁ m))) =
        Φ (linPoly fun m => algebraMap k Ω (c₀ m)) /
          Φ (linPoly fun m => algebraMap k Ω (c₁ m))) ∧
      ∀ σ : F →ₐ[k] Ω, g.symm.toAlgHom.comp σ = σ → ∀ z, (P σ).valuation (E z) =
        (P σ).valuation z) :
    CurveThrough W h1 e := by
  set ι := (algebraMap k' K).comp ε with hι
  have hC' : ∀ c, Φ (C c) = ι c := hC
  -- the `k`-structures
  letI iA1 : Algebra k k' := (ε.comp (algebraMap k Ω)).toAlgebra
  letI iA2 : Algebra k K := ((algebraMap k' K).comp (ε.comp (algebraMap k Ω))).toAlgebra
  haveI : IsScalarTower k k' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halgK : ∀ t : k, algebraMap k K t = algebraMap k' K (ε (algebraMap k Ω t)) :=
    fun _ => rfl
  let εA : Ω →ₐ[k] k' := { ε with commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic k k' := ⟨fun y => by
    obtain ⟨a, rfl⟩ := hε y
    exact (Algebra.IsAlgebraic.isAlgebraic (R := k) a).algHom εA⟩
  haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  -- the normalizing coordinate
  obtain ⟨σ₀⟩ : Nonempty (F →ₐ[k] Ω) := ⟨IsAlgClosed.lift⟩
  have hD1 : Φ (linPoly fun m => algebraMap k Ω (c₁ m)) ≠ 0 := by
    obtain ⟨h, hh⟩ := hnear σ₀
    have := hh fun m => algebraMap k Ω (c₁ m)
    rw [lc_hat_pts, hc₁, map_one] at this
    exact right_ne_zero_of_mul (this.ne_zero (triv_algebraMap _ ε) one_ne_zero)
  set D1 := Φ (linPoly fun m => algebraMap k Ω (c₁ m)) with hD1def
  set g0 : Fin (r + 1) → K := fun m => Φ (X m) / D1 with hg0
  -- coordinates on `W`
  let bW : Basis (Fin (r + 1)) k W := (Basis.span hw).map (LinearEquiv.ofEq _ _ hwW)
  have hbW : ∀ m, (bW m : F) = w m := fun m => by simp [bW, Basis.span_apply]
  have hsum : ∀ x : W, ∑ m, bW.equivFun x m • w m = x := by
    intro x
    have := congrArg Subtype.val (bW.sum_equivFun x)
    rw [Submodule.coe_sum] at this
    simpa [hbW] using this
  let Lfun : W →ₗ[k] K := bW.constr k g0
  have hLfun : ∀ x : W, Lfun x = Φ (linPoly fun m => algebraMap k Ω (bW.equivFun x m)) / D1 := by
    intro x
    rw [Basis.constr_apply_fintype, map_linPoly hC', Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, halgK, hg0, mul_div_assoc]
    rfl
  -- the descended field
  set Kd : IntermediateField k K := IntermediateField.adjoin k (Set.range g0) with hKd
  have hg0mem : ∀ m, g0 m ∈ Kd := fun m => IntermediateField.subset_adjoin k _ ⟨m, rfl⟩
  have hLmem : ∀ x, Lfun x ∈ Kd := by
    intro x
    rw [Basis.constr_apply_fintype]
    exact sum_mem fun m _ => SMulMemClass.smul_mem _ (hg0mem m)
  let L : W →ₗ[k] Kd :=
    { toFun := fun x => ⟨Lfun x, hLmem x⟩
      map_add' := fun x y => Subtype.ext (map_add Lfun x y)
      map_smul' := fun a x => Subtype.ext (map_smul Lfun a x) }
  have hLval : ∀ x, ((L x : Kd) : K) = Lfun x := fun _ => rfl
  -- `K = Kd · k'`
  have hKmem : ∀ y (hy : y ∈ Kd), y ∈ constantCompositum Kd k' K := fun y hy =>
    IntermediateField.algebraMap_mem _ (⟨y, hy⟩ : Kd)
  have hCC : constantCompositum Kd k' K = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Subfield.closure (Set.range (deh ι Φ ν)) := by
      rw [hgen]; exact Subfield.mem_top y
    have hle : Subfield.closure (Set.range (deh ι Φ ν)) ≤
        (constantCompositum Kd k' K).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ ⟨z, rfl⟩
      show deh ι Φ ν z ∈ constantCompositum Kd k' K
      refine MvPolynomial.induction_on (motive := fun z =>
        deh ι Φ ν z ∈ constantCompositum Kd k' K) z (fun a => ?_) (fun p q hp hq => ?_)
        (fun p m hp => ?_)
      · rw [deh_C]; exact IntermediateField.subset_adjoin _ _ ⟨ε a, rfl⟩
      · rw [map_add]; exact add_mem hp hq
      · rw [map_mul]
        refine mul_mem hp ?_
        rw [deh_X]
        have e1 : Φ (X m) / Φ (linPoly ν) = g0 m / (Φ (linPoly ν) / D1) := by
          rw [hg0, div_div_div_cancel_right₀ hD1]
        rw [e1]
        refine div_mem (hKmem _ (hg0mem m)) ?_
        have e2 : Φ (linPoly ν) / D1 = ∑ m', algebraMap k' K (ε (ν m')) * g0 m' := by
          rw [map_linPoly hC', Finset.sum_div]
          refine Finset.sum_congr rfl fun m' _ => ?_
          rw [hg0, mul_div_assoc]
          rfl
        rw [e2]
        exact sum_mem fun m' _ =>
          mul_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩) (hKmem _ (hg0mem m'))
    exact hle hy
  haveI hKalg : Algebra.IsAlgebraic Kd K := isAlgebraic_of_constantCompositum_eq_top (k := k) hCC
  haveI : Algebra.IsIntegral Kd K := inferInstance
  -- `Kd` is a function field
  haveI : Finite (Set.range g0) := (Set.finite_range g0).to_subtype
  haveI : FaithfulSMul k Kd :=
    (faithfulSMul_iff_algebraMap_injective k Kd).mpr (algebraMap k Kd).injective
  haveI : FaithfulSMul Kd K :=
    (faithfulSMul_iff_algebraMap_injective Kd K).mpr (algebraMap Kd K).injective
  haveI : FaithfulSMul k k' :=
    (faithfulSMul_iff_algebraMap_injective k k').mpr (algebraMap k k').injective
  haveI : FaithfulSMul k' K :=
    (faithfulSMul_iff_algebraMap_injective k' K).mpr (algebraMap k' K).injective
  have htrK : Algebra.trdeg k K = 1 := by
    have h := lift_trdeg_add_eq k k' K
    rw [trdeg_eq_zero_iff.mpr inferInstance, hK.trdeg_eq_one] at h
    simpa using h.symm
  have hKd : IsFunctionField k Kd := by
    rw [isFunctionField_iff_trdeg_eq_one]
    have h := lift_trdeg_add_eq k Kd K
    rw [trdeg_eq_zero_iff.mpr hKalg, htrK] at h
    simpa using h
  -- the Galois action fixes `Kd`
  have hfixKd : ∀ (E : K ≃+* K) (g : Ω ≃ₐ[k] Ω),
      (∀ a, E (algebraMap k' K (ε a)) = algebraMap k' K (ε (g.symm a))) →
      (∀ c₀ : Fin (r + 1) → k, E (Φ (linPoly fun m => algebraMap k Ω (c₀ m)) / D1) =
        Φ (linPoly fun m => algebraMap k Ω (c₀ m)) / D1) → ∀ z ∈ Kd, E z = z := by
    intro E g hE1 hE2 z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have hs : (fun m' => algebraMap k Ω ((Pi.single m (1 : k) : Fin (r + 1) → k) m')) =
          Pi.single m 1 := by
        funext m'
        by_cases hm : m' = m
        · subst hm; simp
        · simp [Pi.single_apply, hm]
      have := hE2 (Pi.single m 1)
      rwa [hs, linPoly_single] at this
    | algebraMap t =>
      rw [halgK, hE1, AlgEquiv.commutes]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  -- exact constants
  have hKk : IsIntegrallyClosedIn k Kd := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨(algebraMap k Kd).injective, fun {x} hx => ?_⟩
    have hx' : IsIntegral k (x : K) := hx.map (IsScalarTower.toAlgHom k Kd K)
    have hx'' : IsIntegral k' (x : K) := hx'.tower_top
    haveI : IsAlgClosed k' :=
      IsAlgClosed.of_ringEquiv Ω k' (RingEquiv.ofBijective ε ⟨ε.injective, hε⟩)
    obtain ⟨b, hb⟩ : ∃ b, algebraMap k' K b = x := by
      haveI := IntermediateField.adjoin.finiteDimensional hx''
      haveI : Algebra.IsAlgebraic k' (IntermediateField.adjoin k' {(x : K)}) :=
        Algebra.IsAlgebraic.of_finite _ _
      have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
        (IntermediateField.adjoin k' {(x : K)})
      have hmem : (x : K) ∈ IntermediateField.adjoin k' {(x : K)} :=
        IntermediateField.mem_adjoin_simple_self k' _
      rw [hbot, IntermediateField.mem_bot] at hmem
      exact hmem
    obtain ⟨a, rfl⟩ := hε b
    have hfix : ∀ g : Ω ≃ₐ[k] Ω, g a = a := by
      intro g
      obtain ⟨E, hE1, hE2, -⟩ := haut g.symm
      have hx0 := hfixKd E g.symm hE1 hE2 (x : K) x.2
      rw [← hb, hE1, AlgEquiv.symm_symm] at hx0
      exact ε.injective ((algebraMap k' K).injective hx0)
    obtain ⟨t, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr hfix
    exact ⟨t, Subtype.ext hb⟩
  -- the place and its residue map
  haveI : ∀ Q : Place k Kd, Finite {P' : Place k' K // P'.restrict k Kd = Q} := fun Q =>
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hKd hCC Q).to_subtype
  have hd1 := hdeg (P σ₀)
  let res := EnlargeSym.resInt hCC (rfl : (P σ₀).restrict k Kd = (P σ₀).restrict k Kd) hd1
  let ψ : F →ₐ[k] k' := εA.comp σ₀
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  have hrange : ∀ x, res x ∈ ψ.range := by
    intro x
    have hb := evalAt_spec hd1 (EnlargeSym.val_le_one_of_restrict hCC rfl x)
    obtain ⟨a, ha⟩ := hε (evalAt (P σ₀) (algebraMap Kd K x))
    rw [← ha] at hb
    have hfixa : ∀ g ∈ σ₀.fieldRange.fixingSubgroup, g a = a := by
      intro g hg
      have hg' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg
      have hgσ : g.symm.toAlgHom.comp σ₀ = σ₀ := by
        ext f
        have := hg' (σ₀ f) ⟨f, rfl⟩
        show g.symm (σ₀ f) = σ₀ f
        rw [AlgEquiv.symm_apply_eq]
        exact this.symm
      obtain ⟨E, hE1, hE2, hE3⟩ := haut g
      have hz : E (algebraMap Kd K x) = algebraMap Kd K x :=
        hfixKd E g hE1 hE2 _ (x : Kd).2
      have h2 := hE3 σ₀ hgσ (algebraMap Kd K x - algebraMap k' K (ε a))
      rw [map_sub, hz, hE1] at h2
      have hn1 : Near (P σ₀) ι (algebraMap Kd K x) a := hb
      have hn2 : Near (P σ₀) ι (algebraMap Kd K x) (g.symm a) := by
        show (P σ₀).valuation (algebraMap Kd K x - algebraMap k' K (ε (g.symm a))) < 1
        rw [h2]; exact hb
      have := hn1.unique (triv_algebraMap _ ε) hn2
      have h3 := congrArg g this
      rwa [AlgEquiv.apply_symm_apply] at h3
    have hmem : a ∈ σ₀.fieldRange := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup σ₀.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hfixa
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.mp hmem
    refine (AlgHom.mem_range _).mpr ⟨f, ?_⟩
    show ε (σ₀ f) = evalAt (P σ₀) (algebraMap Kd K x)
    rw [hf, ha]
  let ρ : ((P σ₀).restrict k Kd).integers →ₐ[k] F :=
    (AlgEquiv.ofInjective ψ hψ).symm.toAlgHom.comp (res.codRestrict ψ.range hrange)
  have hρψ : ∀ x, ψ (ρ x) = res x := by
    intro x
    rw [← AlgEquiv.ofInjective_apply ψ hψ (ρ x)]
    simp [ρ]
  -- nearness of the lift
  have hnearL : ∀ x : W, Near (P σ₀) ι (Lfun x) (σ₀ x) := by
    intro x
    obtain ⟨h, hh⟩ := hnear σ₀
    have h1' := hh fun m => algebraMap k Ω (bW.equivFun x m)
    have h2' := hh fun m => algebraMap k Ω (c₁ m)
    rw [lc_hat_pts, hsum] at h1'
    rw [lc_hat_pts, hc₁, map_one] at h2'
    have hh0 : h ≠ 0 := left_ne_zero_of_mul (h2'.ne_zero (triv_algebraMap _ ε) one_ne_zero)
    have := h1'.div (triv_algebraMap _ ε) h2' one_ne_zero
    rw [div_one, mul_div_mul_left _ _ hh0] at this
    rwa [hLfun]
  have hlift : ∀ x : W, ∃ h : L x ∈ ((P σ₀).restrict k Kd).integers, ρ ⟨L x, h⟩ = x := by
    intro x
    have hle : (P σ₀).valuation (algebraMap Kd K (L x)) ≤ 1 :=
      (hnearL x).le_one (triv_algebraMap _ ε)
    have hval := EnlargeSym.val_algebraMap_of_restrict hCC
      (rfl : (P σ₀).restrict k Kd = (P σ₀).restrict k Kd) (L x)
    rw [hval] at hle
    refine ⟨(((P σ₀).restrict k Kd).mem_integers_iff).mpr hle, ?_⟩
    apply hψ
    rw [hρψ]
    show evalAt (P σ₀) (algebraMap Kd K (L x)) = ε (σ₀ x)
    exact evalAt_eq (hnearL x)
  -- the residue map is onto
  have hρs : Function.Surjective ρ := by
    obtain ⟨x₀, hx₀W, hx₀⟩ : ∃ x₀ ∈ W, x₀ ∉ Set.range (algebraMap k F) := by
      by_contra hall
      push_neg at hall
      have hle : W ≤ LinearMap.range (Algebra.linearMap k F) := fun x hx => by
        obtain ⟨t, ht⟩ := hall x hx
        exact ⟨t, ht⟩
      have h1' := Submodule.finrank_mono hle
      have h2' := LinearMap.finrank_range_le (Algebra.linearMap k F)
      rw [Module.finrank_self] at h2'
      have h3' : finrank k W = r + 1 := by
        rw [← hwW, finrank_span_eq_card hw, Fintype.card_fin]
      omega
    have htop := adjoin_simple_eq_top hsym hx₀
    have hsub : Algebra.adjoin k {x₀} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic x₀), htop, IntermediateField.top_toSubalgebra]
    have hle : Algebra.adjoin k {x₀} ≤ ρ.range := Algebra.adjoin_le (by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      obtain ⟨h, hρ⟩ := hlift ⟨x₀, hx₀W⟩
      exact ⟨_, hρ⟩)
    intro y
    have hy : y ∈ ρ.range := hle (hsub ▸ Algebra.mem_top)
    exact (AlgHom.mem_range _).mp hy
  -- generation
  have hgenL : IntermediateField.adjoin k (Set.range L) = ⊤ := by
    apply IntermediateField.lift_injective Kd
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    · have : IntermediateField.adjoin k (Set.range g0) ≤
          IntermediateField.adjoin k (Subtype.val '' Set.range L) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨m, rfl⟩
        refine IntermediateField.subset_adjoin _ _ ⟨L (bW m), ⟨_, rfl⟩, ?_⟩
        show Lfun (bW m) = g0 m
        exact Basis.constr_basis _ _ _ _
      exact this
  -- the normalization
  have hc₁W : bW.equivFun ⟨1, h1⟩ = c₁ := by
    have : bW.equivFun.symm c₁ = ⟨1, h1⟩ := by
      apply Subtype.ext
      rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul, hbW]
      exact hc₁
    rw [← this, LinearEquiv.apply_symm_apply]
  have hL1 : L ⟨1, h1⟩ = 1 := by
    apply Subtype.ext
    show Lfun ⟨1, h1⟩ = 1
    rw [hLfun, hc₁W]
    exact div_self hD1
  -- the pole divisor
  set V : Submodule k Kd := LinearMap.range L with hV
  haveI : FiniteDimensional k V := LinearMap.finiteDimensional_range L
  have hV0 : V ≠ ⊥ := by
    intro h0
    have : (1 : Kd) ∈ V := ⟨⟨1, h1⟩, hL1⟩
    rw [h0, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨D0, hD0⟩ := exists_le_riemannRochSpace hKd V
  obtain ⟨GK, hGK⟩ := exists_least_pole hKd hV0 hD0
  have hcon := EnlargeSym.isLeast_conorm hKd hKk hCC V GK hGK
  set zU : Kˣ := Units.mk0 D1⁻¹ (inv_ne_zero hD1) with hzU
  have hbc : UPT.bc k' K V ≤ riemannRochSpace (G - Divisor.principal hK zU) := by
    rw [UPT.bc, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    show Lfun x ∈ riemannRochSpace (G - Divisor.principal hK zU)
    rw [hLfun, div_eq_inv_mul]
    exact mul_mem_riemannRochSpace_sub_principal hK zU (map_linPoly_mem hC hmem _)
  have hGKle := hcon.2 hbc
  have hdegGK : Divisor.degree GK ≤ (e : ℤ) := by
    have h1' := Divisor.degree_le_of_le hGKle
    rw [Divisor.degree_conorm_of_constantCompositum_eq_top hKd hKk hCC GK, Divisor.degree_sub,
      Divisor.degree_principal, sub_zero] at h1'
    exact h1'.trans hdegG
  exact ⟨Kd, inferInstance, inferInstance, hKd, hKk, _, ρ, L, GK, hρs, hL1, hlift, hgenL,
    hdegGK, fun x => hGK.1 ⟨x, rfl⟩⟩

end Desc

end Castelnuovo.PtsC
