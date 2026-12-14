import Castelnuovo.ConstGalois
import Castelnuovo.PtsB

/-!
# Lemma `enlarge` at a symmetric point over an arbitrary field of characteristic zero

`Castelnuovo.Enlarge.enlarge` works over an algebraically closed field, with the `d` points of the
hyperplane section as `d` rational places. Here a curve through `S ⊆ F` (a symmetric point of
degree `d = [F : k]`) is base changed to `K' = K · k̄`, where the place `𝔓` splits into `d`
rational places permuted transitively by `Aut(k̄ / k)` acting as `id ⊗ g`
(`Castelnuovo.ConstGalois.galAct`). Galois invariance of the unique small extension gives the
hypothesis `hgal` of `enlarge`, and Galois descent brings the enlarged map back to `K`.
-/

namespace Castelnuovo.EnlargeSym

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.Sym
  Castelnuovo.PtsA Castelnuovo.ConstGalois
open scoped Classical

section Transport

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
variable (hex : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤)

/-- Places transported by `id ⊗ g`. -/
noncomputable def placeEquiv (g : k' ≃ₐ[k] k') : Place k' K' ≃ Place k' K' :=
  Place.equivOfRingEquiv g.toRingEquiv (galAct hex h g).toRingEquiv
    (fun c => galAct_algebraMap' hex h g c)

theorem valuation_placeEquiv_apply (g : k' ≃ₐ[k] k') (P : Place k' K') (z : K') :
    (placeEquiv hex h g P).valuation (galAct hex h g z) = P.valuation z := by
  show P.valuation ((galAct hex h g).toRingEquiv.symm (galAct hex h g z)) = P.valuation z
  congr 1
  exact (galAct hex h g).symm_apply_apply z

theorem ord_placeEquiv_apply (g : k' ≃ₐ[k] k') (P : Place k' K') (z : K') :
    (placeEquiv hex h g P).ord (galAct hex h g z) = P.ord z := by
  rw [Place.ord_def, Place.ord_def, valuation_placeEquiv_apply]

theorem restrict_placeEquiv [Algebra.IsIntegral K K'] (g : k' ≃ₐ[k] k') (P : Place k' K') :
    (placeEquiv hex h g P).restrict k K = P.restrict k K := by
  rw [Place.restrict_eq_iff_integers_le]
  intro f hf
  rw [Place.mem_integers_iff, ← galAct_algebraMap hex h g f, valuation_placeEquiv_apply,
    ← Place.mem_integers_iff]
  exact (Place.mem_integers_restrict_iff k K P f).mp hf

/-- Divisors transported by `id ⊗ g`. -/
noncomputable def tr (g : k' ≃ₐ[k] k') (D : Divisor k' K') : Divisor k' K' :=
  WeilDivisor.pushforward (placeEquiv hex h g) D

theorem coeff_tr (g : k' ≃ₐ[k] k') (D : Divisor k' K') (P : Place k' K') :
    (tr hex h g D).coeff (placeEquiv hex h g P) = D.coeff P := by
  have := WeilDivisor.coeff_pullback (placeEquiv hex h g).injective (tr hex h g D) P
  rw [tr, WeilDivisor.pullback_pushforward] at this
  exact this.symm

theorem tr_add (g : k' ≃ₐ[k] k') (D E : Divisor k' K') :
    tr hex h g (D + E) = tr hex h g D + tr hex h g E :=
  map_add (WeilDivisor.pushforward (placeEquiv hex h g)) D E

theorem tr_nonneg (g : k' ≃ₐ[k] k') {D : Divisor k' K'} (hD : 0 ≤ D) : 0 ≤ tr hex h g D :=
  WeilDivisor.pushforward_nonneg hD _

theorem tr_eq_self (g : k' ≃ₐ[k] k') {D : Divisor k' K'}
    (hD : ∀ Q, D.coeff (placeEquiv hex h g Q) = D.coeff Q) : tr hex h g D = D := by
  apply WeilDivisor.ext
  intro Q
  obtain ⟨P, rfl⟩ := (placeEquiv hex h g).surjective Q
  rw [coeff_tr, hD]

theorem degree_tr (hdeg : ∀ Q : Place k' K', Q.degree = 1) (g : k' ≃ₐ[k] k')
    (D : Divisor k' K') : Divisor.degree (tr hex h g D) = Divisor.degree D := by
  rw [Divisor.degree_eq_weightedDegree, Divisor.degree_eq_weightedDegree, tr,
    WeilDivisor.weightedDegree_pushforward]
  have hw : ((fun P : Place k' K' => (P.degree : ℤ)) ∘ ⇑(placeEquiv hex h g)) =
      fun P => (P.degree : ℤ) := by
    funext Q; simp [hdeg]
  rw [hw]

theorem galAct_mem_rr (g : k' ≃ₐ[k] k') {D : Divisor k' K'} {f : K'}
    (hf : f ∈ riemannRochSpace D) : galAct hex h g f ∈ riemannRochSpace (tr hex h g D) := by
  by_cases hf0 : f = 0
  · rw [hf0, map_zero]; exact zero_mem _
  have hg0 : galAct hex h g f ≠ 0 := by
    intro h0; exact hf0 ((map_eq_zero_iff _ (galAct hex h g).injective).mp h0)
  rw [mem_riemannRochSpace_iff_neg_le_ord hg0]
  intro Q
  obtain ⟨P, rfl⟩ := (placeEquiv hex h g).surjective Q
  rw [coeff_tr, ord_placeEquiv_apply]
  exact (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P

/-- **Transport of fits** along `id ⊗ g`, which permutes the marked places by `π`. -/
theorem fits_galAct {d : ℕ} {P : Fin d → Place k' K'} (g : k' ≃ₐ[k] k')
    (π : Equiv.Perm (Fin d)) (hπ : ∀ l, placeEquiv hex h g (P l) = P (π l))
    {D R : Divisor k' K'} (hD : tr hex h g D = D) {f : K'} {t t' : Fin d → k'}
    (hf : Fits P D R f t) (ht' : ∀ l, t' (π l) = g (t l)) :
    Fits P D (tr hex h g R) (galAct hex h g f) t' := by
  refine ⟨?_, fun m => ?_⟩
  · have := galAct_mem_rr hex h g hf.1
    rwa [tr_add, hD] at this
  · obtain ⟨l, rfl⟩ := π.surjective m
    rw [ht' l, ← hπ l, ← galAct_algebraMap' hex h g, ← map_sub,
      valuation_placeEquiv_apply, coeff_tr]
    exact hf.2 l

end Transport


section Residue

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
variable [Algebra.IsIntegral K K']
variable (h : constantCompositum K k' K' = ⊤)
variable {F : Type} [Field F] [Algebra k F] {𝔓 : Place k K}

include h in
theorem val_algebraMap_of_restrict {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (x : K) :
    P'.valuation (algebraMap K K' x) = 𝔓.valuation x := by
  rw [Place.valuation_algebraMap_restrict k K P' x,
    Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, pow_one, hP']

include h in
theorem val_le_one_of_restrict {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (x : 𝔓.integers) :
    P'.valuation (algebraMap K K' x) ≤ 1 := by
  rw [val_algebraMap_of_restrict h hP']
  exact (𝔓.mem_integers_iff).mp x.2

/-- Reduction at a place above `𝔓`, on the valuation ring of `𝔓`. -/
noncomputable def resInt {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (hd1 : P'.degree = 1) :
    𝔓.integers →ₐ[k] k' where
  toFun x := evalAt P' (algebraMap K K' x)
  map_one' := by
    apply evalAt_eq
    simp
  map_mul' x y := by
    simp only [MulMemClass.coe_mul, map_mul]
    exact evalAt_mul hd1 (val_le_one_of_restrict h hP' x) (val_le_one_of_restrict h hP' y)
  map_zero' := by
    apply evalAt_eq
    simp
  map_add' x y := by
    simp only [AddMemClass.coe_add, map_add]
    exact evalAt_add hd1 (val_le_one_of_restrict h hP' x) (val_le_one_of_restrict h hP' y)
  commutes' c := by
    apply evalAt_eq
    rw [Place.coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply k K K',
      IsScalarTower.algebraMap_apply k k' K', sub_self, Valuation.map_zero]
    exact zero_lt_one

theorem resInt_apply {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (hd1 : P'.degree = 1)
    (x : 𝔓.integers) : resInt h hP' hd1 x = evalAt P' (algebraMap K K' x) := rfl

/-- The `k`-embedding `F ≅ 𝒪_𝔓/𝔪_𝔓 → k'` given by a place `P'` above `𝔓`. -/
noncomputable def resEmb {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (hd1 : P'.degree = 1)
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) : F →ₐ[k] k' :=
  AlgHom.liftOfSurjective ρ hρ (resInt h hP' hd1) (by
    intro x hx
    have hx' : x ∈ RingHom.ker ρ := hx
    rw [ker_eq_maximalIdeal hρ] at hx'
    have hv := (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp hx'
    show resInt h hP' hd1 x = 0
    rw [resInt_apply]
    apply evalAt_eq
    rw [map_zero, sub_zero, val_algebraMap_of_restrict h hP']
    exact hv)

theorem resEmb_apply {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (hd1 : P'.degree = 1)
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) (x : 𝔓.integers) :
    resEmb h hP' hd1 hρ (ρ x) = evalAt P' (algebraMap K K' x) :=
  AlgHom.liftOfSurjective_apply ρ hρ _ _ x

theorem resEmb_spec {P' : Place k' K'} (hP' : P'.restrict k K = 𝔓) (hd1 : P'.degree = 1)
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) (x : 𝔓.integers) :
    P'.valuation (algebraMap K K' x - algebraMap k' K' (resEmb h hP' hd1 hρ (ρ x))) < 1 := by
  rw [resEmb_apply]
  exact evalAt_spec hd1 (val_le_one_of_restrict h hP' x)

theorem resEmb_congr {P₁ P₂ : Place k' K'} (he : P₁ = P₂) (hP₁ : P₁.restrict k K = 𝔓)
    (hP₂ : P₂.restrict k K = 𝔓) (hd₁ : P₁.degree = 1) (hd₂ : P₂.degree = 1)
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) :
    resEmb h hP₁ hd₁ hρ = resEmb h hP₂ hd₂ hρ := by
  subst he; rfl

theorem resEmb_placeEquiv (hex : IsIntegrallyClosedIn k K) (g : k' ≃ₐ[k] k') {P' : Place k' K'}
    (hP' : P'.restrict k K = 𝔓) (hd1 : P'.degree = 1)
    (hd1' : (placeEquiv hex h g P').degree = 1)
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) :
    resEmb h ((restrict_placeEquiv hex h g P').trans hP') hd1' hρ =
      (g : k' →ₐ[k] k').comp (resEmb h hP' hd1 hρ) := by
  apply AlgHom.ext
  intro f
  obtain ⟨x, rfl⟩ := hρ f
  rw [resEmb_apply, AlgHom.comp_apply, resEmb_apply]
  show evalAt _ _ = g (evalAt P' (algebraMap K K' x))
  apply evalAt_eq
  have e1 : algebraMap K K' (x : K) - algebraMap k' K' (g (evalAt P' (algebraMap K K' x))) =
      galAct hex h g (algebraMap K K' x - algebraMap k' K' (evalAt P' (algebraMap K K' x))) := by
    rw [map_sub, galAct_algebraMap, galAct_algebraMap']
  rw [e1, valuation_placeEquiv_apply]
  exact evalAt_spec hd1 (val_le_one_of_restrict h hP' x)

end Residue

/-! ### Symmetric points over any algebraic closure -/

theorem symm_of_isSymmetric {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω]
    [Algebra k Ω] (hsym : IsSymmetric k F) (ψ : Ω ≃ₐ[k] AlgebraicClosure k) :
    ∀ π : Equiv.Perm (F →ₐ[k] Ω), ∃ g : Ω ≃ₐ[k] Ω, ∀ σ, (g : Ω →ₐ[k] Ω).comp σ = π σ := by
  intro π
  let Ψ : (F →ₐ[k] Ω) ≃ (F →ₐ[k] AlgebraicClosure k) :=
    { toFun := fun σ => (ψ : Ω →ₐ[k] AlgebraicClosure k).comp σ
      invFun := fun τ => (ψ.symm : AlgebraicClosure k →ₐ[k] Ω).comp τ
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext x; simp }
  obtain ⟨g, hg⟩ := hsym ((Ψ.symm.trans π).trans Ψ)
  refine ⟨(ψ.trans g).trans ψ.symm, fun σ => ?_⟩
  ext x
  have := congrArg (fun φ : F →ₐ[k] AlgebraicClosure k => φ x) (hg (Ψ σ))
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]
  rw [show g (ψ (σ x)) = ψ ((π σ) x) from this]
  simp

/-! ### Value vectors at all embeddings into an algebraically closed field -/

section Indep

variable {k F Ω : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable [FiniteDimensional k F] [Algebra.IsSeparable k F]

/-- The vector of values of `u` at all `k`-embeddings `F → Ω`. -/
def valVec (k : Type) {F : Type} (Ω : Type) [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]
    (u : F) : (F →ₐ[k] Ω) → Ω := fun σ => σ u

theorem linearIndependent_valVec_basis {ι : Type*} [Fintype ι] (B : Basis ι k F) :
    LinearIndependent Ω (fun i => valVec k Ω (B i)) := by
  classical
  have hcard : Fintype.card ι = Fintype.card (F →ₐ[k] Ω) := by
    rw [AlgHom.card k F Ω, finrank_eq_card_basis B]
  let e : ι ≃ (F →ₐ[k] Ω) := Fintype.equivOfCardEq hcard
  have hdet : (Algebra.embeddingsMatrixReindex k Ω B e).det ≠ 0 := by
    intro h0
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k Ω B e
    rw [h0, zero_pow two_ne_zero, map_eq_zero_iff _ (algebraMap k _).injective] at h
    exact Algebra.discr_not_zero_of_basis k B h
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hrow : ∀ i, (Algebra.embeddingsMatrixReindex k Ω B e) i =
      fun j => valVec k Ω (B i) (e j) := by
    intro i; funext j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, valVec]
  let φ : ((F →ₐ[k] Ω) → Ω) ≃ₗ[Ω] (ι → Ω) := LinearEquiv.funCongrLeft _ _ e
  have hφ : ∀ i, φ (valVec k Ω (B i)) = (Algebra.embeddingsMatrixReindex k Ω B e) i := by
    intro i; rw [hrow]; funext j; simp [φ, LinearEquiv.funCongrLeft_apply]
  have : LinearIndependent Ω (fun i => φ (valVec k Ω (B i))) := by
    convert hrows using 1
    funext i; rw [hφ]; rfl
  have h2 := LinearIndependent.map' this φ.symm.toLinearMap (by simp)
  convert h2 using 1
  funext i; simp

theorem linearIndependent_valVec {ι : Type*} {v : ι → F} (hv : LinearIndependent k v) :
    LinearIndependent Ω (fun i => valVec k Ω (v i)) := by
  classical
  let B := Module.finBasis k F
  let c : ι → Fin (finrank k F) → k := fun i => B.repr (v i)
  have hc : LinearIndependent k c := by
    have h1 := hv.map' B.repr.toLinearMap (by simp)
    have h2 := h1.map' (Finsupp.linearEquivFunOnFinite k k _).toLinearMap (by simp)
    convert h2 using 1
    funext i; rfl
  have hcL : LinearIndependent Ω (fun i => algebraMap k Ω ∘ c i) :=
    linearIndependent_algebraMap_comp_iff.mpr hc
  have hB := linearIndependent_valVec_basis (Ω := Ω) B
  let Φ := Fintype.linearCombination Ω (fun j => valVec k Ω (B j))
  have hΦ : Function.Injective Φ := by
    intro d d' h
    have h0 : ∑ j, (d - d') j • valVec k Ω (B j) = 0 := by
      have : Φ (d - d') = 0 := by rw [map_sub, h, sub_self]
      simpa [Φ, Fintype.linearCombination_apply] using this
    have := Fintype.linearIndependent_iff.mp hB (d - d') h0
    funext j; exact sub_eq_zero.mp (this j)
  have hv' : ∀ i, Φ (algebraMap k Ω ∘ c i) = valVec k Ω (v i) := by
    intro i
    conv_rhs => rw [← B.sum_repr (v i)]
    funext σ
    simp [Φ, Fintype.linearCombination_apply, c, Finset.sum_apply, map_sum,
      Algebra.smul_def, mul_comm, valVec]
  have h3 := hcL.map' Φ (LinearMap.ker_eq_bot.mpr hΦ)
  convert h3 using 1
  funext i; exact (hv' i).symm

end Indep

theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  rw [← WithZero.exp_log h0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega


/-! ### The exact pole divisor after a constant field extension -/

section Conorm

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
variable [Algebra.IsIntegral K K']
variable [∀ P : Place k K, Finite {P' : Place k' K' // P'.restrict k K = P}]

theorem isLeast_conorm (hK : IsFunctionField k K) (hKk : IsIntegrallyClosedIn k K)
    (h : constantCompositum K k' K' = ⊤) (V : Submodule k K) (G : Divisor k K)
    (hG : IsLeast {D | V ≤ riemannRochSpace D} G) :
    IsLeast {D | UPT.bc k' K' V ≤ riemannRochSpace D} (Divisor.conorm k' K' G) := by
  have hLG : riemannRochSpace (Divisor.conorm k' K' G) = UPT.bc k' K' (riemannRochSpace G) :=
    riemannRochSpace_conorm_eq_span hKk h hK G
  refine ⟨?_, fun D' hD' => ?_⟩
  · show UPT.bc k' K' V ≤ riemannRochSpace (Divisor.conorm k' K' G)
    rw [hLG]
    exact UPT.bc_mono hG.1
  · have hD'' : UPT.bc k' K' V ≤ riemannRochSpace D' := hD'
    apply sub_nonneg.mp
    rw [WeilDivisor.nonneg_iff]
    intro P'
    rw [WeilDivisor.coeff_sub, Divisor.coeff_conorm,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one, one_mul]
    obtain ⟨v, hvV, hv0, hvP⟩ := PtsB.exists_attains hG (P'.restrict k K)
    have hv' : algebraMap K K' v ∈ riemannRochSpace D' := hD'' (UPT.subset_bc V hvV)
    have hv'0 : algebraMap K K' v ≠ 0 := (map_ne_zero _).mpr hv0
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hv'0).mp hv' P'
    rw [Place.ord_algebraMap_restrict k K P' v,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one,
      one_mul, hvP] at hord
    omega

end Conorm

/-! ### The `d` places above `𝔓` -/

section Marks

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
variable [Algebra.IsIntegral K K'] [IsAlgClosed k'] [Normal k k']
variable (hex : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤)
variable {F : Type} [Field F] [Algebra k F] [FiniteDimensional k F] [Algebra.IsSeparable k F]
variable {𝔓 : Place k K}

/-- The places above `𝔓` are the `d` geometric points of `F`, permuted by `Aut(k'/k)` as the
embeddings `F → k'` are. -/
theorem exists_marks (hK : IsFunctionField k K) (hdeg : ∀ Q : Place k' K', Q.degree = 1)
    (hsym' : ∀ π : Equiv.Perm (F →ₐ[k] k'), ∃ g : k' ≃ₐ[k] k',
      ∀ σ, (g : k' →ₐ[k] k').comp σ = π σ)
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) :
    ∃ (E : Fin (finrank k F) ≃ (F →ₐ[k] k')) (P : Fin (finrank k F) → Place k' K')
      (hP : ∀ i, (P i).restrict k K = 𝔓),
      (∀ i, resEmb h (hP i) (hdeg _) hρ = E i) ∧
      ∀ (g : k' ≃ₐ[k] k') (i),
        placeEquiv hex h g (P i) = P (E.symm ((g : k' →ₐ[k] k').comp (E i))) := by
  have hcard : Fintype.card (F →ₐ[k] k') = finrank k F := AlgHom.card k F k'
  let E : Fin (finrank k F) ≃ (F →ₐ[k] k') := (Fintype.equivFinOfCardEq hcard).symm
  have hfin : {P' : Place k' K' | P'.restrict k K = 𝔓}.Finite :=
    Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK h 𝔓
  haveI : FiniteDimensional k 𝔓.ResidueField := 𝔓.finiteDimensional_residueField hK
  let φ : 𝔓.ResidueField →ₐ[k] k' := IsAlgClosed.lift
  have hncard : {P' : Place k' K' | P'.restrict k K = 𝔓}.ncard = finrank k F := by
    rw [Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top hK hex h 𝔓 φ,
      degree_eq_of_surjective hρ]
  have hd0 : 0 < finrank k F := Module.finrank_pos
  obtain ⟨P₀, hP₀⟩ : {P' : Place k' K' | P'.restrict k K = 𝔓}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hsurj : ∀ σ : F →ₐ[k] k', ∃ P' : Place k' K', ∃ hP' : P'.restrict k K = 𝔓,
      resEmb h hP' (hdeg _) hρ = σ := by
    intro σ
    obtain ⟨g, hg⟩ := hsym' (Equiv.swap (resEmb h hP₀ (hdeg _) hρ) σ)
    refine ⟨placeEquiv hex h g P₀, (restrict_placeEquiv hex h g P₀).trans hP₀, ?_⟩
    rw [resEmb_placeEquiv h hex g hP₀ (hdeg _) (hdeg _) hρ, hg, Equiv.swap_apply_left]
  choose Pf hPf hPfE using hsurj
  let P : Fin (finrank k F) → Place k' K' := fun i => Pf (E i)
  have hP : ∀ i, (P i).restrict k K = 𝔓 := fun i => hPf (E i)
  have hPE : ∀ i, resEmb h (hP i) (hdeg _) hρ = E i := fun i => hPfE (E i)
  have hPinj : Function.Injective P := by
    intro i j hij
    apply E.injective
    rw [← hPE i, ← hPE j]
    exact resEmb_congr h hij _ _ _ _ hρ
  have hrange : Set.range P = {P' : Place k' K' | P'.restrict k K = 𝔓} := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨i, rfl⟩; exact hP i
    · rw [hncard, Set.ncard_range_of_injective hPinj, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    · exact hfin
  refine ⟨E, P, hP, hPE, fun g i => ?_⟩
  obtain ⟨j, hj⟩ : placeEquiv hex h g (P i) ∈ Set.range P := by
    rw [hrange]; exact (restrict_placeEquiv hex h g (P i)).trans (hP i)
  have hEj : E j = (g : k' →ₐ[k] k').comp (E i) := by
    rw [← hPE j, ← hPE i, ← resEmb_placeEquiv h hex g (hP i) (hdeg _) (hdeg _) hρ]
    exact resEmb_congr h hj _ _ _ _ hρ
  rw [← hEj, Equiv.symm_apply_apply]
  exact hj.symm

end Marks

/-! ### Value vectors and the starting map `σ` -/

section Vec

variable {k k' F : Type} [Field k] [Field k'] [Field F] [Algebra k k'] [Algebra k F]

theorem span_image_span {d : ℕ} (φ : F →ₗ[k] (Fin d → k')) (X : Set F) :
    Submodule.span k' (φ '' (Submodule.span k X : Set F)) = Submodule.span k' (φ '' X) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have h1 : φ u ∈ Submodule.map φ (Submodule.span k X) := Submodule.mem_map_of_mem hu
    rw [Submodule.map_span] at h1
    exact Submodule.span_le_restrictScalars k k' _ h1
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem finrank_span_image {d : ℕ} (φ : F →ₗ[k] (Fin d → k'))
    (hli : ∀ {ι : Type} {v : ι → F}, LinearIndependent k v →
      LinearIndependent k' (fun i => φ (v i)))
    (U : Submodule k F) [FiniteDimensional k U] :
    finrank k' (Submodule.span k' (φ '' U)) = finrank k U := by
  classical
  let b := Module.finBasis k U
  have hU : Submodule.span k (Set.range fun i => ((b i : U) : F)) = U := by
    rw [show (Set.range fun i => ((b i : U) : F)) = U.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl]
    rw [← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan : Submodule.span k' (φ '' U) =
      Submodule.span k' (Set.range fun i => φ ((b i : U) : F)) := by
    conv_lhs => rw [← hU]
    rw [span_image_span, ← Set.range_comp]
    rfl
  have hli' : LinearIndependent k' (fun i => φ ((b i : U) : F)) :=
    hli (b.linearIndependent.map' U.subtype (Submodule.ker_subtype U))
  rw [hspan, finrank_span_eq_card hli', Fintype.card_fin]

variable {K' : Type} [Field K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k k' K']

/-- The `k'`-linear map on `span k' (φ S)` extending `φ s ↦ L s`. -/
theorem exists_sigma {d : ℕ} (φ : F →ₗ[k] (Fin d → k'))
    (hli : ∀ {ι : Type} {v : ι → F}, LinearIndependent k v →
      LinearIndependent k' (fun i => φ (v i)))
    (S : Submodule k F) [FiniteDimensional k S] (L : S →ₗ[k] K') :
    ∃ σ : (Fin d → k') →ₗ.[k'] K', σ.domain = Submodule.span k' (φ '' S) ∧
      ∀ (s : S) (hs : φ s ∈ σ.domain), σ ⟨φ s, hs⟩ = L s := by
  classical
  let b := Module.finBasis k S
  let v : Fin (finrank k S) → (Fin d → k') := fun l => φ (b l)
  have hv : LinearIndependent k' v :=
    hli (b.linearIndependent.map' S.subtype (Submodule.ker_subtype S))
  have hspan : Submodule.span k' (Set.range v) = Submodule.span k' (φ '' S) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨l, rfl⟩
      exact ⟨b l, (b l).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      have hs' : s = ∑ l, (b.repr ⟨s, hs⟩ l) • ((b l : S) : F) := by
        conv_lhs => rw [show s = ((⟨s, hs⟩ : S) : F) from rfl, ← b.sum_repr ⟨s, hs⟩]
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]
      rw [hs', map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  let B : Basis (Fin (finrank k S)) k' (Submodule.span k' (φ '' S)) :=
    (Basis.span hv).map (LinearEquiv.ofEq _ _ hspan)
  have hB : ∀ l, (B l : Fin d → k') = φ (b l) := by
    intro l
    simp [B, Basis.span_apply, v]
  let f : Submodule.span k' (φ '' S) →ₗ[k'] K' := B.constr k' (fun l => L (b l))
  refine ⟨⟨_, f⟩, rfl, fun s hs => ?_⟩
  let ι : S →ₗ[k] Submodule.span k' (φ '' S) :=
    { toFun := fun s => ⟨φ s, Submodule.subset_span ⟨s, s.2, rfl⟩⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hext : (f.restrictScalars k).comp ι = L := by
    apply b.ext
    intro l
    have hι : ι (b l) = B l := by
      apply Subtype.ext
      rw [hB]
      rfl
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [hι]
    exact B.constr_basis k' _ l
  have := LinearMap.congr_fun hext s
  exact this

end Vec


/-! ### Lemma `enlarge` at a symmetric point over `k` -/

section Main

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The body of `curveThrough_enlarge`, over an abstract constant field extension `K' = K · k'`
with `k'` algebraically closed. -/
theorem curveThrough_enlarge_core {k' K K' : Type} [Field k'] [Field K] [Field K']
    [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
    [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
    [Algebra.IsIntegral K K'] [IsAlgClosed k'] [Algebra.IsIntegral k k'] [CharZero k]
    [CharZero k'] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (hK : IsFunctionField k K) (hKk : IsIntegrallyClosedIn k K)
    (h : constantCompositum K k' K' = ⊤) {W S : Submodule k F} (hSW : S ≤ W)
    (h1S : (1 : F) ∈ S) (h1W : (1 : F) ∈ W) {r c lam e : ℕ} (hc : 1 ≤ c)
    (hS : finrank k S + c = r + 1) (hW : finrank k W = r + 1)
    (hSWm : finrank k ↥(S * W) ≤ 2 * r + 1 + lam) (hcl : 2 * c + lam < r)
    (her : e + r < finrank k F) (hd7 : 7 * e < finrank k F)
    (hd2 : 2 * (r + c + lam) < finrank k F)
    {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F} {L : S →ₗ[k] K} {G : Divisor k K}
    (hρ : Function.Surjective ρ) (hL1 : L ⟨1, h1S⟩ = 1)
    (hLρ : ∀ s : S, ∃ h : L s ∈ 𝔓.integers, ρ ⟨L s, h⟩ = s)
    (hgen : IntermediateField.adjoin k (Set.range L) = ⊤) (hdegG : Divisor.degree G ≤ e)
    (hLG : ∀ s, L s ∈ riemannRochSpace G) : CurveThrough W h1W (r + c + lam) := by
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
  set Wb := Submodule.span k' (vec.toLinearMap '' W) with hWbdef
  have hSWb' : σ.domain ≤ Wb := by
    rw [hσdom]; exact Submodule.span_mono (Set.image_mono hSW)
  have hSb : finrank k' σ.domain + c = r + 1 := by rw [hσdom, hdim]; exact hS
  have hWb : finrank k' Wb = r + 1 := by rw [hdim]; exact hW
  have hSWb : finrank k' ↥(σ.domain * Wb) ≤ 2 * r + 1 + lam := by
    have hle : σ.domain * Wb ≤ Submodule.span k' (vec.toLinearMap '' ↑(S * W)) := by
      rw [hσdom, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨a * b, Submodule.mul_mem_mul ha hb, ?_⟩
      simp [map_mul]
    calc finrank k' ↥(σ.domain * Wb)
        ≤ finrank k' (Submodule.span k' (vec.toLinearMap '' ↑(S * W))) :=
          Submodule.finrank_mono hle
      _ = finrank k ↥(S * W) := hdim _
      _ ≤ _ := hSWm
  have hzW : ∀ w ∈ Wb, w ≠ 0 → (zeroSet w).card ≤ r := by
    intro w hw hw0
    by_contra hcon
    push_neg at hcon
    apply hw0
    refine up_inj (vec.toLinearMap '' W) ?_ (zeroSet w) ?_ w hw ?_
    · intro π
      obtain ⟨g, hg⟩ := hsym' (E.symm.trans (π.trans E))
      refine ⟨g.toRingEquiv, ?_⟩
      rintro _ ⟨u, -, rfl⟩ s
      have := congrArg (fun φ : F →ₐ[k] k' => φ u) (hg (E s))
      simpa [vec] using this
    · rw [hWb]; omega
    · intro t ht
      simpa [zeroSet] using ht
  -- the Galois action on the marks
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
        Divisor.degree R ≤ 3 * e₀ → ∀ i j, R.coeff (P i) = R.coeff (P j) := by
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
  have hd7' : 7 * e₀ < finrank k F := by omega
  have her' : e₀ + r < finrank k F := by omega
  -- apply `enlarge` over `k̄`
  obtain ⟨τ, hστ, hτdom, hτint, G'', hG''r, hG''deg⟩ :=
    enlarge hK' hdeg hPinj hGP he' hσ hbir hSWb' hc hSb hWb hSWb hcl hzW her' hd7' hgal
      (hupt k' K' hK')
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
  have hdegGK : Divisor.degree GK ≤ ((r + c + lam : ℕ) : ℤ) := by
    have h1 := Divisor.degree_le_of_le hGKle
    rw [Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h GK] at h1
    have := h1.trans hG''deg
    push_cast at this ⊢
    exact this
  exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L', GK, hρ, hL'1, hL'lift, hL'gen,
    hdegGK, fun w => hGK.1 ⟨w, rfl⟩⟩


/-- **Lemma `enlarge` over any field of characteristic zero**: a curve of degree `e` through
`S ⊆ W` (with `1 ∈ S`) at a symmetric point gives a curve of degree at most `r + c + λ`
through `W`. -/
theorem curveThrough_enlarge [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) {W S : Submodule k F} (hSW : S ≤ W) (h1S : (1 : F) ∈ S)
    (h1W : (1 : F) ∈ W) {r c lam e : ℕ} (hc : 1 ≤ c) (hS : finrank k S + c = r + 1)
    (hW : finrank k W = r + 1) (hSWm : finrank k ↥(S * W) ≤ 2 * r + 1 + lam)
    (hcl : 2 * c + lam < r) (her : e + r < finrank k F) (hd7 : 7 * e < finrank k F)
    (hd2 : 2 * (r + c + lam) < finrank k F)
    (hcur : CurveThrough S h1S e) : CurveThrough W h1W (r + c + lam) := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  obtain ⟨F', k', hac, hint, h⟩ := UPT.exists_algClosed_compositum (k := k) K
  haveI := hac
  haveI := hint
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.IsAlgebraic K F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  haveI : Algebra.IsIntegral K F' := inferInstance
  exact curveThrough_enlarge_core hsym hupt hK hKk h hSW h1S h1W hc hS hW hSWm hcl her hd7 hd2
    hρ hL1 hLρ hgen hdegG hLG

end Main

end Castelnuovo.EnlargeSym
