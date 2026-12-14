import Castelnuovo.TerminalSmall

/-!
# Lemma `terminal`, first step: a short support for each missing functional

Source: `linear_ranges.tex`, Section 7, Lemma `terminal`, paragraph "A common divisor for the
missing functionals". The paper takes `φ ∈ (V^j)^⊥`, notes that `(u, v) ↦ φ(uv)` on
`U_a × U_b` has rank at most `2c`, builds the extension `0 → ω − bL → E → aL → 0` with class `φ`,
saturates a section to a line subbundle `M = aL − Z` and concludes `deg Z ≤ 2c`,
`φ ⊥ U_j(−Z)`.

Here the extension is replaced by repartitions. Write `φ(f) = ω(f α)` with a Weil differential
`ω` of divisor `W` and a repartition `α` (`repPair_surjective`). The left kernel `N` of the
pairing consists of the `u` with `u α ∈ A(W − D_b) + F` (`mem_sup_of_pair_eq_zero`). After
subtracting a constant from `α` so that one `u₀ ∈ N` has `u₀ α ∈ A(W − D_b)`, the divisor `Z`
read off from the orders of `α` plays the role of the saturation. The space of pairs
`(u, g)` with `u α − g ∈ A(W − D_b)` (the sections of the extension) has dimension at most
`ℓ(D_a − Z) + ℓ(W − (D_a − Z))`; if the second term is positive the product bound
(TauCeti's `dim_add_dim_le_one_add_dim_add`) caps it by `g + 1`, otherwise Riemann–Roch gives the
degree bound and the orders give `φ ⊥ L(D_a + D_b − Z)`.
-/

namespace Castelnuovo

open Module TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Representing functionals on `L(D)` by repartitions -/

/-- The pairing `(α, f) ↦ ω (f α)`, as a linear map `A_F → L(D)^∨`. -/
noncomputable def repPair (hF : IsFunctionField k F) (ω : Module.Dual k ↥(repartitionSpace k F))
    (D : Divisor k F) : ↥(repartitionSpace k F) →ₗ[k] Module.Dual k ↥(riemannRochSpace D) where
  toFun α :=
    { toFun := fun f => ω (repartitionMul hF (f : F) α)
      map_add' := fun f g => by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c f => by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  map_add' α β := by ext f; simp
  map_smul' c α := by ext f; simp

theorem repPair_apply (hF : IsFunctionField k F) (ω : Module.Dual k ↥(repartitionSpace k F))
    (D : Divisor k F) (α : ↥(repartitionSpace k F)) (f : ↥(riemannRochSpace D)) :
    repPair hF ω D α f = ω (repartitionMul hF (f : F) α) := rfl

/-- Every functional on `L(D)` is `f ↦ ω (f α)` for some repartition `α`, when `ω ≠ 0`. -/
theorem repPair_surjective (hF : IsFunctionField k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) (D : Divisor k F) :
    Function.Surjective (repPair hF ω D) := by
  haveI := finiteDimensional_riemannRochSpace hF D
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨v, rfl⟩ := (Module.evalEquiv k ↥(riemannRochSpace D)).surjective ξ
  have hv : repartitionDualMulRight hF ω (v : F) = 0 := by
    ext α
    have := LinearMap.congr_fun hξ α
    simp only [LinearMap.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
      repPair_apply, LinearMap.zero_apply] at this
    simpa using this
  have h0 : (v : F) = 0 := repartitionDualMulRight_injective hF hω (hv.trans (map_zero _).symm)
  have hv0 : v = 0 := Subtype.ext h0
  simp [hv0]

/-- If `ω (v β) = 0` for all `v ∈ L(D)`, then `β ∈ A(W − D) + F`. -/
theorem mem_sup_of_pair_eq_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hω : ω ≠ 0) {W : Divisor k F}
    (hW : IsGreatest {D : Divisor k F | ω ∈ weilDifferentialFiltration D} W) (D : Divisor k F)
    (β : ↥(repartitionSpace k F))
    (h : ∀ v ∈ riemannRochSpace D, ω (repartitionMul hF v β) = 0) :
    (β : Place k F → F) ∈ adeleFiltration (W - D) ⊔ diagonalRepartitions k F := by
  rw [← mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff]
  suffices hβ : β ∈ Submodule.dualCoannihilator
      (Submodule.dualAnnihilator (submoduleOfAdeleFiltrationSupDiagonalRepartitions (W - D))) by
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hβ
  rw [Submodule.mem_dualCoannihilator]
  intro η hη
  rw [← weilDifferentialFiltration_eq_dualAnnihilator,
    ← map_riemannRochSpace_repartitionDualMulRight hF hex hW] at hη
  obtain ⟨v, hv, rfl⟩ := hη
  rw [sub_sub_cancel] at hv
  simpa using h v hv

/-! ### Pointwise order computations -/

section Pointwise

open WithZero

open Classical in
/-- The local coefficient of the divisor `Z`: `max 0 (a + b − w − ord x)`, or `0` if `x = 0`. -/
noncomputable def zcoef (P : Place k F) (x : F) (a b w : ℤ) : ℤ :=
  if x = 0 then 0 else max 0 (a + b - w - P.ord x)

theorem zcoef_nonneg (P : Place k F) (x : F) (a b w : ℤ) : 0 ≤ zcoef P x a b w := by
  unfold zcoef; split_ifs <;> omega

theorem pt_one (P : Place k F) (x u : F) (a b w : ℤ)
    (hu : P.valuation u ≤ exp (a - zcoef P x a b w)) :
    P.valuation (u * x) ≤ exp (w - b) := by
  by_cases hx : x = 0
  · simp [hx]
  have hz : a + b - w - P.ord x ≤ zcoef P x a b w := by
    unfold zcoef; rw [if_neg hx]; exact le_max_right _ _
  calc P.valuation (u * x) = P.valuation u * P.valuation x := map_mul _ _ _
    _ ≤ exp (a - zcoef P x a b w) * exp (-P.ord x) :=
        mul_le_mul' hu (le_of_eq (P.valuation_eq_exp_neg_ord hx))
    _ = exp (a - zcoef P x a b w + -P.ord x) := (exp_add _ _).symm
    _ ≤ exp (w - b) := exp_le_exp.mpr (by omega)

theorem pt_two (P : Place k F) (x u : F) (a b w : ℤ) (hu : P.valuation u ≤ exp a)
    (hux : P.valuation (u * x) ≤ exp (w - b)) :
    P.valuation u ≤ exp (a - zcoef P x a b w) := by
  by_cases hx : x = 0
  · simpa [zcoef, hx] using hu
  by_cases hu0 : u = 0
  · simp [hu0]
  rw [P.valuation_eq_exp_neg_ord hu0, exp_le_exp] at hu ⊢
  rw [P.valuation_eq_exp_neg_ord (mul_ne_zero hu0 hx), P.ord_mul hu0 hx, exp_le_exp] at hux
  unfold zcoef
  rw [if_neg hx]
  omega

theorem pt_three (P : Place k F) (x f : F) (a b w : ℤ)
    (hf : P.valuation f ≤ exp (a + b - zcoef P x a b w)) :
    P.valuation (f * x) ≤ exp w := by
  by_cases hx : x = 0
  · simp [hx]
  have hz : a + b - w - P.ord x ≤ zcoef P x a b w := by
    unfold zcoef; rw [if_neg hx]; exact le_max_right _ _
  calc P.valuation (f * x) = P.valuation f * P.valuation x := map_mul _ _ _
    _ ≤ exp (a + b - zcoef P x a b w) * exp (-P.ord x) :=
        mul_le_mul' hf (le_of_eq (P.valuation_eq_exp_neg_ord hx))
    _ = exp (a + b - zcoef P x a b w + -P.ord x) := (exp_add _ _).symm
    _ ≤ exp w := exp_le_exp.mpr (by omega)

theorem pt_four (P : Place k F) (x u g : F) (a b w : ℤ) (hu : P.valuation u ≤ exp a)
    (hy : P.valuation (u * x - g) ≤ exp (w - b)) :
    P.valuation g ≤ exp (w - b + zcoef P x a b w) := by
  have hz0 := zcoef_nonneg P x a b w
  have hg : g = u * x - (u * x - g) := by ring
  rw [hg]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · by_cases hx : x = 0
    · simp [hx]
    have hz : a + b - w - P.ord x ≤ zcoef P x a b w := by
      unfold zcoef; rw [if_neg hx]; exact le_max_right _ _
    calc P.valuation (u * x) = P.valuation u * P.valuation x := map_mul _ _ _
      _ ≤ exp a * exp (-P.ord x) := mul_le_mul' hu (le_of_eq (P.valuation_eq_exp_neg_ord hx))
      _ = exp (a + -P.ord x) := (exp_add _ _).symm
      _ ≤ exp (w - b + zcoef P x a b w) := exp_le_exp.mpr (by omega)
  · exact hy.trans (exp_le_exp.mpr (by omega))

end Pointwise

/-! ### The divisor read off from a repartition -/

/-- The divisor `Z` with `Z_P = max 0 (D_a P + D_b P − W P − ord_P α_P)` (zero where `α_P = 0`). -/
noncomputable def zdiv {α : Place k F → F} (hα : α ∈ repartitionSpace k F) (Da Db W : Divisor k F) : Divisor k F :=
  Finsupp.ofSupportFinite
    (fun P => zcoef P (α P) (Da.coeff P) (Db.coeff P) (W.coeff P)) (by
      classical
      have hfin := mem_repartitionSpace_iff_finite.mp hα
      refine ((((Da.support.finite_toSet.union Db.support.finite_toSet).union
        W.support.finite_toSet).union hfin)).subset ?_
      intro P hP
      simp only [Function.mem_support] at hP
      by_contra hn
      simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not,
        Set.mem_ofPred_eq] at hn
      obtain ⟨⟨⟨hDa, hDb⟩, hW⟩, hv⟩ := hn
      apply hP
      unfold zcoef
      split_ifs with hx
      · rfl
      · rw [P.valuation_eq_exp_neg_ord hx, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
        have e1 : Da.coeff P = 0 := hDa
        have e2 : Db.coeff P = 0 := hDb
        have e3 : W.coeff P = 0 := hW
        rw [e1, e2, e3]
        omega)

theorem zdiv_coeff {α : Place k F → F} (hα : α ∈ repartitionSpace k F) (Da Db W : Divisor k F) (P : Place k F) :
    (zdiv hα Da Db W).coeff P = zcoef P (α P) (Da.coeff P) (Db.coeff P) (W.coeff P) := rfl

theorem zdiv_nonneg {α : Place k F → F} (hα : α ∈ repartitionSpace k F) (Da Db W : Divisor k F) :
    0 ≤ zdiv hα Da Db W :=
  AlgebraicGeometry.WeilDivisor.le_iff.mpr fun P => by
    rw [zdiv_coeff, AlgebraicGeometry.WeilDivisor.coeff_zero]; exact zcoef_nonneg _ _ _ _ _

/-- Rank–nullity for a subspace: `dim f(p) + dim (p ∩ ker f) = dim p`. -/
theorem finrank_map_add_inf_ker_aux {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K M] (f : M →ₗ[K] N) (p : Submodule K M) :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K M) = finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-! ### The short support of one functional -/

/-- **Lemma `terminal`, a short support for one functional.** Let `D_a ≤ D_b`, `φ` a functional
on `L(D_a + D_b)`, and `N ⊆ L(D_a)` with `φ(u v) = 0` for all `u ∈ N`, `v ∈ L(D_b)`. If
`dim N ≥ g + 2`, there is an effective `Z` with `dim N ≤ deg(D_a − Z) + 1 − g` and
`φ ⊥ L(D_a + D_b − Z)`. (In the paper `N` is the left kernel of `φ(uv)` on `U_a × U_b`.) -/
theorem exists_short_support (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Infinite k] (Da Db : Divisor k F) (hab : Da ≤ Db)
    (φ : Module.Dual k ↥(riemannRochSpace (Da + Db))) (N : Submodule k F)
    (hN : N ≤ riemannRochSpace Da)
    (hφN : ∀ u (hu : u ∈ N) v (hv : v ∈ riemannRochSpace Db),
      φ ⟨u * v, mul_mem_riemannRochSpace_add (hN hu) hv⟩ = 0)
    (hdim : genus k F + 2 ≤ finrank k N) :
    ∃ Z : Divisor k F, 0 ≤ Z ∧
      (finrank k N : ℤ) ≤ Divisor.degree (Da - Z) + 1 - genus k F ∧
      ∀ f ∈ riemannRochSpace (Da + Db - Z), ∀ hf : f ∈ riemannRochSpace (Da + Db),
        φ ⟨f, hf⟩ = 0 := by
  classical
  obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
  obtain ⟨W, hW⟩ := exists_isGreatest_mem_weilDifferentialFiltration hF hex hωmem hω0
  have hRR := isRiemannRochDivisor_of_isGreatest_mem_weilDifferentialFiltration hF hex hW
  obtain ⟨α, hα⟩ := repPair_surjective hF hω0 (Da + Db) φ
  have hφ : ∀ f (hf : f ∈ riemannRochSpace (Da + Db)),
      φ ⟨f, hf⟩ = ω (repartitionMul hF f α) := by
    intro f hf; rw [← hα]; rfl
  -- the left kernel, multiplied by `α`, lies in `A(W − D_b) + F`
  have hNα : ∀ u ∈ N, (u • (α : Place k F → F)) ∈
      adeleFiltration (W - Db) ⊔ diagonalRepartitions k F := by
    intro u hu
    have := mem_sup_of_pair_eq_zero hF hex hω0 hW Db (repartitionMul hF u α) (fun v hv => by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm v u,
        ← hφ _ (mul_mem_riemannRochSpace_add (hN hu) hv)]
      exact hφN u hu v hv)
    simpa using this
  -- a nonzero `u₀ ∈ N` and the constant to subtract from `α`
  have hNne : N ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨u0, hu0N, hu00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNne
  obtain ⟨y0, hy0, z0, hz0, hsum0⟩ := Submodule.mem_sup.mp (hNα u0 hu0N)
  obtain ⟨h0', rfl⟩ := mem_diagonalRepartitions_iff.mp hz0
  set h0 : F := h0' / u0 with hh0
  let c0 : ↥(repartitionSpace k F) := ⟨Function.const _ h0, const_mem_repartitionSpace hF h0⟩
  let α0' : ↥(repartitionSpace k F) := α - c0
  have hα0P : ∀ P, (α0' : Place k F → F) P = (α : Place k F → F) P - h0 := fun P => rfl
  set α0 : Place k F → F := (α0' : Place k F → F) with hα0
  have hdec : ∀ u ∈ N, ∃ g : F,
      (u • α0 - Function.const (Place k F) g) ∈ adeleFiltration (W - Db) := by
    intro u hu
    obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp (hNα u hu)
    obtain ⟨g, rfl⟩ := mem_diagonalRepartitions_iff.mp hz
    refine ⟨g - u * h0, ?_⟩
    convert hy using 1
    ext P
    have := congr_fun hsum P
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply]
    rw [hα0P]
    linear_combination -this
  have hu0α : (u0 • α0) ∈ adeleFiltration (W - Db) := by
    convert hy0 using 1
    ext P
    have := congr_fun hsum0 P
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hα0P]
    have key : u0 * h0 = h0' := by rw [hh0]; field_simp
    rw [mul_sub, key]
    linear_combination -this
  -- the divisor `Z`
  set Z := zdiv α0'.2 Da Db W with hZ
  have hZ0 : 0 ≤ Z := zdiv_nonneg _ _ _ _
  have hF1' : ∀ u ∈ riemannRochSpace Da, (u • α0) ∈ adeleFiltration (W - Db) →
      u ∈ riemannRochSpace (Da - Z) := by
    intro u hu hua
    rw [mem_riemannRochSpace_iff] at hu ⊢
    rw [mem_adeleFiltration_iff] at hua
    intro P
    have h1 := hua P
    simp only [Pi.smul_apply, smul_eq_mul, AlgebraicGeometry.WeilDivisor.coeff_sub] at h1
    rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hZ, zdiv_coeff]
    exact pt_two P (α0 P) u _ _ _ (hu P) h1
  have hF3 : ∀ f ∈ riemannRochSpace (Da + Db - Z), (f • α0) ∈ adeleFiltration W := by
    intro f hf
    rw [mem_riemannRochSpace_iff] at hf
    rw [mem_adeleFiltration_iff]
    intro P
    have h1 := hf P
    rw [AlgebraicGeometry.WeilDivisor.coeff_sub, AlgebraicGeometry.WeilDivisor.coeff_add, hZ,
      zdiv_coeff] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    exact pt_three P (α0 P) f _ _ _ h1
  have hF4 : ∀ u ∈ riemannRochSpace Da, ∀ g : F,
      (u • α0 - Function.const (Place k F) g) ∈ adeleFiltration (W - Db) →
      g ∈ riemannRochSpace (W - Db + Z) := by
    intro u hu g hg
    rw [mem_riemannRochSpace_iff] at hu ⊢
    rw [mem_adeleFiltration_iff] at hg
    intro P
    have h1 := hg P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply,
      AlgebraicGeometry.WeilDivisor.coeff_sub] at h1
    rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_sub, hZ,
      zdiv_coeff]
    exact pt_four P (α0 P) u g _ _ _ (hu P) h1
  -- the space of pairs `(u, g)` with `u α₀ − g ∈ A(W − D_b)`
  haveI := finiteDimensional_riemannRochSpace hF Da
  haveI := finiteDimensional_riemannRochSpace hF (W - Db + Z)
  haveI := finiteDimensional_riemannRochSpace hF (Da - Z)
  haveI := finiteDimensional_riemannRochSpace hF (W - (Da - Z))
  let Λ : (↥(riemannRochSpace Da) × ↥(riemannRochSpace (W - Db + Z))) →ₗ[k] (Place k F → F) :=
    { toFun := fun p => (p.1 : F) • α0 - Function.const (Place k F) (p.2 : F)
      map_add' := fun p q => by
        ext P
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Function.const_apply]
        ring
      map_smul' := fun c p => by
        ext P
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Function.const_apply, RingHom.id_apply]
        simp only [Algebra.smul_def]
        ring }
  let Pp : Submodule k (↥(riemannRochSpace Da) × ↥(riemannRochSpace (W - Db + Z))) :=
    (N.comap ((riemannRochSpace Da).subtype ∘ₗ LinearMap.fst k _ _)) ⊓
      (adeleFiltration (W - Db)).comap Λ
  let sndE : (↥(riemannRochSpace Da) × ↥(riemannRochSpace (W - Db + Z))) →ₗ[k] ↥(riemannRochSpace (W - Db + Z)) := LinearMap.snd k _ _
  let fstE : (↥(riemannRochSpace Da) × ↥(riemannRochSpace (W - Db + Z))) →ₗ[k] F := (riemannRochSpace Da).subtype ∘ₗ LinearMap.fst k _ _
  have hD1 : finrank k N ≤ finrank k Pp := by
    have hle : N ≤ Pp.map fstE := by
      intro u hu
      obtain ⟨g, hg⟩ := hdec u hu
      have hgL := hF4 u (hN hu) g hg
      exact ⟨(⟨u, hN hu⟩, ⟨g, hgL⟩), ⟨hu, hg⟩, rfl⟩
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have hD2 : finrank k Pp ≤ Divisor.dim (W - Db + Z) + Divisor.dim (Da - Z) := by
    have hrk := finrank_map_add_inf_ker_aux sndE Pp
    have h1 : finrank k (Pp.map sndE) ≤ Divisor.dim (W - Db + Z) := by
      rw [Divisor.dim_def]; exact Submodule.finrank_le _
    have h2 : finrank k (Pp ⊓ LinearMap.ker sndE : Submodule k _) ≤ Divisor.dim (Da - Z) := by
      have hrk2 := finrank_map_add_inf_ker_aux fstE (Pp ⊓ LinearMap.ker sndE)
      have hbot : (Pp ⊓ LinearMap.ker sndE ⊓ LinearMap.ker fstE : Submodule k _) = ⊥ := by
        rw [eq_bot_iff]
        rintro p ⟨⟨_, hp2⟩, hp1⟩
        rw [Submodule.mem_bot]
        apply Prod.ext
        · exact Subtype.ext hp1
        · exact hp2
      rw [hbot, finrank_bot, add_zero] at hrk2
      rw [← hrk2, Divisor.dim_def]
      apply Submodule.finrank_mono
      rintro _ ⟨p, ⟨⟨hpN, hpA⟩, hp2⟩, rfl⟩
      show (p.1 : F) ∈ riemannRochSpace (Da - Z)
      apply hF1' _ p.1.2
      have hp2' : p.2 = 0 := hp2
      have e : Λ p = (p.1 : F) • α0 := by
        show (p.1 : F) • α0 - Function.const (Place k F) (p.2 : F) = _
        rw [hp2']; simp
      have hpA' : Λ p ∈ adeleFiltration (W - Db) := hpA
      rw [e] at hpA'
      exact hpA'
    omega
  have hD3 : Divisor.dim (W - Db + Z) ≤ Divisor.dim (W - (Da - Z)) := by
    rw [Divisor.dim_def, Divisor.dim_def]
    apply Submodule.finrank_mono
    apply riemannRochSpace_mono
    have e : W - (Da - Z) = W - Da + Z := by abel
    rw [e]
    exact add_le_add (sub_le_sub_left hab W) le_rfl
  have hu0Z : u0 ∈ riemannRochSpace (Da - Z) := hF1' u0 (hN hu0N) hu0α
  have hpos : 0 < Divisor.dim (Da - Z) := by
    have := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF (Da - Z)).mpr
      (fun h => hu00 (by rw [h] at hu0Z; exact (Submodule.mem_bot k).mp hu0Z))
    omega
  have hgen := hRR.dim_eq hF hex
  rcases Nat.eq_zero_or_pos (Divisor.dim (W - (Da - Z))) with hW0 | hpos'
  · refine ⟨Z, hZ0, ?_, ?_⟩
    · have hrr := hRR (Da - Z)
      rw [hW0] at hrr
      push_cast at hrr
      have : finrank k N ≤ Divisor.dim (Da - Z) := by omega
      omega
    · intro f hf hf'
      rw [hφ f hf']
      have hsplit : α = α0' + c0 := by simp [α0']
      rw [hsplit, map_add, map_add]
      have e1 : ω (repartitionMul hF f α0') = 0 := by
        apply weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hW.1
        simpa [hα0] using hF3 f hf
      have e2 : ω (repartitionMul hF f c0) = 0 := by
        apply weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hW.1
        rw [mem_diagonalRepartitions_iff]
        refine ⟨f * h0, ?_⟩
        ext P
        simp [c0]
      rw [e1, e2, add_zero]
  · exfalso
    have hprod := Divisor.dim_add_dim_le_one_add_dim_add hF hex hpos hpos'
    rw [show Da - Z + (W - (Da - Z)) = W by abel, hgen] at hprod
    omega

end Castelnuovo
