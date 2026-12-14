import Castelnuovo.InvSecond
import Castelnuovo.ThmAPoints
import Castelnuovo.TerminalLemma
import Castelnuovo.TerminalCommon
import Castelnuovo.IncDegree

/-!
# The residue criterion (`prop:residue`, the `6c` route)

Source: `eh_large_ranges.tex`, Proposition `prop:residue`. Let `D` be a curve of degree `e`
through the symmetric point `Γ` (a `CurveThrough`), `W` the coordinate space, `h_i = dim W^i`,
`s = h_j − h_{j−1}`. If `6 B_r(e) ≤ (j − 1) e` and `2 B_r(e) < d`, then `deg D ≤ s` whenever the
second series of Lemma `lem:secondseries` applies.

Proof. Let `G₀` be the exact pole divisor of the lifted coordinate space `V`, `e₀ = deg G₀`,
`B = B_r(e₀)`, `c = B − g`. By `(inc)`, `dim V^i ≥ i e₀ + 1 − B`, hence `g ≤ B`. The common support
argument (`support_of_missing`, `exists_common_support`) gives `Z ≥ 0` of degree `≤ 2c < d` with
`L(jG₀ − Z) ⊆ V^j`. Put `D = jG₀ − Z`; it avoids `𝔓` and is nonspecial, as is `D − G₀`.

The residue at `𝔓` turns a Weil differential `ω ∈ Ω(D − 𝔓)` into a linear form
`τ ω : F → k`, `τ ω (ρ y) = ω(ι_𝔓 y)`. It is injective on `Ω(D − 𝔓)` (because `Ω(D) = 0`) and
its image is the annihilator of `ρ L(D)`, which contains the annihilator of `W^j`. The functions
`V_f ⊆ L(K₀ − D + 𝔓)` whose differentials have residues killing `W^j` form a space of dimension
`d − h_j`, and `V · V_f` has residues killing `W^{j−1}`, so `dim V V_f ≤ dim V_f + s`. Lemma
`lem:secondseries` then gives `e₀ ≤ s`.
-/

namespace Castelnuovo.Inverse

open Module TauCeti WithZero AlgebraicGeometry Castelnuovo.Enlarge Castelnuovo.UPT
  Castelnuovo.PtsA
open scoped Classical IntermediateField

/-! ### The residue at a place of degree `d` -/

section Residue

variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]

/-- The residue map: `τ ω φ = ω (ι_𝔓 (σ φ))` for a `k`-linear section `σ` of the residue map. -/
noncomputable def resMap (𝔓 : Place k K) (σ : F →ₗ[k] 𝔓.integers) :
    Module.Dual k ↥(repartitionSpace k K) →ₗ[k] Module.Dual k F :=
  ((singleRepartition 𝔓) ∘ₗ (IncDegree.incl 𝔓).toLinearMap ∘ₗ σ).dualMap

theorem resMap_apply (𝔓 : Place k K) (σ : F →ₗ[k] 𝔓.integers)
    (ω : Module.Dual k ↥(repartitionSpace k K)) (φ : F) :
    resMap 𝔓 σ ω φ = ω (singleRepartition 𝔓 ((σ φ : 𝔓.integers) : K)) := rfl

theorem valuation_le_exp_neg_one {𝔓 : Place k K} {y : K} (hy : 𝔓.valuation y < 1) :
    𝔓.valuation y ≤ exp (-1) := by
  by_cases hy0 : y = 0
  · rw [hy0, map_zero]; exact zero_le'
  have := (𝔓.valuation_lt_one_iff_ord_pos hy0).mp hy
  rw [𝔓.valuation_eq_exp_neg_ord hy0, exp_le_exp]
  omega

/-- `ι_𝔓 y ∈ A(D − 𝔓)` for `y` in the maximal ideal, if `D` avoids `𝔓`. -/
theorem single_mem_of_lt_one {𝔓 : Place k K} {D : Divisor k K} (hD : D.coeff 𝔓 = 0) {y : K}
    (hy : 𝔓.valuation y < 1) :
    ((singleRepartition 𝔓 y : ↥(repartitionSpace k K)) : Place k K → K) ∈
      adeleFiltration (D - WeilDivisor.ofPoint 𝔓) := by
  rw [singleRepartition_mem_adeleFiltration_iff, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_ofPoint_self, hD, zero_sub]
  exact valuation_le_exp_neg_one hy

variable {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F} {σ : F →ₗ[k] 𝔓.integers}

/-- **(R1)** `τ ω (ρ y) = ω (ι_𝔓 y)` for `ω ∈ Ω(D − 𝔓)`. -/
theorem resMap_rho (hρ : Function.Surjective ρ) (hσ : ∀ φ, ρ (σ φ) = φ) {D : Divisor k K}
    (hD : D.coeff 𝔓 = 0) {ω : Module.Dual k ↥(repartitionSpace k K)}
    (hω : ω ∈ weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)) (y : 𝔓.integers) :
    resMap 𝔓 σ ω (ρ y) = ω (singleRepartition 𝔓 (y : K)) := by
  rw [resMap_apply]
  have hker : σ (ρ y) - y ∈ IsLocalRing.maximalIdeal 𝔓.integers := by
    rw [← ker_eq_maximalIdeal hρ, RingHom.mem_ker, map_sub, hσ, sub_self]
  have hlt := (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp hker
  have h0 := weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω _
    (single_mem_of_lt_one hD hlt)
  have hsplit : ((σ (ρ y) : 𝔓.integers) : K) = ((σ (ρ y) - y : 𝔓.integers) : K) + (y : K) := by
    push_cast; ring
  rw [hsplit, map_add, map_add, h0, zero_add]

/-- **(R2)** The residue map is injective on `Ω(D − 𝔓)` when `Ω(D) = 0`. -/
theorem resMap_eq_zero (hρ : Function.Surjective ρ) (hσ : ∀ φ, ρ (σ φ) = φ) {D : Divisor k K}
    (hD : D.coeff 𝔓 = 0) (hD0 : weilDifferentialFiltration D = ⊥)
    {ω : Module.Dual k ↥(repartitionSpace k K)}
    (hω : ω ∈ weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓))
    (h0 : resMap 𝔓 σ ω = 0) : ω = 0 := by
  have hmem : ω ∈ weilDifferentialFiltration D := by
    refine mem_weilDifferentialFiltration_of_apply_eq_zero (fun a ha => ?_) (fun a ha =>
      weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hω a ha)
    have haP : (a : Place k K → K) 𝔓 ∈ 𝔓.integers := by
      rw [Place.mem_integers_iff]
      have := (mem_adeleFiltration_iff.mp ha) 𝔓
      rwa [hD, exp_zero] at this
    set y : 𝔓.integers := ⟨(a : Place k K → K) 𝔓, haP⟩
    have h1 : ω (singleRepartition 𝔓 (y : K)) = 0 := by
      rw [← resMap_rho hρ hσ hD hω y, h0]; rfl
    have h2 : ω (a - singleRepartition 𝔓 (y : K)) = 0 := by
      apply weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω
      rw [mem_adeleFiltration_iff]
      intro Q
      have haQ := (mem_adeleFiltration_iff.mp ha) Q
      by_cases hQ : Q = 𝔓
      · subst hQ
        simp [y]
      · rw [Submodule.coe_sub, Pi.sub_apply, singleRepartition_of_ne hQ, sub_zero,
          WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero]
        exact haQ
    have : a = (a - singleRepartition 𝔓 (y : K)) + singleRepartition 𝔓 (y : K) := by abel
    rw [this, map_add, h1, h2, add_zero]
  rw [hD0] at hmem
  exact (Submodule.mem_bot k).mp hmem

/-- **(R3)** For `f ∈ L(D)` (`D` avoiding `𝔓`) and `ω ∈ Ω(D − 𝔓)`, `τ ω (ρ f) = 0`. -/
theorem resMap_rho_riemannRoch (hF : IsFunctionField k K) (hρ : Function.Surjective ρ)
    (hσ : ∀ φ, ρ (σ φ) = φ) {D : Divisor k K} (hD : D.coeff 𝔓 = 0)
    {ω : Module.Dual k ↥(repartitionSpace k K)}
    (hω : ω ∈ weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)) (y : 𝔓.integers)
    (hy : (y : K) ∈ riemannRochSpace D) : resMap 𝔓 σ ω (ρ y) = 0 := by
  rw [resMap_rho hρ hσ hD hω]
  set c : ↥(repartitionSpace k K) :=
    ⟨Function.const (Place k K) (y : K), const_mem_repartitionSpace hF _⟩
  have hc : ω c = 0 := weilDifferentialFiltration_apply_eq_zero_of_mem_diagonalRepartitions hω c
    (const_mem_diagonalRepartitions _)
  have h2 : ω (singleRepartition 𝔓 (y : K) - c) = 0 := by
    apply weilDifferentialFiltration_apply_eq_zero_of_mem_adeleFiltration hω
    rw [mem_adeleFiltration_iff]
    intro Q
    by_cases hQ : Q = 𝔓
    · subst hQ
      simp [c]
    · have := (mem_riemannRochSpace_iff.mp hy) Q
      rw [Submodule.coe_sub, Pi.sub_apply, singleRepartition_of_ne hQ, zero_sub,
        WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero, Valuation.map_neg]
      exact this
  have : singleRepartition 𝔓 (y : K) = (singleRepartition 𝔓 (y : K) - c) + c := by abel
  rw [this, map_add, h2, hc, add_zero]

/-- **(R4)** `(u ω)(ι_𝔓 y) = ω(ι_𝔓 (u y))`. -/
theorem mul_single (hF : IsFunctionField k K) (u y : K) (ω : Module.Dual k ↥(repartitionSpace k K)) :
    repartitionDualMul hF u ω (singleRepartition 𝔓 y) = ω (singleRepartition 𝔓 (u * y)) := by
  rw [repartitionDualMul_apply_apply, repartitionMul_singleRepartition]

theorem mem_integers_of_coeff_zero {D : Divisor k K} (hD : D.coeff 𝔓 = 0) {x : K}
    (hx : x ∈ riemannRochSpace D) : x ∈ 𝔓.integers := by
  rw [Place.mem_integers_iff]
  have := (mem_riemannRochSpace_iff.mp hx) 𝔓
  rwa [hD, exp_zero] at this

/-- The residue map has trivial kernel on any subspace of `Ω(D − 𝔓)` when `Ω(D) = 0`. -/
theorem inf_ker_resMap (hρ : Function.Surjective ρ) (hσ : ∀ φ, ρ (σ φ) = φ) {D : Divisor k K}
    (hD : D.coeff 𝔓 = 0) (hD0 : weilDifferentialFiltration D = ⊥)
    {X : Submodule k (Module.Dual k ↥(repartitionSpace k K))}
    (hX : X ≤ weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)) :
    X ⊓ LinearMap.ker (resMap 𝔓 σ) = ⊥ := by
  rw [eq_bot_iff]
  rintro ω ⟨hωX, hωk⟩
  rw [Submodule.mem_bot]
  exact resMap_eq_zero hρ hσ hD hD0 (hX hωX) hωk

theorem finrank_map_resMap (hF : IsFunctionField k K) (hρ : Function.Surjective ρ)
    (hσ : ∀ φ, ρ (σ φ) = φ) {D : Divisor k K} (hD : D.coeff 𝔓 = 0)
    (hD0 : weilDifferentialFiltration D = ⊥)
    {X : Submodule k (Module.Dual k ↥(repartitionSpace k K))}
    (hX : X ≤ weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)) :
    finrank k ↥(X.map (resMap 𝔓 σ)) = finrank k X := by
  haveI := finiteDimensional_weilDifferentialFiltration hF (D - WeilDivisor.ofPoint 𝔓)
  haveI : FiniteDimensional k X := Submodule.finiteDimensional_of_le hX
  have h := finrank_map_add_inf_ker_sub (resMap 𝔓 σ) X
  rw [inf_ker_resMap hρ hσ hD hD0 hX, finrank_bot, add_zero] at h
  exact h

/-- The residues `ρ(L(D))` of `L(D) ⊆ 𝒪_𝔓`. -/
noncomputable def rhoImage (ρ : 𝔓.integers →ₐ[k] F) (D : Divisor k K) : Submodule k F :=
  ((riemannRochSpace D).comap (IncDegree.incl 𝔓).toLinearMap).map ρ.toLinearMap

/-- **(R5)** The residue map sends `Ω(D − 𝔓)` onto the annihilator of `ρ(L(D))`. -/
theorem map_resMap_eq [FiniteDimensional k F] (hF : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (hρ : Function.Surjective ρ) (hσ : ∀ φ, ρ (σ φ) = φ)
    {D : Divisor k K} (hD : D.coeff 𝔓 = 0) (hD0 : weilDifferentialFiltration D = ⊥) :
    (weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)).map (resMap 𝔓 σ) =
      (rhoImage ρ D).dualAnnihilator := by
  set LD' := (riemannRochSpace D).comap (IncDegree.incl 𝔓).toLinearMap with hLD'
  have hle : (weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)).map (resMap 𝔓 σ) ≤
      (rhoImage ρ D).dualAnnihilator := by
    rintro _ ⟨ω, hω, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨y, hy, rfl⟩
    exact resMap_rho_riemannRoch hF hρ hσ hD hω y hy
  haveI := finiteDimensional_riemannRochSpace hF D
  haveI := finiteDimensional_riemannRochSpace hF (D - WeilDivisor.ofPoint 𝔓)
  have hinj := IncDegree.incl_injective 𝔓
  have hmapLD : LD'.map (IncDegree.incl 𝔓).toLinearMap = riemannRochSpace D := by
    apply le_antisymm (Submodule.map_comap_le _ _)
    intro x hx
    exact ⟨⟨x, mem_integers_of_coeff_zero hD hx⟩, hx, rfl⟩
  haveI : FiniteDimensional k ↥(LD'.map (IncDegree.incl 𝔓).toLinearMap) := by
    rw [hmapLD]; infer_instance
  haveI : FiniteDimensional k LD' :=
    LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective (IncDegree.incl 𝔓).toLinearMap hinj LD').symm
  have hLD : finrank k LD' = Divisor.dim D := by
    rw [Divisor.dim_def, ← hmapLD]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq
  have hker : finrank k ↥(LD' ⊓ LinearMap.ker ρ.toLinearMap) ≤
      Divisor.dim (D - WeilDivisor.ofPoint 𝔓) := by
    set X := LD' ⊓ LinearMap.ker ρ.toLinearMap
    have hXmap : X.map (IncDegree.incl 𝔓).toLinearMap ≤
        riemannRochSpace (D - WeilDivisor.ofPoint 𝔓) := by
      rintro _ ⟨y, ⟨hyL, hyk⟩, rfl⟩
      rw [mem_riemannRochSpace_iff]
      intro Q
      by_cases hQ : Q = 𝔓
      · subst hQ
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self, hD, zero_sub]
        apply valuation_le_exp_neg_one
        have hm : y ∈ IsLocalRing.maximalIdeal Q.integers := by
          rw [← ker_eq_maximalIdeal hρ, RingHom.mem_ker]; exact hyk
        exact (Q.mem_maximalIdeal_iff_valuation_lt_one).mp hm
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero]
        exact (mem_riemannRochSpace_iff.mp hyL) Q
    rw [Divisor.dim_def, (Submodule.equivMapOfInjective (IncDegree.incl 𝔓).toLinearMap hinj X).finrank_eq]
    exact Submodule.finrank_mono hXmap
  have hrank := finrank_map_add_inf_ker_sub ρ.toLinearMap LD'
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (rhoImage ρ D)
  have hΩ := finrank_weilDifferentialFiltration hF hex (D - WeilDivisor.ofPoint 𝔓)
  have hΩ0 := finrank_weilDifferentialFiltration hF hex D
  rw [hD0, finrank_bot, Nat.cast_zero] at hΩ0
  rw [Divisor.indexOfSpecialty_def] at hΩ hΩ0
  rw [map_sub, Divisor.degree_ofPoint, degree_eq_of_surjective hρ] at hΩ
  have hmapfin := finrank_map_resMap hF hρ hσ hD hD0
    (le_refl (weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)))
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hmapfin]
  have : (finrank k ↥(rhoImage ρ D).dualAnnihilator : ℤ) ≤
      finrank k ↥(weilDifferentialFiltration (D - WeilDivisor.ofPoint 𝔓)) := by
    rw [hΩ]
    have e1 : (finrank k ↥(rhoImage ρ D) : ℤ) + finrank k ↥(rhoImage ρ D).dualAnnihilator =
      finrank k F := by exact_mod_cast hann
    have e2 : (finrank k ↥(rhoImage ρ D) : ℤ) + finrank k ↥(LD' ⊓ LinearMap.ker ρ.toLinearMap) =
      finrank k LD' := by exact_mod_cast hrank
    have e3 : (finrank k ↥(LD' ⊓ LinearMap.ker ρ.toLinearMap) : ℤ) ≤
      Divisor.dim (D - WeilDivisor.ofPoint 𝔓) := by exact_mod_cast hker
    rw [hLD] at e2
    linarith
  exact_mod_cast this

/-- **The residue construction.** For `D` and `D − G₀` nonspecial and avoiding `𝔓`, `U ⊆ L(G₀)`,
and subspaces `W₂, W₁ ⊆ F` with `ρ(L(D)) ⊆ W₁` and `ρ(U) W₂ ⊆ W₁`, there is a space of functions
`V_f` (inside some `L(G₁)`) with `dim V_f = d − dim W₁` and `dim U V_f ≤ d − dim W₂`. -/
theorem exists_residue_space [FiniteDimensional k F] (hF : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (hρ : Function.Surjective ρ) {D G₀ : Divisor k K}
    (hD : D.coeff 𝔓 = 0) (hG₀ : G₀.coeff 𝔓 = 0)
    (hD0 : weilDifferentialFiltration D = ⊥) (hDG0 : weilDifferentialFiltration (D - G₀) = ⊥)
    {U : Submodule k K} (hU : U ≤ riemannRochSpace G₀) {W₁ W₂ : Submodule k F}
    (hLD : ∀ y : 𝔓.integers, (y : K) ∈ riemannRochSpace D → ρ y ∈ W₁)
    (hmul : ∀ u : 𝔓.integers, (u : K) ∈ U → ∀ φ ∈ W₂, ρ u * φ ∈ W₁) :
    ∃ G₁ : Divisor k K, ∃ Vf : Submodule k K, Vf ≤ riemannRochSpace G₁ ∧
      finrank k Vf + finrank k W₁ = finrank k F ∧
      finrank k ↥(U * Vf) + finrank k W₂ ≤ finrank k F := by
  obtain ⟨σ', hσ'⟩ := ρ.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hρ)
  have hσ : ∀ φ, ρ (σ' φ) = φ := fun φ => LinearMap.congr_fun hσ' φ
  obtain ⟨ω₀, hω₀mem, hω₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (weilDifferentialSpace_ne_bot hF)
  obtain ⟨K₀, hK₀⟩ := exists_isGreatest_mem_weilDifferentialFiltration hF hex hω₀mem hω₀
  set μ := repartitionDualMulRight hF ω₀ with hμ
  have hμinj := repartitionDualMulRight_injective hF hω₀
  set τ := resMap 𝔓 σ' with hτ
  set P := WeilDivisor.ofPoint 𝔓 with hP
  set S := weilDifferentialFiltration (D - P) ⊓ (W₁.dualAnnihilator).comap τ with hS
  set Vf := S.comap μ with hVf
  have hiff := fun A x =>
    repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace hF hK₀ A x
  refine ⟨K₀ - (D - P), Vf, fun x hx => (hiff _ x).mp hx.1, ?_, ?_⟩
  · have hmapVf : Vf.map μ = S := by
      apply le_antisymm (Submodule.map_comap_le _ _)
      intro ω hω
      have h1 : ω ∈ weilDifferentialFiltration (D - P) := hω.1
      rw [← map_riemannRochSpace_repartitionDualMulRight hF hex hK₀ (D - P)] at h1
      obtain ⟨x, -, rfl⟩ := h1
      exact ⟨x, hω, rfl⟩
    have h1 : finrank k Vf = finrank k S := by
      rw [← hmapVf]; exact (Submodule.equivMapOfInjective _ hμinj _).finrank_eq
    have hmapS : S.map τ = W₁.dualAnnihilator := by
      apply le_antisymm
      · rintro _ ⟨ω, hω, rfl⟩; exact hω.2
      · intro φ hφ
        have hR : rhoImage ρ D ≤ W₁ := by rintro _ ⟨y, hy, rfl⟩; exact hLD y hy
        have h2 : φ ∈ (rhoImage ρ D).dualAnnihilator := Submodule.dualAnnihilator_anti hR hφ
        rw [← map_resMap_eq hF hex hρ hσ hD hD0] at h2
        obtain ⟨ω, hω, rfl⟩ := h2
        exact ⟨ω, ⟨hω, hφ⟩, rfl⟩
    have h2 : finrank k ↥(S.map τ) = finrank k S := finrank_map_resMap hF hρ hσ hD hD0 inf_le_left
    have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq W₁
    rw [hmapS] at h2
    omega
  · have hD' : (D - G₀).coeff 𝔓 = 0 := by rw [WeilDivisor.coeff_sub, hD, hG₀, sub_self]
    set T := weilDifferentialFiltration (D - G₀ - P) ⊓ (W₂.dualAnnihilator).comap τ with hT
    have hle : U * Vf ≤ T.comap μ := by
      rw [Submodule.mul_le]
      intro u hu x hx
      have hxS : μ x ∈ S := hx
      have hxL : x ∈ riemannRochSpace (K₀ - (D - P)) := (hiff _ x).mp hxS.1
      have huL := hU hu
      have huint : u ∈ 𝔓.integers := mem_integers_of_coeff_zero hG₀ huL
      have hμux : μ (u * x) = repartitionDualMul hF u (μ x) := by
        rw [hμ, repartitionDualMulRight_apply, repartitionDualMulRight_apply,
          repartitionDualMul_repartitionDualMul]
      have hω' : μ (u * x) ∈ weilDifferentialFiltration (D - G₀ - P) := by
        rw [hμ, repartitionDualMulRight_apply, hiff]
        have e : K₀ - (D - G₀ - P) = G₀ + (K₀ - (D - P)) := by abel
        rw [e]
        exact mul_mem_riemannRochSpace_add huL hxL
      refine ⟨hω', ?_⟩
      show τ (μ (u * x)) ∈ W₂.dualAnnihilator
      rw [Submodule.mem_dualAnnihilator]
      intro φ hφ
      obtain ⟨y, rfl⟩ := hρ φ
      rw [hτ, resMap_rho hρ hσ hD' hω' y, hμux, mul_single hF]
      have e : u * (y : K) = ((⟨u, huint⟩ * y : 𝔓.integers) : K) := rfl
      rw [e, ← resMap_rho hρ hσ hD hxS.1, map_mul]
      exact (Submodule.mem_dualAnnihilator _).mp hxS.2 _ (hmul ⟨u, huint⟩ hu _ hφ)
    haveI := finiteDimensional_weilDifferentialFiltration hF (D - G₀ - P)
    haveI : FiniteDimensional k T := Submodule.finiteDimensional_of_le inf_le_left
    have h1 : finrank k ↥(U * Vf) ≤ finrank k T := by
      rw [(Submodule.equivMapOfInjective _ hμinj (U * Vf)).finrank_eq]
      exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr hle)
    have h2 : finrank k ↥(T.map τ) = finrank k T := finrank_map_resMap hF hρ hσ hD' hDG0 inf_le_left
    have h3 : T.map τ ≤ W₂.dualAnnihilator := by rintro _ ⟨ω, hω, rfl⟩; exact hω.2
    have h4 := Submodule.finrank_mono h3
    have h5 := Subspace.finrank_add_finrank_dualAnnihilator_eq W₂
    omega

end Residue

/-! ### Castelnuovo's number -/

section Numerics

open Finset LargeNum

theorem castB_nonneg (r e : ℤ) : 0 ≤ castB r e :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- `B_r(e) / e` is nondecreasing: `B_r(e₀) e ≤ B_r(e) e₀` for `0 ≤ e₀ ≤ e`. -/
theorem castB_mul_le {r : ℤ} (hr : 1 ≤ r) {e₀ e : ℤ} (he₀ : 0 ≤ e₀) (h : e₀ ≤ e) :
    castB r e₀ * e ≤ castB r e * e₀ := by
  unfold castB
  rw [Finset.sum_mul, Finset.sum_mul]
  calc ∑ i ∈ Icc 1 e₀.toNat, max 0 (e₀ - 1 - (i : ℤ) * (r - 1)) * e
      ≤ ∑ i ∈ Icc 1 e₀.toNat, max 0 (e - 1 - (i : ℤ) * (r - 1)) * e₀ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi1 : (1 : ℤ) ≤ i := by
          have := (Finset.mem_Icc.mp hi).1; exact_mod_cast this
        have hc : 0 ≤ (i : ℤ) * (r - 1) := mul_nonneg (by omega) (by omega)
        rcases le_total (e₀ - 1 - (i : ℤ) * (r - 1)) 0 with h1 | h1
        · rw [max_eq_left h1, zero_mul]
          exact mul_nonneg (le_max_left _ _) he₀
        · rw [max_eq_right h1, max_eq_right (by linarith)]
          nlinarith
    _ ≤ ∑ i ∈ Icc 1 e.toNat, max 0 (e - 1 - (i : ℤ) * (r - 1)) * e₀ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_Icc] at hi ⊢
          exact ⟨hi.1, hi.2.trans (Int.toNat_le_toNat h)⟩
        · intro i _ _
          exact mul_nonneg (le_max_left _ _) he₀

/-- The partial sums of `B_r(e)` are bounded by `B_r(e)` (for `r ≥ 2`). -/
theorem partial_le_castB {r : ℤ} (hr : 2 ≤ r) (n i : ℕ) :
    ∑ l ∈ Icc 1 i, max 0 ((n : ℤ) - 1 - (l : ℤ) * (r - 1)) ≤ castB r n := by
  unfold castB
  rw [Int.toNat_natCast]
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 i) (fun l => l ≤ n)]
  have h0 : ∑ l ∈ (Icc 1 i).filter (fun l => ¬ l ≤ n),
      max 0 ((n : ℤ) - 1 - (l : ℤ) * (r - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_filter] at hl
    have : (n : ℤ) < l := by exact_mod_cast (not_le.mp hl.2)
    apply max_eq_left
    nlinarith
  rw [h0, add_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [Finset.mem_Icc]
    exact ⟨hl.1.1, hl.2⟩
  · intro _ _ _; exact le_max_left _ _

/-- **Castelnuovo's lower bound** from the increments of `(inc)`: if `h 0 = 1` and
`h i ≥ h (i − 1) + min(n, 1 + i (r − 1))`, then `h i ≥ i n + 1 − B_r(n)`. -/
theorem castelnuovo_lower {r : ℕ} (hr : 2 ≤ r) (n : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 1)
    (hstep : ∀ i, 1 ≤ i → h (i - 1) + min n (1 + i * (r - 1)) ≤ h i) (i : ℕ) :
    (i : ℤ) * n + 1 - castB r n ≤ h i := by
  have key : ∀ i : ℕ, 1 + (i : ℤ) * n -
      ∑ l ∈ Icc 1 i, max 0 ((n : ℤ) - 1 - (l : ℤ) * ((r : ℤ) - 1)) ≤ h i := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ m ih =>
      have hs := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hmin : ((min n (1 + (m + 1) * (r - 1)) : ℕ) : ℤ) =
          n - max 0 ((n : ℤ) - 1 - ((m + 1 : ℕ) : ℤ) * ((r : ℤ) - 1)) := by
        have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rcases le_total n (1 + (m + 1) * (r - 1)) with hle | hle
        · rw [min_eq_left hle, max_eq_left]
          · ring
          · have : (n : ℤ) ≤ 1 + ((m + 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) := by exact_mod_cast hle
            rw [hr1] at this
            linarith
        · rw [min_eq_right hle, max_eq_right]
          · push_cast; rw [hr1]; ring
          · have : 1 + ((m + 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hle
            rw [hr1] at this
            linarith
      have hs' : (h m : ℤ) + ((min n (1 + (m + 1) * (r - 1)) : ℕ) : ℤ) ≤ h (m + 1) := by
        exact_mod_cast hs
      rw [hmin] at hs'
      push_cast at hs' ⊢
      linarith
  have := key i
  have hp := partial_le_castB (r := (r : ℤ)) (by exact_mod_cast hr) n i
  linarith

end Numerics

/-! ### The criterion -/

section Main

variable {k : Type} [Field k]

theorem han_aux {B j a n : ℤ} (hB0 : 0 ≤ B) (h6 : 6 * B ≤ (j - 1) * n) (h2a : j - 1 ≤ 2 * a)
    (ha : 1 ≤ a) (hn : 1 ≤ n) : 2 * B + 1 ≤ a * n := by
  have h1 : (j - 1) * n ≤ 2 * a * n := mul_le_mul_of_nonneg_right h2a (by omega)
  have h2 : 1 ≤ a * n := one_le_mul_of_one_le_of_one_le ha hn
  rcases (show B = 0 ∨ 1 ≤ B by omega) with h0 | h0
  · rw [h0]; linarith
  · nlinarith

/-- A generating space `⟨1, z⟩` of dimension two: `K = k(z)`. -/
theorem finrank_adjoin_eq_one_of_dim_two {K : Type} [Field K] [Algebra k K] {V : Submodule k K}
    [FiniteDimensional k V] (h1V : (1 : K) ∈ V) (hV2 : finrank k V = 2) {z : K} (hzV : z ∈ V)
    (htr : ¬ IsAlgebraic k z) (hgen : IntermediateField.adjoin k (V : Set K) = ⊤) :
    finrank k⟮z⟯ K = 1 := by
  have hli : LinearIndependent k ![(1 : K), z] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right one_ne_zero, rfl⟩
    · exfalso
      apply htr
      have : z = algebraMap k K (-(b⁻¹ * a)) := by
        have h2 : b • z = -(a • (1 : K)) := eq_neg_of_add_eq_zero_right hab
        calc z = b⁻¹ • (b • z) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = algebraMap k K (-(b⁻¹ * a)) := by
            rw [h2, smul_neg, smul_smul, Algebra.algebraMap_eq_smul_one, neg_smul]
      rw [this]
      exact isAlgebraic_algebraMap _
  set S := Submodule.span k (Set.range ![(1 : K), z]) with hSdef
  have hS2 : finrank k S = 2 := by rw [finrank_span_eq_card hli]; rfl
  have hSV : S ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa using h1V
    · simpa using hzV
  have hSeq : S = V := Submodule.eq_of_le_of_finrank_eq hSV (by rw [hS2, hV2])
  have hVz : (V : Set K) ⊆ k⟮z⟯ := by
    rw [← hSeq]
    have : S ≤ (k⟮z⟯).toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa using (k⟮z⟯).one_mem
      · simpa using IntermediateField.mem_adjoin_simple_self k z
    exact fun x hx => this hx
  have htop : k⟮z⟯ = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin_le_iff.mpr hVz
  rw [htop]
  exact IntermediateField.finrank_top

/-- **Proposition `prop:residue`** (the `6c` route): from the uniform position theorem and the
uniform position of a second series on a general hyperplane section (`SecondSeriesGeneral`). -/
theorem residueCriterion [CharZero k] (hupt : UPT.UniformPositionThm)
    (hsec : SecondSeriesGeneral) : ThmAPoints.ResidueCriterion k := by
  intro F _ _ _ _ W h1 r j s e hW hj3 hs hrs hs2r hb _ hb' hcur hB6 hB2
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
  have hdimG₀ : ((r + 1 : ℕ) : ℤ) ≤ Divisor.degree G₀ + 1 := by
    have h1 := Divisor.dim_le_degree_posPart_add_one hK hKk G₀
    rw [posPart_eq_self.mpr hG₀nn] at h1
    have h2 : finrank k V ≤ Divisor.dim G₀ := by
      haveI := finiteDimensional_riemannRochSpace hK G₀
      exact Submodule.finrank_mono hG₀.1
    rw [hV1] at h2
    have : ((r + 1 : ℕ) : ℤ) ≤ (Divisor.dim G₀ : ℤ) := by exact_mod_cast h2
    linarith
  have hdegG₀ : Divisor.degree G₀ ≤ (e : ℤ) :=
    (Divisor.degree_le_of_le (hG₀.2 hVG)).trans hdegG
  have hr1 : 1 ≤ r := by omega
  have hG₀ne : G₀ ≠ 0 := by
    intro h0; rw [h0, Divisor.degree_zero] at hdimG₀; push_cast at hdimG₀; omega
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨z, hzV, hz⟩ := IncDegree.exists_poles_eq hK hG₀ hG₀nn hG₀ne
  have htr : ¬ IsAlgebraic k (z : K) := by
    intro halg
    obtain ⟨c, hc⟩ := hKk.isIntegral_iff.mp halg.isIntegral
    apply hG₀ne
    rw [← hz]
    ext Q
    rw [Divisor.coeff_poles, ← hc, Place.ord_algebraMap]
    simp
  have hdegz : (finrank k⟮(z : K)⟯ K : ℤ) = Divisor.degree G₀ := by
    rw [← Divisor.degree_poles hK z htr, hz]
  have hgenV : IntermediateField.adjoin k (V : Set K) = ⊤ := by
    rw [hVdef, LinearMap.coe_range]; exact hgen
  set n := finrank k⟮(z : K)⟯ K with hn
  have hd : (𝔓.degree : ℤ) = finrank k F := by rw [degree_eq_of_surjective hρ]
  suffices hfin : Divisor.degree G₀ ≤ s by
    exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G₀, hρ, hL1, hLρ, hgen, hfin,
      fun w => hG₀.1 ⟨w, rfl⟩⟩
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · have hr : r = 1 := by omega
    have h2 := finrank_adjoin_eq_one_of_dim_two h1V (by rw [hV1, hr]) hzV htr hgenV
    have hn1' : n = 1 := h2
    rw [← hdegz, hn1']
    push_cast
    omega
  -- `r ≥ 2`: Castelnuovo's bound
  have hinc := incBound_of_upt (k := k) hupt
  have hVz : V ≤ riemannRochSpace (Divisor.poles hK z) := by rw [hz]; exact hG₀.1
  set B := LargeNum.castB r n with hB
  have hcast : ∀ i : ℕ, (i : ℤ) * n + 1 - B ≤ finrank k ↥(V ^ i) := by
    intro i
    refine castelnuovo_lower hr2 n (fun i => finrank k ↥(V ^ i)) ?_ ?_ i
    · show finrank k ↥(V ^ 0) = 1
      rw [pow_zero, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]
    · intro i hi
      have := hinc K hK hKk z V h1V hzV hVz hgenV i hi
      rwa [hV1, show r + 1 - 2 = r - 1 by omega] at this
  -- transfer of the hypotheses from `e` to `e₀ = n`
  have hn_e : (n : ℤ) ≤ e := by rw [hdegz]; exact hdegG₀
  have hn1 : (1 : ℤ) ≤ n := by rw [hdegz]; push_cast at hdimG₀; omega
  have hBmul := castB_mul_le (r := (r : ℤ)) (by omega) (Nat.cast_nonneg n) hn_e
  have hBe0 := castB_nonneg (r : ℤ) (e : ℤ)
  have hB0 : 0 ≤ B := castB_nonneg _ _
  have he_pos : (0 : ℤ) < e := by omega
  have hB6' : 6 * B ≤ ((j : ℤ) - 1) * n := by
    have h1 : 6 * B * e ≤ ((j : ℤ) - 1) * n * e := by
      calc 6 * B * e = 6 * (B * e) := by ring
        _ ≤ 6 * (LargeNum.castB r e * n) := by linarith
        _ = (6 * LargeNum.castB r e) * n := by ring
        _ ≤ (((j : ℤ) - 1) * e) * n := mul_le_mul_of_nonneg_right hB6 (Nat.cast_nonneg n)
        _ = ((j : ℤ) - 1) * n * e := by ring
    exact le_of_mul_le_mul_right h1 he_pos
  have hBle : B ≤ LargeNum.castB r e := by
    have h1 : B * e ≤ LargeNum.castB r e * e := by
      have : LargeNum.castB r e * n ≤ LargeNum.castB r e * e :=
        mul_le_mul_of_nonneg_left hn_e hBe0
      linarith
    exact le_of_mul_le_mul_right h1 he_pos
  -- the genus
  set g := genus k K with hg
  have hVpow : ∀ i, 1 ≤ i → V ^ i ≤ riemannRochSpace (i • G₀) := fun i hi =>
    pow_le_riemannRochSpace hG₀.1 hi
  have hdegnsmul : ∀ i : ℕ, Divisor.degree (i • G₀) = i * n := by
    intro i; rw [map_nsmul, nsmul_eq_mul, hdegz]
  have hℓ : ∀ i : ℕ, 2 * (g : ℤ) - 2 < i * n →
      (finrank k ↥(riemannRochSpace (i • G₀)) : ℤ) = i * n + 1 - g := by
    intro i hi
    have := dim_eq_of_two_genus_lt hK hKk (i • G₀) (by rw [hdegnsmul]; exact hi)
    rw [hdegnsmul, Divisor.dim_def] at this
    exact this
  have hfinpow : ∀ i, 1 ≤ i → (finrank k ↥(V ^ i) : ℤ) ≤ finrank k ↥(riemannRochSpace (i • G₀)) := by
    intro i hi
    haveI := finiteDimensional_riemannRochSpace hK (i • G₀)
    exact_mod_cast Submodule.finrank_mono (hVpow i hi)
  have hgB : (g : ℤ) ≤ B := by
    have hpos : (2 * g + 1 : ℤ) ≤ ((2 * g + 1 : ℕ) : ℤ) * n := by
      have := le_mul_of_one_le_right (show (0 : ℤ) ≤ ((2 * g + 1 : ℕ) : ℤ) by positivity) hn1
      push_cast at this ⊢; exact this
    have h1 := hcast (2 * g + 1)
    have h2 := hfinpow (2 * g + 1) (by omega)
    have h3 := hℓ (2 * g + 1) (by linarith)
    linarith
  -- the common support
  set c : ℕ := (B - g).toNat with hc
  have hc' : (c : ℤ) = B - g := Int.toNat_of_nonneg (by linarith)
  set a := j / 2 with ha
  set a' := j - a with ha'
  have ha1 : 1 ≤ a := by omega
  have haa' : a ≤ a' := by omega
  have hjaa : j = a + a' := by omega
  have h2a : (j : ℤ) - 1 ≤ 2 * a := by omega
  have han : 2 * B + 1 ≤ (a : ℤ) * n :=
    han_aux hB0 hB6' h2a (by exact_mod_cast ha1) hn1
  have ha'n : (a : ℤ) * n ≤ (a' : ℤ) * n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast haa') (Nat.cast_nonneg n)
  have hjn : (j : ℤ) * n = ((j : ℤ) - 1) * n + n := by ring
  have hsupp : ∀ (D' : Divisor k K), a • G₀ + a' • G₀ = D' →
      ∀ (hVjD : V ^ j ≤ riemannRochSpace D') (φ : Module.Dual k ↥(riemannRochSpace D')),
      (∀ x (hx : x ∈ V ^ j), φ ⟨x, hVjD hx⟩ = 0) →
      ∃ Z, 0 ≤ Z ∧ Divisor.degree Z ≤ 2 * (c : ℤ) ∧ Kills D' Z φ := by
    intro D' hD'
    subst hD'
    intro hVjD φ hφ
    have hab : a • G₀ ≤ a' • G₀ := nsmul_le_nsmul_left hG₀nn haa'
    have hcb : (finrank k ↥(riemannRochSpace (a' • G₀)) : ℤ) ≤ finrank k ↥(V ^ a') + (c : ℤ) := by
      have h1 := hℓ a' (by linarith)
      have h2 := hcast a'
      linarith
    have hdimN : (g : ℤ) + 2 + (c : ℤ) ≤ finrank k ↥(V ^ a) := by
      have := hcast a
      linarith
    obtain ⟨Z, hZ0, hZdim, hZk⟩ := support_of_missing hK hKk hab (V ^ a) (V ^ a') (V ^ j)
      (hVpow a ha1) (hVpow a' (by omega))
      (fun x hx y hy => by rw [hjaa, pow_add]; exact Submodule.mul_mem_mul hx hy) (c : ℤ) hcb
      hdimN φ (fun x hx hxV => hφ x hxV)
    refine ⟨Z, hZ0, ?_, hZk⟩
    rw [map_sub, hdegnsmul] at hZdim
    have := hcast a
    linarith
  have hjG : a • G₀ + a' • G₀ = j • G₀ := by rw [← add_nsmul, ← hjaa]
  have hVj : V ^ j ≤ riemannRochSpace (j • G₀) := hVpow j (by omega)
  obtain ⟨Z, hZ0, hZdeg, hLZ⟩ := exists_common_support hK hKk (j • G₀) (V ^ j) hVj c
    (by rw [hdegnsmul]; linarith) (fun φ hφ => hsupp _ hjG hVj φ hφ)
  have hZ𝔓 : Z.coeff 𝔓 = 0 := by
    by_contra hne
    have := Divisor.degree_le_degree_of_coeff_ne_zero hZ0 hne
    rw [hd] at this
    linarith
  set D := j • G₀ - Z with hDdef
  have hD𝔓 : D.coeff 𝔓 = 0 := by
    rw [hDdef, WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hG₀𝔓, hZ𝔓]; simp
  have hdegD : Divisor.degree D = j * n - Divisor.degree Z := by
    rw [hDdef, map_sub, hdegnsmul]
  have hnonspecial : ∀ D' : Divisor k K, 2 * (g : ℤ) - 2 < Divisor.degree D' →
      weilDifferentialFiltration D' = ⊥ := by
    intro D' h
    rw [weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hK hKk,
      Divisor.indexOfSpecialty_def]
    have := dim_eq_of_two_genus_lt hK hKk D' h
    linarith
  have hD0 := hnonspecial D (by rw [hdegD]; linarith)
  have hDG0 := hnonspecial (D - G₀) (by rw [map_sub, hdegD, ← hdegz]; linarith)
  -- residues of `V^j`
  set ι := IncDegree.incl 𝔓 with hι
  set Vint : Submodule k 𝔓.integers := Submodule.comap ι.toLinearMap V with hVint
  have hint : ∀ x ∈ V, x ∈ 𝔓.integers := by
    rintro _ ⟨w, rfl⟩
    exact (hLρ w).1
  have hmapV : Submodule.map ι.toLinearMap Vint = V := by
    apply le_antisymm
    · exact Submodule.map_comap_le _ _
    · intro x hx
      exact ⟨⟨x, hint x hx⟩, hx, rfl⟩
  have hmapW : Submodule.map ρ.toLinearMap Vint = W := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hy
      obtain ⟨h, hρ'⟩ := hLρ w
      have : y = ⟨L w, h⟩ := Subtype.ext hw.symm
      subst this
      simp only [AlgHom.toLinearMap_apply]
      rw [hρ']
      exact w.2
    · intro w hw
      obtain ⟨h, hρ'⟩ := hLρ ⟨w, hw⟩
      exact ⟨⟨L ⟨w, hw⟩, h⟩, ⟨⟨w, hw⟩, rfl⟩, hρ'⟩
  have hVi : Submodule.map ι.toLinearMap (Vint ^ j) = V ^ j := by
    rw [Submodule.map_pow, hmapV]
  have hWi : Submodule.map ρ.toLinearMap (Vint ^ j) = W ^ j := by
    rw [Submodule.map_pow, hmapW]
  have hLD : ∀ y : 𝔓.integers, (y : K) ∈ riemannRochSpace D → ρ y ∈ W ^ j := by
    intro y hy
    have hyV : (y : K) ∈ V ^ j := hLZ hy
    rw [← hVi] at hyV
    obtain ⟨y', hy', hyy⟩ := hyV
    have : y' = y := IncDegree.incl_injective 𝔓 hyy
    subst this
    rw [← hWi]
    exact ⟨y', hy', rfl⟩
  have hmul : ∀ u : 𝔓.integers, (u : K) ∈ V → ∀ φ ∈ W ^ (j - 1), ρ u * φ ∈ W ^ j := by
    intro u hu φ hφ
    have huV : u ∈ Vint := hu
    have hρu : ρ u ∈ W := by rw [← hmapW]; exact ⟨u, huV, rfl⟩
    have hWj : W ^ j = W * W ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hWj]
    exact Submodule.mul_mem_mul hρu hφ
  obtain ⟨G₁, Vf, hVfG, hdim1, hdim2⟩ :=
    exists_residue_space hK hKk hρ hD𝔓 hG₀𝔓 hD0 hDG0 hG₀.1 hLD hmul
  exact secondSeries hsec hK hKk h1V hgenV hG₀ hVfG (r := r) (s := s) hV1 hrs hs2r (by omega)
    (fun h => by have := hb' h; omega) (by omega)

end Main

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.residueCriterion
