import Castelnuovo.LocalField
import Castelnuovo.LocalModel
import Castelnuovo.LocalPole

/-!
# Section 3: the function field `K = Frac(𝒜/𝔭)`

Source: `linear_ranges.tex`, §3: "For any minimal prime `𝔭 ⊆ 𝔪` set `K = Frac(𝒜/𝔭)`. It contains
`k(z)`, since nonzero polynomials in `z` are nonzero divisors and a minimal prime contains none."
Here: `K` is an algebraic function field over `k` (finite over `k(z)`).
-/

namespace Castelnuovo.LocalAlg

open Module Polynomial TauCeti IntermediateField
open scoped nonZeroDivisors

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {x : F} {P : Submodule k F} {l : ℕ} {b : Basis (Fin l) k P}
variable {V : Submodule k[X] (Fin l → k[X])} {S' : Submodule k F}

noncomputable instance CA.instAlgebraK {A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])}
    {hAV : ∀ y, ∀ m ∈ V, A y m ∈ V} [IsMulCommutative (opAlg A hAV)] : Algebra k (CA A hAV) :=
  ((algebraMap k[X] (CA A hAV)).comp (algebraMap k k[X])).toAlgebra

instance CA.instTowerK {A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])}
    {hAV : ∀ y, ∀ m ∈ V, A y m ∈ V} [IsMulCommutative (opAlg A hAV)] :
    IsScalarTower k k[X] (CA A hAV) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `k(X)` is an algebraic function field. -/
theorem isFunctionField_fractionRing_polynomial : IsFunctionField k (FractionRing k[X]) := by
  set t := algebraMap k[X] (FractionRing k[X]) X
  have ht : Transcendental k t := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    rw [show t = algebraMap k[X] (FractionRing k[X]) X from rfl, aeval_algebraMap_apply,
      aeval_X_left_apply] at hp
    exact IsFractionRing.injective k[X] (FractionRing k[X]) (hp.trans (map_zero _).symm)
  have htop : k⟮t⟯ = ⊤ := by
    refine eq_top_iff.mpr fun f _ => ?_
    obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) f
    have hmem : ∀ g : k[X], algebraMap k[X] (FractionRing k[X]) g ∈ k⟮t⟯ := by
      intro g
      have : algebraMap k[X] (FractionRing k[X]) g = aeval t g := by
        rw [show t = algebraMap k[X] (FractionRing k[X]) X from rfl, aeval_algebraMap_apply,
          aeval_X_left_apply]
      rw [this]
      exact IntermediateField.algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k t)
    exact div_mem (hmem a) (hmem c)
  haveI : FiniteDimensional k⟮t⟯ (FractionRing k[X]) :=
    Module.finite_of_finrank_eq_succ (IntermediateField.finrank_eq_one_iff_eq_top.mpr htop)
  exact IsFunctionField.of_finiteDimensional_adjoin ht

variable (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
  [IsMulCommutative (opAlg A hAV)]
  (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)

include hsat in
theorem quot_algebraMap_injective (𝔭 : Ideal (CA A hAV)) (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) :
    Function.Injective (algebraMap k[X] (CA A hAV ⧸ 𝔭)) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  rw [IsScalarTower.algebraMap_apply k[X] (CA A hAV) (CA A hAV ⧸ 𝔭), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at hg
  exact (CA.algebraMap_mem_minimal_iff A hAV hsat 𝔭 h𝔭 g).mp hg

include hsat in
/-- `K = Frac(𝒜/𝔭)` is an algebraic function field over `k`. -/
theorem isFunctionField_K (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) :
    IsFunctionField k (FractionRing (CA A hAV ⧸ 𝔭)) := by
  haveI := CA.finite A hAV hsat
  haveI : Module.Finite k[X] (CA A hAV ⧸ 𝔭) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k[X] 𝔭).toLinearMap
      Ideal.Quotient.mk_surjective
  haveI : Module.IsTorsionFree k[X] (CA A hAV ⧸ 𝔭) :=
    isTorsionFree_iff_algebraMap_injective.mpr (quot_algebraMap_injective A hAV hsat 𝔭 h𝔭)
  haveI : FaithfulSMul k[X] (FractionRing (CA A hAV ⧸ 𝔭)) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]
    exact (IsFractionRing.injective (CA A hAV ⧸ 𝔭) _).comp
      (quot_algebraMap_injective A hAV hsat 𝔭 h𝔭)
  letI := FractionRing.liftAlgebra k[X] (FractionRing (CA A hAV ⧸ 𝔭))
  haveI : FiniteDimensional (FractionRing k[X]) (FractionRing (CA A hAV ⧸ 𝔭)) := inferInstance
  haveI : IsScalarTower k (FractionRing k[X]) (FractionRing (CA A hAV ⧸ 𝔭)) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]),
      ← IsScalarTower.algebraMap_apply k[X] (FractionRing k[X]) (FractionRing (CA A hAV ⧸ 𝔭)),
      ← IsScalarTower.algebraMap_apply k k[X] (FractionRing (CA A hAV ⧸ 𝔭))]
  exact IsFunctionField.finite_extension (F := FractionRing k[X])
    isFunctionField_fractionRing_polynomial


section Theta

variable (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime]

/-- `θ : 𝒜 → 𝒜/𝔭 → K`. -/
noncomputable def theta : opAlg A hAV →+* FractionRing (CA A hAV ⧸ 𝔭) :=
  (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))).comp
    ((Ideal.Quotient.mk 𝔭).comp (toCA A hAV))

theorem theta_algebraMap (g : k[X]) :
    theta A hAV 𝔭 (algebraMap k[X] (opAlg A hAV) g) =
      algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) g := by
  rw [IsScalarTower.algebraMap_apply k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)),
    IsScalarTower.algebraMap_apply k[X] (CA A hAV) (CA A hAV ⧸ 𝔭)]
  rfl

theorem theta_comp_algebraMap :
    (theta A hAV 𝔭).comp (algebraMap k[X] (opAlg A hAV)) =
      algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) :=
  RingHom.ext fun g => theta_algebraMap A hAV 𝔭 g

/-- `z ∈ K`. -/
noncomputable abbrev zK : FractionRing (CA A hAV ⧸ 𝔭) := algebraMap k[X] _ X

include hsat in
theorem zK_ne_zero (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) : zK A hAV 𝔭 ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭))) := by
    rw [IsScalarTower.algebraMap_eq k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]
    exact (IsFractionRing.injective (CA A hAV ⧸ 𝔭) _).comp
      (quot_algebraMap_injective A hAV hsat 𝔭 h𝔭)
  exact X_ne_zero (hinj (h.trans (map_zero _).symm))

/-- `f_y ∈ K`. -/
noncomputable abbrev fK (y : S') : FractionRing (CA A hAV ⧸ 𝔭) := theta A hAV 𝔭 (abarElt A hAV y)

/-- `R₀ = k[z]` and `R∞ = k[1/z]` inside `K`. -/
theorem algebraMap_comp_aeval_eq (w : FractionRing (CA A hAV ⧸ 𝔭)) (φ : k[X] →+* FractionRing (CA A hAV ⧸ 𝔭))
    (hφC : ∀ c : k, φ (C c) = algebraMap k _ c) (hφX : φ X = w) :
    (algebraMap (Algebra.adjoin k ({w} : Set (FractionRing (CA A hAV ⧸ 𝔭))))
        (FractionRing (CA A hAV ⧸ 𝔭))).comp
      (aeval (R := k) (⟨w, Algebra.self_mem_adjoin_singleton k w⟩ :
        Algebra.adjoin k ({w} : Set (FractionRing (CA A hAV ⧸ 𝔭))))).toRingHom = φ := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, hφC]
    rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hφX]
    rfl

theorem algebraMap_C_K (c : k) :
    algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) (C c) = algebraMap k _ c := by
  rw [IsScalarTower.algebraMap_apply k k[X] (FractionRing (CA A hAV ⧸ 𝔭)) c, Polynomial.algebraMap_eq]

/-- `f_y` is integral over `k[z]`. -/
theorem isIntegral_fK (y : S') :
    IsIntegral (Algebra.adjoin k ({zK A hAV 𝔭} : Set (FractionRing (CA A hAV ⧸ 𝔭))))
      (fK A hAV 𝔭 y) := by
  set ψ := (aeval (R := k) (⟨zK A hAV 𝔭, Algebra.self_mem_adjoin_singleton k _⟩ :
    Algebra.adjoin k ({zK A hAV 𝔭} : Set (FractionRing (CA A hAV ⧸ 𝔭))))).toRingHom
  have key := algebraMap_comp_aeval_eq A hAV 𝔭 (zK A hAV 𝔭)
    (algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭))) (algebraMap_C_K A hAV 𝔭) rfl
  refine ⟨(A y).charpoly.map ψ, (LinearMap.charpoly_monic _).map ψ, ?_⟩
  rw [eval₂_map, key, ← theta_comp_algebraMap A hAV 𝔭, ← eval_map]
  exact charpoly_eval_theta A hAV (theta A hAV 𝔭) y

/-- `f_y / z` is integral over `k[1/z]`. -/
theorem isIntegral_fK_div (hAio : ∀ y (p : P), A y (iota b p) ∈ Mdeg l 1)
    (hz : zK A hAV 𝔭 ≠ 0) (y : S') :
    IsIntegral (Algebra.adjoin k ({(zK A hAV 𝔭)⁻¹} : Set (FractionRing (CA A hAV ⧸ 𝔭))))
      (fK A hAV 𝔭 y / zK A hAV 𝔭) := by
  have hz' : theta A hAV 𝔭 (algebraMap k[X] (opAlg A hAV) X) ≠ 0 := by
    rw [theta_algebraMap]; exact hz
  obtain ⟨p, hp, hp0⟩ := integral_infinity A hAV hAio (theta A hAV 𝔭) y hz'
  set ψ := (aeval (R := k) (⟨(zK A hAV 𝔭)⁻¹, Algebra.self_mem_adjoin_singleton k _⟩ :
    Algebra.adjoin k ({(zK A hAV 𝔭)⁻¹} : Set (FractionRing (CA A hAV ⧸ 𝔭))))).toRingHom
  have key := algebraMap_comp_aeval_eq A hAV 𝔭 (zK A hAV 𝔭)⁻¹
    (eval₂RingHom (((theta A hAV 𝔭).comp (algebraMap k[X] (opAlg A hAV))).comp C)
      (theta A hAV 𝔭 (algebraMap k[X] (opAlg A hAV) X))⁻¹)
    (fun c => by
      simp only [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, theta_algebraMap]
      exact algebraMap_C_K A hAV 𝔭 c)
    (by simp only [coe_eval₂RingHom, eval₂_X, theta_algebraMap])
  refine ⟨p.map ψ, hp.map ψ, ?_⟩
  rw [eval₂_map, key, ← eval_map]
  simpa only [theta_algebraMap] using hp0

end Theta

end Castelnuovo.LocalAlg
