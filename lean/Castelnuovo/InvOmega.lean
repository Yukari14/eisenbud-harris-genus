import Castelnuovo.GenericPencil

/-!
# Base change from `K₀ = k(X_σ)` to its algebraic closure

`ι₂ : K₀ ⊗[k] F → Ω ⊗[k] F`, `Ω = AlgebraicClosure K₀`, and the facts needed to move the
generic pencil to an algebraically closed base:

* (O1) `ι₂_smul`: `ι₂` is semilinear over `K₀ → Ω`;
* (O2) `finrank_span_ι₂`: `dim_Ω (Ω·ι₂ X) = dim_{K₀} X`;
* (O3) `span_ι₂_mul`, `span_ι₂_sup`, `span_ι₂_span`;
* (O4) `exists_derivΩ_A`, `exists_derivΩ_B`: derivations of `Ω ⊗ F` (extending `∂/∂X_v`
  through `K₀ → Ω`, which is formally étale in characteristic `0`);
* (O5) `span_ι₂_leftKer`, `exists_φΩ`: left kernels commute with the base change.

The linear algebra is done once for an abstract "coordinatewise scalar extension"
`f : V → V'` sending a `K`-basis of `V` to an `L`-basis of `V'`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Inverse

open Module Castelnuovo.GenericPencil
open scoped TensorProduct

/-! ## Coordinatewise scalar extension -/

section General

variable {K L V V' : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module L V']

theorem ext_zero (f : V → V') (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) :
    f 0 = 0 := by
  have h := hsmul 0 0
  rwa [zero_smul, map_zero, zero_smul] at h

theorem ext_sum (f : V → V') (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) {ι : Type*} (s : Finset ι)
    (g : ι → V) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ext_zero f hsmul]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem span_image_span (f : V → V') (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) (s : Set V) :
    Submodule.span L (f '' (Submodule.span K s : Set V)) = Submodule.span L (f '' s) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [ext_zero f hsmul]; exact zero_mem _
    | add x y _ _ hx hy => rw [hadd]; exact add_mem hx hy
    | smul c x _ hx => rw [hsmul]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem ext_coord {ι : Type*} [Fintype ι] (f : V → V') (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) (bV : Basis ι K V)
    (bV' : Basis ι L V') (hb : ∀ i, f (bV i) = bV' i) (x : V) :
    bV'.equivFun (f x) = fun i => algebraMap K L (bV.equivFun x i) := by
  apply bV'.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
  conv_lhs => rw [← bV.sum_equivFun x]
  rw [ext_sum f hadd hsmul]
  simp only [hsmul, hb]

theorem ext_li {ι κ : Type*} [Fintype ι] (f : V → V') (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) (bV : Basis ι K V)
    (bV' : Basis ι L V') (hb : ∀ i, f (bV i) = bV' i) {v : κ → V}
    (hv : LinearIndependent K v) : LinearIndependent L (fun j => f (v j)) := by
  have h1 : LinearIndependent K (fun j => bV.equivFun (v j)) :=
    hv.map' bV.equivFun.toLinearMap bV.equivFun.ker
  have h2 : LinearIndependent L (fun j => algebraMap K L ∘ bV.equivFun (v j)) :=
    linearIndependent_algebraMap_comp_iff.mpr h1
  refine LinearIndependent.of_comp bV'.equivFun.toLinearMap ?_
  convert h2 using 1
  funext j
  exact ext_coord f hadd hsmul bV bV' hb (v j)

theorem span_range_coe_basis {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {X : Submodule R M} {ι : Type*} (b : Basis ι R X) :
    Submodule.span R (Set.range fun i => (b i : M)) = X := by
  rw [show (Set.range fun i => (b i : M)) = X.subtype '' Set.range b from Set.range_comp _ _,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem finrank_span_image [FiniteDimensional K V] {ι : Type*} [Fintype ι] (f : V → V')
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) (bV : Basis ι K V)
    (bV' : Basis ι L V') (hb : ∀ i, f (bV i) = bV' i) (X : Submodule K V) :
    finrank L (Submodule.span L (f '' (X : Set V))) = finrank K X := by
  let v := Module.finBasis K X
  have e1 : Submodule.span L (f '' (X : Set V)) =
      Submodule.span L (Set.range fun i => f (v i : V)) := by
    rw [show (Set.range fun i => f (v i : V)) = f '' Set.range fun i => (v i : V) from
        Set.range_comp _ _, ← span_image_span f hadd hsmul (Set.range fun i => (v i : V)),
      span_range_coe_basis v]
  rw [e1, finrank_span_eq_card (ext_li f hadd hsmul bV bV' hb (v := fun i => (v i : V))
    (v.linearIndependent.map' X.subtype X.ker_subtype)), Fintype.card_fin]

theorem finrank_inf_ker_add {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (T : V →ₗ[K] W) (X : Submodule K V) :
    finrank K ↥(X ⊓ LinearMap.ker T) + finrank K ↥(X.map T) = finrank K X := by
  have h := LinearMap.finrank_range_add_finrank_ker (T.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

/-- Kernels commute with a coordinatewise scalar extension. -/
theorem span_image_inf_ker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module L W']
    (f : V → V') (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : K) x, f (c • x) = algebraMap K L c • f x) (bV : Basis ι K V)
    (bV' : Basis ι L V') (hb : ∀ i, f (bV i) = bV' i)
    (g : W → W') (gadd : ∀ x y, g (x + y) = g x + g y)
    (gsmul : ∀ (c : K) x, g (c • x) = algebraMap K L c • g x) (bW : Basis κ K W)
    (bW' : Basis κ L W') (hbW : ∀ i, g (bW i) = bW' i)
    (T : V →ₗ[K] W) (T' : V' →ₗ[L] W') (hT : ∀ x, T' (f x) = g (T x)) (X : Submodule K V) :
    Submodule.span L (f '' ((X ⊓ LinearMap.ker T : Submodule K V) : Set V)) =
      Submodule.span L (f '' (X : Set V)) ⊓ LinearMap.ker T' := by
  haveI : FiniteDimensional K V := Module.Finite.of_basis bV
  haveI : FiniteDimensional L V' := Module.Finite.of_basis bV'
  haveI : FiniteDimensional K W := Module.Finite.of_basis bW
  have hle : Submodule.span L (f '' ((X ⊓ LinearMap.ker T : Submodule K V) : Set V)) ≤
      Submodule.span L (f '' (X : Set V)) ⊓ LinearMap.ker T' := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := Submodule.mem_inf.mp hx
    refine Submodule.mem_inf.mpr ⟨Submodule.subset_span ⟨x, hx'.1, rfl⟩, ?_⟩
    rw [LinearMap.mem_ker, hT, LinearMap.mem_ker.mp hx'.2, ext_zero g gsmul]
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have e1 := finrank_inf_ker_add T X
  have e2 := finrank_inf_ker_add T' (Submodule.span L (f '' (X : Set V)))
  have e3 : Submodule.map T' (Submodule.span L (f '' (X : Set V))) =
      Submodule.span L (g '' (X.map T : Set W)) := by
    rw [Submodule.map_span, Set.image_image, Submodule.map_coe, Set.image_image]
    simp only [hT]
  rw [e3, finrank_span_image g gadd gsmul bW bW' hbW,
    finrank_span_image f hadd hsmul bV bV' hb] at e2
  rw [finrank_span_image f hadd hsmul bV bV' hb]
  omega

/-- Coordinatewise `algebraMap` on `κ → K`. -/
def piMap (K L : Type*) [Field K] [Field L] [Algebra K L] (κ : Type*) (v : κ → K) : κ → L :=
  fun i => algebraMap K L (v i)

theorem piMap_add (κ : Type*) (x y : κ → K) :
    piMap K L κ (x + y) = piMap K L κ x + piMap K L κ y := by
  funext i; simp [piMap]

theorem piMap_smul (κ : Type*) (c : K) (x : κ → K) :
    piMap K L κ (c • x) = algebraMap K L c • piMap K L κ x := by
  funext i; simp [piMap]

theorem piMap_basis (κ : Type*) [Fintype κ] [DecidableEq κ] (i : κ) :
    piMap K L κ (Pi.basisFun K κ i) = Pi.basisFun L κ i := by
  funext j
  by_cases h : j = i <;> simp [piMap, Pi.single_apply, h]

/-- Left kernels as kernels of a map to `K^n`, given a spanning family of `P`. -/
theorem leftKer_eq_inf_ker {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (S P : Submodule K A) (φ : A →ₗ[K] K) (y : Fin n → A)
    (hy : Submodule.span K (Set.range y) = P) :
    leftKer S P φ = S ⊓ LinearMap.ker (LinearMap.pi fun j => φ ∘ₗ LinearMap.mulRight K (y j)) := by
  ext u
  rw [mem_leftKer, Submodule.mem_inf, LinearMap.mem_ker, ← hy]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext j
    simpa using h (y j) (Submodule.subset_span ⟨j, rfl⟩)
  · intro h z hz
    have hle : Submodule.span K (Set.range y) ≤ LinearMap.ker (φ ∘ₗ LinearMap.mulLeft K u) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have := congrFun h j
      simpa using this
    simpa using hle hz

end General

/-! ## The map `ι₂ : K₀ ⊗ F → Ω ⊗ F` -/

section Omega

variable {k F : Type} [Field k] [Field F] [Algebra k F] {σ : Type}

local notation "𝕂" => K0 σ k
local notation "𝕃" => AlgebraicClosure (K0 σ k)

/-- Base change `K₀ ⊗ F → Ω ⊗ F`, `Ω = AlgebraicClosure K₀`. -/
noncomputable def ι₂ : K0 σ k ⊗[k] F →ₐ[k] AlgebraicClosure (K0 σ k) ⊗[k] F :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (K0 σ k) (AlgebraicClosure (K0 σ k)))
    (AlgHom.id k F)

theorem ι₂_tmul (a : 𝕂) (m : F) : ι₂ (a ⊗ₜ[k] m) = algebraMap 𝕂 𝕃 a ⊗ₜ[k] m := by
  simp [ι₂]

/-- (O1) -/
theorem ι₂_smul (c : 𝕂) (x : 𝕂 ⊗[k] F) : ι₂ (c • x) = algebraMap 𝕂 𝕃 c • ι₂ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [TensorProduct.smul_tmul', ι₂_tmul, ι₂_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- (O3c) -/
theorem span_ι₂_span (s : Set (𝕂 ⊗[k] F)) :
    Submodule.span 𝕃 (ι₂ '' (Submodule.span 𝕂 s : Set (𝕂 ⊗[k] F))) =
      Submodule.span 𝕃 (ι₂ '' s) :=
  span_image_span (L := 𝕃) ι₂ (map_add ι₂) ι₂_smul s

/-- (O3a) -/
theorem span_ι₂_mul (X Y : Submodule 𝕂 (𝕂 ⊗[k] F)) :
    Submodule.span 𝕃 (ι₂ '' ((X * Y : Submodule 𝕂 (𝕂 ⊗[k] F)) : Set (𝕂 ⊗[k] F))) =
      Submodule.span 𝕃 (ι₂ '' (X : Set (𝕂 ⊗[k] F))) *
        Submodule.span 𝕃 (ι₂ '' (Y : Set (𝕂 ⊗[k] F))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.mul_induction_on (C := fun z => ι₂ z ∈ Submodule.span 𝕃
      (ι₂ '' (X : Set (𝕂 ⊗[k] F))) * Submodule.span 𝕃 (ι₂ '' (Y : Set (𝕂 ⊗[k] F)))) hz ?_ ?_
    · intro x hx y hy
      rw [map_mul]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨x, hx, rfl⟩)
        (Submodule.subset_span ⟨y, hy, rfl⟩)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨x * y, Submodule.mul_mem_mul hx hy, map_mul _ _ _⟩

/-- (O3b) -/
theorem span_ι₂_sup (X Y : Submodule 𝕂 (𝕂 ⊗[k] F)) :
    Submodule.span 𝕃 (ι₂ '' ((X ⊔ Y : Submodule 𝕂 (𝕂 ⊗[k] F)) : Set (𝕂 ⊗[k] F))) =
      Submodule.span 𝕃 (ι₂ '' (X : Set (𝕂 ⊗[k] F))) ⊔
        Submodule.span 𝕃 (ι₂ '' (Y : Set (𝕂 ⊗[k] F))) := by
  have h : X ⊔ Y = Submodule.span 𝕂 ((X : Set (𝕂 ⊗[k] F)) ∪ Y) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [h, span_ι₂_span, Set.image_union, Submodule.span_union]

variable [FiniteDimensional k F]

variable (σ k F) in
/-- The basis `1 ⊗ b_i` of `K₀ ⊗ F`. -/
noncomputable def basA : Basis (Fin (finrank k F)) 𝕂 (𝕂 ⊗[k] F) :=
  Algebra.TensorProduct.basis 𝕂 (Module.finBasis k F)

variable (σ k F) in
/-- The basis `1 ⊗ b_i` of `Ω ⊗ F`. -/
noncomputable def basB : Basis (Fin (finrank k F)) 𝕃 (𝕃 ⊗[k] F) :=
  Algebra.TensorProduct.basis 𝕃 (Module.finBasis k F)

theorem ι₂_basA (i : Fin (finrank k F)) : ι₂ (basA k F σ i) = basB k F σ i := by
  simp [basA, basB, Algebra.TensorProduct.basis_apply, ι₂_tmul]

instance finiteDimensional_Ω : FiniteDimensional 𝕃 (𝕃 ⊗[k] F) :=
  Module.Finite.of_basis (basB k F σ)

/-- (O2) -/
theorem finrank_span_ι₂ (X : Submodule 𝕂 (𝕂 ⊗[k] F)) :
    finrank 𝕃 (Submodule.span 𝕃 (ι₂ '' (X : Set (𝕂 ⊗[k] F)))) = finrank 𝕂 X :=
  finrank_span_image (L := 𝕃) ι₂ (map_add ι₂) ι₂_smul (basA k F σ) (basB k F σ) ι₂_basA X

/-- The extension of a functional `φ : K₀ ⊗ F → K₀` to `Ω ⊗ F → Ω`. -/
noncomputable def φΩ (φ : 𝕂 ⊗[k] F →ₗ[𝕂] 𝕂) : 𝕃 ⊗[k] F →ₗ[𝕃] 𝕃 :=
  (basB k F σ).constr 𝕃 fun i => algebraMap 𝕂 𝕃 (φ (basA k F σ i))

theorem φΩ_ι₂ (φ : 𝕂 ⊗[k] F →ₗ[𝕂] 𝕂) (x : 𝕂 ⊗[k] F) :
    φΩ φ (ι₂ x) = algebraMap 𝕂 𝕃 (φ x) := by
  conv_lhs => rw [← (basA k F σ).sum_equivFun x]
  conv_rhs => rw [← (basA k F σ).sum_equivFun x]
  simp only [φΩ, map_sum, ι₂_smul, ι₂_basA, map_smul, Basis.constr_basis, smul_eq_mul, map_mul]

/-- (O5) Left kernels commute with `K₀ → Ω`. -/
theorem span_ι₂_leftKer (V : Submodule 𝕂 (𝕂 ⊗[k] F)) (φ : 𝕂 ⊗[k] F →ₗ[𝕂] 𝕂) :
    Submodule.span 𝕃 (ι₂ '' (leftKer V (V * V) φ : Set (𝕂 ⊗[k] F))) =
      leftKer (Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))))
        (Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))) *
          Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F)))) (φΩ φ) := by
  classical
  let b := Module.finBasis 𝕂 ↥(V * V)
  let y : Fin (finrank 𝕂 ↥(V * V)) → 𝕂 ⊗[k] F := fun j => (b j : 𝕂 ⊗[k] F)
  have hy : Submodule.span 𝕂 (Set.range y) = V * V := span_range_coe_basis b
  have hyΩ : Submodule.span 𝕃 (Set.range fun j => ι₂ (y j)) =
      Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))) *
        Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))) := by
    rw [show (Set.range fun j => ι₂ (y j)) = ι₂ '' Set.range y from Set.range_comp _ _,
      ← span_ι₂_span, hy, span_ι₂_mul]
  rw [leftKer_eq_inf_ker V (V * V) φ y hy, leftKer_eq_inf_ker _ _ (φΩ φ) _ hyΩ]
  refine span_image_inf_ker (L := 𝕃) ι₂ (map_add ι₂) ι₂_smul (basA k F σ) (basB k F σ) ι₂_basA
    (piMap 𝕂 𝕃 _) (piMap_add _) (piMap_smul _) (Pi.basisFun 𝕂 _) (Pi.basisFun 𝕃 _)
    (piMap_basis _) _ _ ?_ V
  intro x
  funext j
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, piMap]
  rw [← map_mul, φΩ_ι₂]

/-- (O5), existential form. -/
theorem exists_φΩ (φ : 𝕂 ⊗[k] F →ₗ[𝕂] 𝕂) :
    ∃ φ' : 𝕃 ⊗[k] F →ₗ[𝕃] 𝕃, (∀ x, φ' (ι₂ x) = algebraMap 𝕂 𝕃 (φ x)) ∧
      ∀ (V : Submodule 𝕂 (𝕂 ⊗[k] F)) (u : 𝕃 ⊗[k] F),
        u ∈ Submodule.span 𝕃 (ι₂ '' (leftKer V (V * V) φ : Set (𝕂 ⊗[k] F))) ↔
          u ∈ Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))) ∧
            ∀ z ∈ Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))) *
              Submodule.span 𝕃 (ι₂ '' (V : Set (𝕂 ⊗[k] F))), φ' (u * z) = 0 :=
  ⟨φΩ φ, φΩ_ι₂ φ, fun V u => by rw [span_ι₂_leftKer]; exact mem_leftKer⟩

end Omega

/-! ## Derivations of `Ω ⊗ F` -/

section Deriv

variable {k : Type} [Field k] [CharZero k] {σ : Type}

local notation "𝕂" => K0 σ k
local notation "𝕃" => AlgebraicClosure (K0 σ k)

instance charZero_K0 : CharZero 𝕂 :=
  charZero_of_injective_algebraMap (algebraMap k 𝕂).injective

instance formallyEtale_Ω : Algebra.FormallyEtale 𝕂 𝕃 :=
  Algebra.FormallyEtale.of_isSeparable 𝕂 𝕃

variable [DecidableEq σ]

/-- `∂/∂X_v` as a derivation of `K₀`. -/
noncomputable def dKder (v : σ) : Derivation k 𝕂 𝕂 :=
  Derivation.mk' (dK v) fun a b => by
    rw [dK_mul, smul_eq_mul, smul_eq_mul, mul_comm (dK v a) b]

/-- The extension of `∂/∂X_v` to `Ω` (through `Ω ⊗_{K₀} Ω[K₀/k] ≃ Ω[Ω/k]`). -/
noncomputable def δ (v : σ) : Derivation k 𝕃 𝕃 :=
  (((Algebra.linearMap 𝕂 𝕃).comp (dKder v).liftKaehlerDifferential).liftBaseChange 𝕃 ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k 𝕂 𝕃).symm.toLinearMap).compDer
    (KaehlerDifferential.D k 𝕃)

theorem δ_algebraMap (v : σ) (x : 𝕂) : δ v (algebraMap 𝕂 𝕃 x) = algebraMap 𝕂 𝕃 (dK v x) := by
  simp only [δ, Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, Derivation.coeFn_coe, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.linearMap_apply]
  rfl

theorem δ_mul (v : σ) (a b : 𝕃) : δ v (a * b) = δ v a * b + a * δ v b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

variable {F : Type} [Field F] [Algebra k F]

/-- `δ_v ⊗ id` on `Ω ⊗ F`. -/
noncomputable def DΩ (v : σ) : 𝕃 ⊗[k] F →ₗ[k] 𝕃 ⊗[k] F :=
  LinearMap.rTensor F ((δ v : Derivation k 𝕃 𝕃) : 𝕃 →ₗ[k] 𝕃)

theorem DΩ_tmul (v : σ) (c : 𝕃) (m : F) : DΩ v (c ⊗ₜ[k] m) = δ v c ⊗ₜ[k] m := rfl

theorem DΩ_mul (v : σ) (x y : 𝕃 ⊗[k] F) : DΩ v (x * y) = DΩ v x * y + x * DΩ v y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c' m' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, DΩ_tmul, δ_mul, TensorProduct.add_tmul]
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']; abel
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']; abel

theorem DΩ_smul (v : σ) (c : 𝕃) (x : 𝕃 ⊗[k] F) : DΩ v (c • x) = δ v c • x + c • DΩ v x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c' m =>
    simp only [TensorProduct.smul_tmul', DΩ_tmul, smul_eq_mul, δ_mul, TensorProduct.add_tmul]
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]; abel

theorem DΩ_mem (v : σ) {ι : Type} (w : ι → F) {x : 𝕃 ⊗[k] F}
    (hx : x ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i)) :
    DΩ v x ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [DΩ_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hx' hx =>
    rw [DΩ_smul]; exact add_mem (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hx)

/-- An `Ω`-combination of the `δ_v ⊗ id`. -/
noncomputable def DcombΩ {ι : Type} [Fintype ι] (c : ι → 𝕃) (g : ι → σ) :
    𝕃 ⊗[k] F →+ 𝕃 ⊗[k] F where
  toFun x := ∑ j, c j • DΩ (g j) x
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

theorem DcombΩ_apply {ι : Type} [Fintype ι] (c : ι → 𝕃) (g : ι → σ) (x : 𝕃 ⊗[k] F) :
    DcombΩ c g x = ∑ j, c j • DΩ (g j) x := rfl

theorem DcombΩ_leibniz {ι : Type} [Fintype ι] (c : ι → 𝕃) (g : ι → σ) :
    IsLeibniz (DcombΩ (F := F) c g) := by
  intro x y
  simp only [DcombΩ_apply, DΩ_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

theorem DcombΩ_mem {ι ι' : Type} [Fintype ι] (c : ι → 𝕃) (g : ι → σ) (w : ι' → F)
    {x : 𝕃 ⊗[k] F} (hx : x ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i)) :
    DcombΩ c g x ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (DΩ_mem (g j) w hx)

end Deriv

section PencilΩ

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "𝓡" => MvPolynomial (ι ⊕ ι) k
local notation "𝕂" => K0 (ι ⊕ ι) k
local notation "𝕃" => AlgebraicClosure (K0 (ι ⊕ ι) k)

theorem span_ι₂_genW (w : ι → F) :
    Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F))) =
      Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i) := by
  rw [genW, span_ι₂_span, ← Set.range_comp]
  simp only [Function.comp_def, ι₂_tmul, map_one]

theorem exists_derivΩ (w : ι → F) (g h : ι → ι ⊕ ι) (hg : Function.Injective g)
    (hgh : ∀ i j, g i ≠ h j) {e : 𝕃 ⊗[k] F}
    (he : e ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i)) :
    ∃ D : 𝕃 ⊗[k] F →+ 𝕃 ⊗[k] F, IsLeibniz D ∧
      (∀ x ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i),
        D x ∈ Submodule.span 𝕃 (Set.range fun i => (1 : 𝕃) ⊗ₜ[k] w i)) ∧
      D (ι₂ (toGen (polyW w fun i => (MvPolynomial.X (g i) : 𝓡)))) = e ∧
      D (ι₂ (toGen (polyW w fun i => (MvPolynomial.X (h i) : 𝓡)))) = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕃).mp he
  refine ⟨DcombΩ c g, DcombΩ_leibniz c g, fun x hx => DcombΩ_mem c g w hx, ?_, ?_⟩
  · rw [DcombΩ_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [toGen_polyW, map_sum, map_sum]
    simp only [ι₂_tmul, DΩ_tmul, δ_algebraMap, dK_X, hg.eq_iff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [DcombΩ_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [toGen_polyW, map_sum, map_sum]
    simp [ι₂_tmul, DΩ_tmul, δ_algebraMap, dK_X, hgh]

/-- (O4a) A derivation sending `a ↦ e`, `b ↦ 0` and preserving `W_Ω`. -/
theorem exists_derivΩ_A (w : ι → F) {e : 𝕃 ⊗[k] F}
    (he : e ∈ Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F)))) :
    ∃ D : 𝕃 ⊗[k] F →+ 𝕃 ⊗[k] F, IsLeibniz D ∧
      (∀ x ∈ Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F))),
        D x ∈ Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F)))) ∧
      D (ι₂ (toGen (genA k w))) = e ∧ D (ι₂ (toGen (genB k w))) = 0 := by
  rw [span_ι₂_genW] at he ⊢
  exact exists_derivΩ w Sum.inl Sum.inr Sum.inl_injective (fun _ _ => Sum.inl_ne_inr) he

/-- (O4b) A derivation sending `a ↦ 0`, `b ↦ e` and preserving `W_Ω`. -/
theorem exists_derivΩ_B (w : ι → F) {e : 𝕃 ⊗[k] F}
    (he : e ∈ Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F)))) :
    ∃ D : 𝕃 ⊗[k] F →+ 𝕃 ⊗[k] F, IsLeibniz D ∧
      (∀ x ∈ Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F))),
        D x ∈ Submodule.span 𝕃 (ι₂ '' (genW k w : Set (𝕂 ⊗[k] F)))) ∧
      D (ι₂ (toGen (genA k w))) = 0 ∧ D (ι₂ (toGen (genB k w))) = e := by
  rw [span_ι₂_genW] at he ⊢
  obtain ⟨D, h1, h2, h3, h4⟩ :=
    exists_derivΩ w Sum.inr Sum.inl Sum.inr_injective (fun _ _ => Sum.inr_ne_inl) he
  exact ⟨D, h1, h2, h4, h3⟩

end PencilΩ

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.ι₂_smul
#print axioms Castelnuovo.Inverse.finrank_span_ι₂
#print axioms Castelnuovo.Inverse.span_ι₂_mul
#print axioms Castelnuovo.Inverse.span_ι₂_sup
#print axioms Castelnuovo.Inverse.span_ι₂_leftKer
#print axioms Castelnuovo.Inverse.exists_φΩ
#print axioms Castelnuovo.Inverse.exists_derivΩ_A
#print axioms Castelnuovo.Inverse.exists_derivΩ_B
