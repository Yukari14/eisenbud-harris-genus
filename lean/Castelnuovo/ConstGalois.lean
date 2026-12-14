import Castelnuovo.UPT
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The Galois action on a constant field extension

For a function field `K / k` with `k` exact, and the compositum `K' = K · k'` with a separable
algebraic `k' / k`, the multiplication map `K ⊗[k] k' → K'` is an isomorphism (linear
disjointness, `TauCeti.constantBasis`). Hence every `g ∈ Aut(k' / k)` acts on `K'` as `id ⊗ g`,
fixing `K`; when `k' / k` is Galois the common fixed points of these automorphisms are exactly `K`.
-/

namespace Castelnuovo.ConstGalois

open Module TauCeti
open scoped TensorProduct

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K']

variable (k k' K K') in
/-- The multiplication map `K ⊗[k] k' → K'`. -/
noncomputable def mulMap : K ⊗[k] k' →ₐ[K] K' :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K K') (IsScalarTower.toAlgHom k k' K')

theorem mulMap_tmul (a : K) (c : k') :
    mulMap k k' K K' (a ⊗ₜ c) = algebraMap K K' a * algebraMap k' K' c := by
  simp [mulMap]

variable [Algebra.IsSeparable k k']
variable (hex : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤)

include hex h in
theorem mulMap_bijective : Function.Bijective (mulMap k k' K K') := by
  let b := Basis.ofVectorSpace k k'
  let B1 := Algebra.TensorProduct.basis K b
  let B2 := constantBasis hex h b
  have hlin : (mulMap k k' K K').toLinearMap = (B1.equiv B2 (Equiv.refl _)).toLinearMap := by
    apply B1.ext
    intro i
    show mulMap k k' K K' (B1 i) = B1.equiv B2 (Equiv.refl _) (B1 i)
    rw [Basis.equiv_apply, Equiv.refl_apply]
    simp only [B1, B2, Algebra.TensorProduct.basis_apply, mulMap_tmul, map_one, one_mul,
      constantBasis_apply]
  have hfun : ⇑(mulMap k k' K K') = ⇑(B1.equiv B2 (Equiv.refl _)) := by
    funext z
    exact LinearMap.congr_fun hlin z
  rw [hfun]
  exact LinearEquiv.bijective _

/-- `K ⊗[k] k' ≃ K'`. -/
noncomputable def tensorEquiv : K ⊗[k] k' ≃ₐ[K] K' :=
  AlgEquiv.ofBijective (mulMap k k' K K') (mulMap_bijective hex h)

theorem tensorEquiv_tmul (a : K) (c : k') :
    tensorEquiv hex h (a ⊗ₜ c) = algebraMap K K' a * algebraMap k' K' c := by
  simp only [tensorEquiv, AlgEquiv.coe_ofBijective, mulMap_tmul]

theorem tensorEquiv_symm_algebraMap' (c : k') :
    (tensorEquiv hex h).symm (algebraMap k' K' c) = 1 ⊗ₜ c := by
  rw [AlgEquiv.symm_apply_eq, tensorEquiv_tmul, map_one, one_mul]

theorem tensorEquiv_symm_algebraMap (a : K) :
    (tensorEquiv hex h).symm (algebraMap K K' a) = a ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq, tensorEquiv_tmul, map_one, mul_one]

/-- `id ⊗ g` acting on `K' = K · k'`. -/
noncomputable def galAct (g : k' ≃ₐ[k] k') : K' ≃ₐ[K] K' :=
  (tensorEquiv hex h).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl g).trans (tensorEquiv hex h))

theorem galAct_algebraMap' (g : k' ≃ₐ[k] k') (c : k') :
    galAct hex h g (algebraMap k' K' c) = algebraMap k' K' (g c) := by
  simp only [galAct, AlgEquiv.trans_apply, tensorEquiv_symm_algebraMap',
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, tensorEquiv_tmul, map_one, one_mul]

theorem galAct_algebraMap (g : k' ≃ₐ[k] k') (a : K) :
    galAct hex h g (algebraMap K K' a) = algebraMap K K' a :=
  (galAct hex h g).commutes a

/-- **Galois descent**: an element of `K'` fixed by every `id ⊗ g` lies in `K`. -/
theorem exists_eq_of_fixed [IsGalois k k'] (x : K')
    (hx : ∀ g : k' ≃ₐ[k] k', galAct hex h g x = x) : ∃ y : K, algebraMap K K' y = x := by
  set s := (tensorEquiv hex h).symm x with hs
  have hfix : ∀ g : k' ≃ₐ[k] k',
      Algebra.TensorProduct.map (AlgHom.id K K) (g : k' →ₐ[k] k') s = s := by
    intro g
    have h1 := hx g
    simp only [galAct, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply] at h1
    rw [hs, ← AlgEquiv.eq_symm_apply] at *
    simpa using h1
  set t := Algebra.TensorProduct.comm k K k' s with ht
  have hcomm : ∀ g : k' ≃ₐ[k] k',
      Algebra.TensorProduct.map (g : k' →ₐ[k] k') (AlgHom.id k K) t = t := by
    intro g
    have key : ∀ z : K ⊗[k] k', Algebra.TensorProduct.map (g : k' →ₐ[k] k') (AlgHom.id k K)
        (Algebra.TensorProduct.comm k K k' z) = Algebra.TensorProduct.comm k K k'
          (Algebra.TensorProduct.map (AlgHom.id K K) (g : k' →ₐ[k] k') z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a c => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    rw [ht, key, hfix g]
  let u := Basis.ofVectorSpace k K
  let B := Algebra.TensorProduct.basis k' u
  have hrep : ∀ (g : k' ≃ₐ[k] k') (y : k' ⊗[k] K) (i),
      B.repr (Algebra.TensorProduct.map (g : k' →ₐ[k] k') (AlgHom.id k K) y) i =
        g (B.repr y i) := by
    intro g y i
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.coe_id, id_eq, B,
        Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul, map_mul, AlgEquiv.commutes]
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  have hcoef : ∀ i, B.repr t i ∈ Set.range (algebraMap k k') := by
    intro i
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro g
    rw [← hrep g t i, hcomm g]
  -- `t` lies in the image of `K`
  have hmem : t ∈ LinearMap.range
      (Algebra.TensorProduct.includeRight : K →ₐ[k] k' ⊗[k] K).toLinearMap := by
    rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun i _ => ?_
    obtain ⟨a, ha⟩ := hcoef i
    refine ⟨a • u i, ?_⟩
    simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.basis_apply, B, ← ha, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y, ?_⟩
  have hs' : s = y ⊗ₜ 1 := by
    have := congrArg (Algebra.TensorProduct.comm k K k').symm hy
    simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply] at this
    rw [ht, AlgEquiv.symm_apply_apply] at this
    rw [← this]
    simp
  rw [← (tensorEquiv hex h).apply_symm_apply x, ← hs, hs', tensorEquiv_tmul, map_one, mul_one]

end Castelnuovo.ConstGalois
