import Castelnuovo.Derivative
import Castelnuovo.PencilChoice

/-!
# The derivative step over `k`: the generic pencil and its specialization

Source: `linear_ranges.tex`, §4 ("The derivative step").

Let `F/k` be symmetric of characteristic `0`, `W ≤ F` with `1 ∈ W`, `dim W = r + 1` and
`2r + 1 ≤ [F : k]`. Over `K₀ = k(X_σ)`, `σ = Fin (r+1) ⊕ Fin (r+1)`, inside `A = K₀ ⊗_k F`, take
`W₀ = K₀ ⊗ W` (`genW`) and the generic pair `a = Σ X_{inl i} ⊗ w_i`, `b = Σ X_{inr i} ⊗ w_i`
(`genA`, `genB`, elements of `k[X_σ] ⊗ F` mapped to `A` by `toGen`).

* `finrank_spec_le`, `exists_poly_finrank_ge`: for a finite family in `k[X_σ] ⊗ F`, the rank of
  its specialization (`spec t`) at any `t : σ → k` is at most the generic rank, with equality
  off a hypersurface (a nonzero maximal minor).
* `dK`, `Dv`, `Dcomb`: the partial derivatives `∂/∂X_v` on `K₀` (from `k[X_σ] → K₀[ε]`), the
  derivations `∂ ⊗ id` of `A`, and their `K₀`-combinations; `exists_deriv` supplies the
  derivations required by `excess_descent`.
* `gen_pencil`: the generic pencil has maximal rank `2r + 1` (specialize at the point giving
  `(a, b) ↦ (1, x)` with `x` from `exists_pencil`).
* `exists_pencil_dichotomy`: if `a W₀² + b W₀²` fills `W₀³`, a specialization gives
  `W³ = span{a₀, b₀} W²` (`case_one`). Otherwise a functional vanishing on `a W₀² + b W₀²` but
  not on `W₀³` defines `S`; `excess_descent` and `codim_bound` give the two inequalities over
  `K₀`, and specializing a spanning family of `S` with polynomial coordinates (containing `a`)
  at a point off finitely many hypersurfaces transfers them to `k` (`case_two`).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.GenericPencil

open Module Castelnuovo.Sym
open scoped TensorProduct

/-- The field `k(X_σ)` of rational functions, as a type synonym of
`FractionRing (MvPolynomial σ k)` carrying cached instances (instance search through
`FractionRing` is slow). -/
def K0 (σ k : Type) [Field k] : Type := FractionRing (MvPolynomial σ k)

namespace K0

variable (σ k : Type) [Field k]

noncomputable instance instField : Field (K0 σ k) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial σ k)))

noncomputable instance instAlgebraPoly : Algebra (MvPolynomial σ k) (K0 σ k) :=
  inferInstanceAs (Algebra (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))

instance instIsFractionRing : IsFractionRing (MvPolynomial σ k) (K0 σ k) :=
  inferInstanceAs (IsFractionRing (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))

noncomputable instance instAlgebra : Algebra k (K0 σ k) :=
  inferInstanceAs (Algebra k (FractionRing (MvPolynomial σ k)))

instance instIsScalarTower : IsScalarTower k (MvPolynomial σ k) (K0 σ k) :=
  inferInstanceAs (IsScalarTower k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))

end K0

section Spec

variable {k F : Type} [Field k] [Field F] [Algebra k F] {σ : Type}

local notation "𝓡" => MvPolynomial σ k
local notation "𝕂" => K0 σ k

/-- The generic base change `R ⊗ F → K₀ ⊗ F`, `R = k[X_σ]`, `K₀ = Frac R`. -/
noncomputable def toGen : 𝓡 ⊗[k] F →ₐ[k] 𝕂 ⊗[k] F :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom k 𝓡 𝕂) (AlgHom.id k F)

/-- Specialization `R ⊗ F → F` at the point `t : σ → k`. -/
noncomputable def spec (t : σ → k) : 𝓡 ⊗[k] F →ₐ[k] F :=
  (Algebra.TensorProduct.lid k F).toAlgHom.comp
    (Algebra.TensorProduct.map (MvPolynomial.aeval t) (AlgHom.id k F))

theorem toGen_tmul (p : 𝓡) (m : F) :
    toGen (p ⊗ₜ[k] m) = (algebraMap 𝓡 𝕂 p) ⊗ₜ[k] m := by
  simp [toGen]

theorem spec_tmul (t : σ → k) (p : 𝓡) (m : F) :
    spec t (p ⊗ₜ[k] m) = MvPolynomial.eval t p • m := by
  simp [spec]

variable [FiniteDimensional k F]

/-- The coordinate matrix of a family in `R ⊗ F`. -/
noncomputable def coordMat {ι : Type} (f : ι → 𝓡 ⊗[k] F) :
    Matrix (Fin (finrank k F)) ι 𝓡 :=
  Matrix.of fun j i =>
    (Algebra.TensorProduct.basis 𝓡 (Module.finBasis k F)).repr (f i) j

theorem coord_toGen (x : 𝓡 ⊗[k] F) (j : Fin (finrank k F)) :
    (Algebra.TensorProduct.basis 𝕂 (Module.finBasis k F)).repr (toGen x) j =
      algebraMap 𝓡 𝕂 ((Algebra.TensorProduct.basis 𝓡 (Module.finBasis k F)).repr x j) := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [toGen_tmul, Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, Algebra.smul_def, map_mul]
    rw [Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply,
      ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem coord_spec (t : σ → k) (x : 𝓡 ⊗[k] F) (j : Fin (finrank k F)) :
    (Module.finBasis k F).repr (spec t x) j =
      MvPolynomial.eval t ((Algebra.TensorProduct.basis 𝓡 (Module.finBasis k F)).repr x j) := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [spec_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp [Finsupp.mapRange_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem col_gen {ι : Type} (f : ι → 𝓡 ⊗[k] F) (i : ι) :
    ((coordMat f).map (algebraMap 𝓡 𝕂)).col i =
      (Algebra.TensorProduct.basis 𝕂 (Module.finBasis k F)).equivFun (toGen (f i)) := by
  funext j
  simp [coordMat, Matrix.col_apply, Basis.equivFun_apply, coord_toGen]

theorem col_spec {ι : Type} (f : ι → 𝓡 ⊗[k] F) (t : σ → k) (i : ι) :
    ((coordMat f).map (MvPolynomial.eval t)).col i =
      (Module.finBasis k F).equivFun (spec t (f i)) := by
  funext j
  simp [coordMat, Matrix.col_apply, Basis.equivFun_apply, coord_spec]

theorem li_gen_iff {ι : Type} (f : ι → 𝓡 ⊗[k] F) :
    LinearIndependent 𝕂 (fun i => toGen (f i)) ↔
      LinearIndependent 𝕂 ((coordMat f).map (algebraMap 𝓡 𝕂)).col := by
  have h : ((coordMat f).map (algebraMap 𝓡 𝕂)).col =
      (Algebra.TensorProduct.basis 𝕂 (Module.finBasis k F)).equivFun.toLinearMap ∘
        fun i => toGen (f i) := by
    funext i
    exact col_gen f i
  rw [h, LinearMap.linearIndependent_iff _ (LinearEquiv.ker _)]

theorem li_spec_iff {ι : Type} (f : ι → 𝓡 ⊗[k] F) (t : σ → k) :
    LinearIndependent k (fun i => spec t (f i)) ↔
      LinearIndependent k ((coordMat f).map (MvPolynomial.eval t)).col := by
  have h : ((coordMat f).map (MvPolynomial.eval t)).col =
      (Module.finBasis k F).equivFun.toLinearMap ∘ fun i => spec t (f i) := by
    funext i
    exact col_spec f t i
  rw [h, LinearMap.linearIndependent_iff _ (LinearEquiv.ker _)]

/-- If a specialization of a family is independent, so is the generic family. -/
theorem li_gen_of_li_spec {m : ℕ} (f : Fin m → 𝓡 ⊗[k] F) (t : σ → k)
    (h : LinearIndependent k (fun i => spec t (f i))) :
    LinearIndependent 𝕂 (fun i => toGen (f i)) := by
  rw [li_spec_iff] at h
  rw [li_gen_iff]
  obtain ⟨rows, hr⟩ := exists_rows_det_ne_zero _ h
  set p := ((coordMat f).submatrix rows id).det with hp
  have hpt : MvPolynomial.eval t p =
      (((coordMat f).map (MvPolynomial.eval t)).submatrix rows id).det := by
    rw [hp, RingHom.map_det]; rfl
  have hp0 : p ≠ 0 := fun h0 => hr (by rw [← hpt, h0, map_zero])
  have hpK : algebraMap 𝓡 𝕂 p =
      (((coordMat f).map (algebraMap 𝓡 𝕂)).submatrix rows id).det := by
    rw [hp, RingHom.map_det]; rfl
  have hK : (((coordMat f).map (algebraMap 𝓡 𝕂)).submatrix rows id).det ≠ 0 := by
    rw [← hpK]
    exact (map_ne_zero_iff _ (IsFractionRing.injective 𝓡 𝕂)).mpr hp0
  have := linearIndependent_cols_of_minor _ rows id hK
  rwa [Function.comp_id] at this

/-- If the generic family is independent, its specializations are independent off a
hypersurface. -/
theorem exists_poly_li_spec {m : ℕ} (f : Fin m → 𝓡 ⊗[k] F)
    (h : LinearIndependent 𝕂 (fun i => toGen (f i))) :
    ∃ p : 𝓡, p ≠ 0 ∧ ∀ t : σ → k, MvPolynomial.eval t p ≠ 0 →
      LinearIndependent k (fun i => spec t (f i)) := by
  rw [li_gen_iff] at h
  obtain ⟨rows, hr⟩ := exists_rows_det_ne_zero _ h
  set p := ((coordMat f).submatrix rows id).det with hp
  have hpK : algebraMap 𝓡 𝕂 p =
      (((coordMat f).map (algebraMap 𝓡 𝕂)).submatrix rows id).det := by
    rw [hp, RingHom.map_det]; rfl
  refine ⟨p, fun h0 => hr (by rw [← hpK, h0, map_zero]), fun t ht => ?_⟩
  have hpt : MvPolynomial.eval t p =
      (((coordMat f).map (MvPolynomial.eval t)).submatrix rows id).det := by
    rw [hp, RingHom.map_det]; rfl
  rw [li_spec_iff]
  have := linearIndependent_cols_of_minor _ rows id (hpt ▸ ht)
  rwa [Function.comp_id] at this

/-- **Lower semicontinuity of rank.** The rank of a specialization is at most the generic rank. -/
theorem finrank_spec_le {ι : Type} [Finite ι] (f : ι → 𝓡 ⊗[k] F) (t : σ → k) :
    finrank k (Submodule.span k (Set.range fun i => spec t (f i))) ≤
      finrank 𝕂 (Submodule.span 𝕂 (Set.range fun i => toGen (f i))) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k (fun i => spec t (f i))
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hli' : LinearIndependent k (fun l => spec t (f (a (e l)))) := hli.comp e e.injective
  have hgen := li_gen_of_li_spec (fun l => f (a (e l))) t hli'
  have h1 : finrank k (Submodule.span k (Set.range fun i => spec t (f i))) = Fintype.card κ := by
    rw [← hspan, finrank_span_eq_card hli]
  have h2 : finrank 𝕂 (Submodule.span 𝕂 (Set.range fun l => toGen (f (a (e l))))) =
      Fintype.card κ := by
    rw [finrank_span_eq_card hgen, Fintype.card_fin]
  have h3 : Submodule.span 𝕂 (Set.range fun l => toGen (f (a (e l)))) ≤
      Submodule.span 𝕂 (Set.range fun i => toGen (f i)) :=
    Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨a (e l), rfl⟩)
  have h4 := Submodule.finrank_mono h3
  omega

/-- **Generic rank is attained off a hypersurface.** -/
theorem exists_poly_finrank_ge {ι : Type} [Finite ι] (f : ι → 𝓡 ⊗[k] F) :
    ∃ p : 𝓡, p ≠ 0 ∧ ∀ t : σ → k, MvPolynomial.eval t p ≠ 0 →
      finrank 𝕂 (Submodule.span 𝕂 (Set.range fun i => toGen (f i))) ≤
        finrank k (Submodule.span k (Set.range fun i => spec t (f i))) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' 𝕂 (fun i => toGen (f i))
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hli' : LinearIndependent 𝕂 (fun l => toGen (f (a (e l)))) := hli.comp e e.injective
  obtain ⟨p, hp0, hp⟩ := exists_poly_li_spec (fun l => f (a (e l))) hli'
  refine ⟨p, hp0, fun t ht => ?_⟩
  have hspec := hp t ht
  have h1 : finrank 𝕂 (Submodule.span 𝕂 (Set.range fun i => toGen (f i))) =
      Fintype.card κ := by
    rw [← hspan, finrank_span_eq_card hli]
  have h2 : finrank k (Submodule.span k (Set.range fun l => spec t (f (a (e l))))) =
      Fintype.card κ := by
    rw [finrank_span_eq_card hspec, Fintype.card_fin]
  have h3 : Submodule.span k (Set.range fun l => spec t (f (a (e l)))) ≤
      Submodule.span k (Set.range fun i => spec t (f i)) :=
    Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨a (e l), rfl⟩)
  have h4 := Submodule.finrank_mono h3
  omega

end Spec

/-- The span of all products of two families is the product of the spans. -/
theorem span_range_mul {K A : Type*} [Field K] [CommRing A] [Algebra K A] {ι κ : Type*}
    (u : ι → A) (v : κ → A) :
    Submodule.span K (Set.range fun p : ι × κ => u p.1 * v p.2) =
      Submodule.span K (Set.range u) * Submodule.span K (Set.range v) := by
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_mul, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨u i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩

/-! ## Partial derivatives on `K₀ = Frac k[X_σ]` and on `K₀ ⊗ F` -/

section Deriv

variable {k : Type} [Field k] {σ : Type} [DecidableEq σ]

local notation "𝓡" => MvPolynomial σ k
local notation "𝕂" => K0 σ k

/-- The `k`-algebra map `R → K₀[ε]`, `X_w ↦ X_w + [v = w] ε`. -/
noncomputable def dualEval (v : σ) : 𝓡 →ₐ[k] DualNumber 𝕂 :=
  MvPolynomial.aeval fun w => TrivSqZeroExt.inl (algebraMap 𝓡 𝕂 (MvPolynomial.X w)) +
    TrivSqZeroExt.inr (if v = w then (1 : 𝕂) else 0)

theorem fst_dualEval (v : σ) (p : 𝓡) : (dualEval v p).fst = algebraMap 𝓡 𝕂 p := by
  have h : (TrivSqZeroExt.fstHom k 𝕂 𝕂).comp (dualEval v) = IsScalarTower.toAlgHom k 𝓡 𝕂 := by
    apply MvPolynomial.algHom_ext
    intro w
    by_cases h : v = w <;> simp [dualEval, h]
  exact congrArg (fun φ : 𝓡 →ₐ[k] 𝕂 => φ p) h

theorem snd_dualEval_X (v w : σ) :
    (dualEval v (MvPolynomial.X w)).snd = if v = w then (1 : 𝕂) else 0 := by
  by_cases h : v = w <;> simp [dualEval, h]

theorem dualEval_units0 (v : σ) (y : nonZeroDivisors 𝓡) : IsUnit (dualEval v (y : 𝓡)) := by
  have h : IsUnit (dualEval v (y : 𝓡)).fst := by
    rw [fst_dualEval]; exact IsLocalization.map_units 𝕂 y
  exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h

theorem dualEval_units (v : σ) (y : nonZeroDivisors 𝓡) :
    IsUnit ((dualEval v).toRingHom (y : 𝓡)) := dualEval_units0 v y

/-- The extension of `dualEval v` to the fraction field. -/
noncomputable def dualLift (v : σ) : 𝕂 →+* DualNumber 𝕂 :=
  IsLocalization.lift (M := nonZeroDivisors 𝓡) (g := (dualEval v).toRingHom) (dualEval_units v)

theorem dualLift_algebraMap (v : σ) (p : 𝓡) : dualLift v (algebraMap 𝓡 𝕂 p) = dualEval v p :=
  IsLocalization.lift_eq _ p

theorem fst_dualLift (v : σ) (x : 𝕂) : (dualLift v x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k 𝕂 𝕂).toRingHom.comp (dualLift v) = RingHom.id 𝕂 := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors 𝓡) (RingHom.ext fun p => ?_)
    simp [dualLift_algebraMap, fst_dualEval]
  exact congrArg (fun φ : 𝕂 →+* 𝕂 => φ x) h

theorem dualLift_algebraMap_k (v : σ) (c : k) :
    dualLift v (algebraMap k 𝕂 c) = algebraMap k (DualNumber 𝕂) c := by
  rw [IsScalarTower.algebraMap_apply k 𝓡 𝕂, dualLift_algebraMap, AlgHom.commutes]

/-- The partial derivative `∂/∂X_v` on `K₀`. -/
noncomputable def dK (v : σ) : 𝕂 →ₗ[k] 𝕂 where
  toFun x := (dualLift v x).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' c x := by
    rw [Algebra.smul_def, map_mul, DualNumber.snd_mul]
    simp only [fst_dualLift, dualLift_algebraMap_k, TrivSqZeroExt.algebraMap_eq_inl',
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, zero_mul, add_zero, RingHom.id_apply,
      Algebra.smul_def]

theorem dK_apply (v : σ) (x : 𝕂) : dK v x = (dualLift v x).snd := rfl

theorem dK_mul (v : σ) (x y : 𝕂) : dK v (x * y) = x * dK v y + dK v x * y := by
  simp only [dK_apply, map_mul, DualNumber.snd_mul, fst_dualLift]

theorem dK_one (v : σ) : dK v (1 : 𝕂) = 0 := by
  simp only [dK_apply, map_one]; rfl

theorem dK_X (v w : σ) :
    dK v (algebraMap 𝓡 𝕂 (MvPolynomial.X w)) = if v = w then (1 : 𝕂) else 0 := by
  rw [dK_apply, dualLift_algebraMap, snd_dualEval_X]

variable {F : Type} [Field F] [Algebra k F]

/-- `∂/∂X_v ⊗ id` on `K₀ ⊗ F`. -/
noncomputable def Dv (v : σ) : 𝕂 ⊗[k] F →ₗ[k] 𝕂 ⊗[k] F := LinearMap.rTensor F (dK v)

theorem Dv_tmul (v : σ) (c : 𝕂) (m : F) : Dv v (c ⊗ₜ[k] m) = dK v c ⊗ₜ[k] m := rfl

theorem Dv_mul (v : σ) (x y : 𝕂 ⊗[k] F) : Dv v (x * y) = Dv v x * y + x * Dv v y := by
  induction x using TensorProduct.inductionOn with
  | tmul c m =>
    induction y using TensorProduct.inductionOn with
    | tmul c' m' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, Dv_tmul, dK_mul, TensorProduct.add_tmul]
      abel
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']; abel
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']; abel

theorem Dv_smul (v : σ) (c : 𝕂) (x : 𝕂 ⊗[k] F) : Dv v (c • x) = dK v c • x + c • Dv v x := by
  induction x using TensorProduct.inductionOn with
  | tmul c' m =>
    simp only [TensorProduct.smul_tmul', Dv_tmul, smul_eq_mul, dK_mul, TensorProduct.add_tmul]
    abel
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]; abel

theorem Dv_mem (v : σ) {ι : Type} (w : ι → F) {x : 𝕂 ⊗[k] F}
    (hx : x ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i)) :
    Dv v x ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Dv_tmul, dK_one, TensorProduct.zero_tmul]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hx' hx =>
    rw [Dv_smul]; exact add_mem (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hx)

/-- A `K₀`-combination of partial derivatives. -/
noncomputable def Dcomb {ι : Type} [Fintype ι] (c : ι → 𝕂) (g : ι → σ) :
    𝕂 ⊗[k] F →+ 𝕂 ⊗[k] F where
  toFun x := ∑ j, c j • Dv (g j) x
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

theorem Dcomb_apply {ι : Type} [Fintype ι] (c : ι → 𝕂) (g : ι → σ) (x : 𝕂 ⊗[k] F) :
    Dcomb c g x = ∑ j, c j • Dv (g j) x := rfl

theorem Dcomb_leibniz {ι : Type} [Fintype ι] (c : ι → 𝕂) (g : ι → σ) :
    IsLeibniz (Dcomb (F := F) c g) := by
  intro x y
  simp only [Dcomb_apply, Dv_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

theorem Dcomb_mem {ι ι' : Type} [Fintype ι] (c : ι → 𝕂) (g : ι → σ) (w : ι' → F)
    {x : 𝕂 ⊗[k] F} (hx : x ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i)) :
    Dcomb c g x ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Dv_mem (g j) w hx)

end Deriv

/-! ## Elements with coordinates in a fixed family -/

/-- The family of all products `f i * g j`. -/
def fprod {α β γ : Type*} [Mul γ] (f : α → γ) (g : β → γ) (p : α × β) : γ := f p.1 * g p.2

section PolyW

variable {k F : Type} [Field k] [Field F] [Algebra k F] {σ ι : Type} [Fintype ι]

local notation "𝓡" => MvPolynomial σ k
local notation "𝕂" => K0 σ k

/-- `Σ_i c_i ⊗ w_i ∈ R ⊗ F`. -/
noncomputable def polyW (w : ι → F) (c : ι → 𝓡) : 𝓡 ⊗[k] F := ∑ i, c i ⊗ₜ[k] w i

theorem toGen_polyW (w : ι → F) (c : ι → 𝓡) :
    toGen (polyW w c) = ∑ i, algebraMap 𝓡 𝕂 (c i) ⊗ₜ[k] w i := by
  simp only [polyW, map_sum, toGen_tmul]

theorem toGen_polyW' (w : ι → F) (c : ι → 𝓡) :
    toGen (polyW w c) = ∑ i, algebraMap 𝓡 𝕂 (c i) • ((1 : 𝕂) ⊗ₜ[k] w i) := by
  simp only [toGen_polyW, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem spec_polyW (t : σ → k) (w : ι → F) (c : ι → 𝓡) :
    spec t (polyW w c) = ∑ i, MvPolynomial.eval t (c i) • w i := by
  simp only [polyW, map_sum, spec_tmul]

theorem toGen_polyW_mem (w : ι → F) (c : ι → 𝓡) :
    toGen (polyW w c) ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i) := by
  rw [toGen_polyW']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem spec_polyW_mem (t : σ → k) {W : Submodule k F} {w : ι → F} (hw : ∀ i, w i ∈ W)
    (c : ι → 𝓡) : spec t (polyW w c) ∈ W := by
  rw [spec_polyW]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hw i)

theorem toGen_one_tmul (m : F) : toGen ((1 : 𝓡) ⊗ₜ[k] m) = (1 : 𝕂) ⊗ₜ[k] m := by
  rw [toGen_tmul, map_one]

theorem spec_one_tmul (t : σ → k) (m : F) : spec t ((1 : 𝓡) ⊗ₜ[k] m) = m := by
  rw [spec_tmul, map_one, one_smul]

/-- Clearing denominators: a nonzero multiple of an element of `K₀ ⊗ span(w)` has polynomial
coordinates. -/
theorem exists_num {w : ι → F} {e : 𝕂 ⊗[k] F}
    (he : e ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i)) :
    ∃ c : ι → 𝓡, ∃ d : 𝕂, d ≠ 0 ∧ toGen (polyW w c) = d • e := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).mp he
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝓡) c
  choose c' hc' using hb
  refine ⟨c', algebraMap 𝓡 𝕂 b,
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property, ?_⟩
  rw [toGen_polyW', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc' i, smul_smul, Algebra.smul_def (b : 𝓡) (c i)]

theorem span_smul_range {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι' : Type*}
    (d : ι' → K) (hd : ∀ i, d i ≠ 0) (v : ι' → V) :
    Submodule.span K (Set.range fun i => d i • v i) = Submodule.span K (Set.range v) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : v i = (d i)⁻¹ • (d i • v i) := by rw [smul_smul, inv_mul_cancel₀ (hd i), one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span_basis_eq' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} {n : ℕ} (b : Basis (Fin n) K S) :
    Submodule.span K (Set.range fun j => (b j : V)) = S := by
  rw [show (Set.range fun j => (b j : V)) = S.subtype '' Set.range b by
    rw [← Set.range_comp]; rfl]
  rw [← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Every `K₀`-subspace of `K₀ ⊗ span(w)` is spanned by elements with polynomial coordinates. -/
theorem exists_polyW_span [FiniteDimensional k F] {w : ι → F} (S : Submodule 𝕂 (𝕂 ⊗[k] F))
    (hS : S ≤ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i)) :
    ∃ (m : ℕ) (c : Fin m → ι → 𝓡),
      Submodule.span 𝕂 (Set.range fun l => toGen (polyW w (c l))) = S := by
  let sb := Module.finBasis 𝕂 S
  choose c d hd hcd using fun l => exists_num (hS (sb l).property)
  refine ⟨_, c, ?_⟩
  rw [show (fun l => toGen (polyW w (c l))) = fun l => d l • ((sb l : S) : 𝕂 ⊗[k] F) from
    funext hcd, span_smul_range d hd]
  exact span_basis_eq' sb

theorem span_toGen_fprod {ι₁ ι₂ : Type} (f : ι₁ → 𝓡 ⊗[k] F) (g : ι₂ → 𝓡 ⊗[k] F) :
    Submodule.span 𝕂 (Set.range fun p => toGen (fprod f g p)) =
      Submodule.span 𝕂 (Set.range fun i => toGen (f i)) *
        Submodule.span 𝕂 (Set.range fun j => toGen (g j)) := by
  simp only [fprod, map_mul]
  exact span_range_mul (K := 𝕂) (fun i => toGen (f i)) (fun j => toGen (g j))

theorem span_spec_fprod (t : σ → k) {ι₁ ι₂ : Type} (f : ι₁ → 𝓡 ⊗[k] F) (g : ι₂ → 𝓡 ⊗[k] F) :
    Submodule.span k (Set.range fun p => spec t (fprod f g p)) =
      Submodule.span k (Set.range fun i => spec t (f i)) *
        Submodule.span k (Set.range fun j => spec t (g j)) := by
  simp only [fprod, map_mul]
  exact span_range_mul (K := k) (fun i => spec t (f i)) (fun j => spec t (g j))

variable [FiniteDimensional k F]

theorem exists_poly_spec_ne_zero (x : 𝓡 ⊗[k] F) (hx : toGen x ≠ 0) :
    ∃ p : 𝓡, p ≠ 0 ∧ ∀ t : σ → k, MvPolynomial.eval t p ≠ 0 → spec t x ≠ 0 := by
  have h : LinearIndependent 𝕂 (fun _ : Fin 1 => toGen x) := linearIndependent_unique_iff.mpr hx
  obtain ⟨p, hp0, hp⟩ := exists_poly_li_spec (fun _ : Fin 1 => x) h
  exact ⟨p, hp0, fun t ht => linearIndependent_unique_iff.mp (hp t ht)⟩

theorem toGen_ne_zero_of_spec (x : 𝓡 ⊗[k] F) (t : σ → k) (h : spec t x ≠ 0) : toGen x ≠ 0 :=
  linearIndependent_unique_iff.mp
    (li_gen_of_li_spec (fun _ : Fin 1 => x) t (linearIndependent_unique_iff.mpr h))

end PolyW

theorem range_fin_two {α β : Type*} (f : α → β) (x y : α) :
    Set.range (fun i : Fin 2 => f (![x, y] i)) = {f x, f y} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem span_pair_mul_le_range_pencil {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (a b : A) (V : Submodule K A) :
    Submodule.span K {a, b} * V ≤ LinearMap.range (pencil a b V) := by
  rw [Submodule.mul_le]
  intro m hm n hn
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hm
  rw [mem_range_pencil]
  exact ⟨c • n, V.smul_mem c hn, d • n, V.smul_mem d hn, by
    simp only [add_mul, smul_mul_assoc, mul_smul_comm]⟩

/-! ## The generic pencil -/

section Pencil

variable {k F : Type} [Field k] [Field F] [Algebra k F] {ι : Type} [Fintype ι]

local notation "𝓡" => MvPolynomial (ι ⊕ ι) k
local notation "𝕂" => K0 (ι ⊕ ι) k

/-- The derivations needed in the derivative step. -/
theorem exists_deriv (w : ι → F) (g h : ι → ι ⊕ ι) (hg : Function.Injective g)
    (hgh : ∀ i j, g i ≠ h j) {e : 𝕂 ⊗[k] F}
    (he : e ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i)) :
    ∃ D : 𝕂 ⊗[k] F →+ 𝕂 ⊗[k] F, IsLeibniz D ∧
      (∀ x ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i),
        D x ∈ Submodule.span 𝕂 (Set.range fun i => (1 : 𝕂) ⊗ₜ[k] w i)) ∧
      D (toGen (polyW w fun i => (MvPolynomial.X (g i) : 𝓡))) = e ∧
      D (toGen (polyW w fun i => (MvPolynomial.X (h i) : 𝓡))) = 0 := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).mp he
  refine ⟨Dcomb c g, Dcomb_leibniz c g, fun x hx => Dcomb_mem c g w hx, ?_, ?_⟩
  · rw [Dcomb_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [toGen_polyW, map_sum]
    simp only [Dv_tmul, dK_X, hg.eq_iff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hij)), TensorProduct.zero_tmul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [Dcomb_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [toGen_polyW, map_sum]
    simp [Dv_tmul, dK_X, hgh]

end Pencil

/-! ## The dichotomy -/

section Main

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k) in
/-- The generic element `a = Σ_i X_{inl i} ⊗ w_i`. -/
noncomputable def genA {ι : Type} [Fintype ι] (w : ι → F) : MvPolynomial (ι ⊕ ι) k ⊗[k] F :=
  polyW w fun i => MvPolynomial.X (Sum.inl i)

variable (k) in
/-- The generic element `b = Σ_i X_{inr i} ⊗ w_i`. -/
noncomputable def genB {ι : Type} [Fintype ι] (w : ι → F) : MvPolynomial (ι ⊕ ι) k ⊗[k] F :=
  polyW w fun i => MvPolynomial.X (Sum.inr i)

variable (k) in
/-- `W₀ = K₀ ⊗ W`, spanned by the `1 ⊗ w_i`. -/
noncomputable def genW {ι : Type} (w : ι → F) :
    Submodule (K0 (ι ⊕ ι) k) (K0 (ι ⊕ ι) k ⊗[k] F) :=
  Submodule.span _ (Set.range fun i => (1 : K0 (ι ⊕ ι) k) ⊗ₜ[k] w i)

variable (k) in
/-- The family `1 ⊗ w_i` in `R ⊗ F`. -/
noncomputable def wfam {ι : Type} (w : ι → F) (i : ι) : MvPolynomial (ι ⊕ ι) k ⊗[k] F :=
  (1 : MvPolynomial (ι ⊕ ι) k) ⊗ₜ[k] w i

theorem span_toGen_wfam {ι : Type} (w : ι → F) :
    Submodule.span (K0 (ι ⊕ ι) k) (Set.range fun i => toGen (wfam k w i)) = genW k w := by
  simp only [wfam, toGen_one_tmul, genW]

theorem span_spec_wfam {ι : Type} (w : ι → F) (t : ι ⊕ ι → k) :
    Submodule.span k (Set.range fun i => spec t (wfam k w i)) =
      Submodule.span k (Set.range w) := by
  simp only [wfam, spec_one_tmul]

/-- **The generic pencil has maximal rank** `2r + 1`, and `a ≠ 0`. -/
theorem gen_pencil [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r : ℕ} (hW : finrank k W = r + 1)
    (hN : 2 * r + 1 ≤ finrank k F) (w : Fin (r + 1) → F)
    (hspanW : Submodule.span k (Set.range w) = W) :
    toGen (genA k w) ≠ 0 ∧ 2 * r + 1 ≤ finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      (LinearMap.range (pencil (toGen (genA k w)) (toGen (genB k w)) (genW k w))) := by
  classical
  obtain ⟨x, hxW, hx⟩ := exists_pencil hsym W h1 hW hN
  have h1' : (1 : F) ∈ Submodule.span k (Set.range w) := hspanW ▸ h1
  have hx' : x ∈ Submodule.span k (Set.range w) := hspanW ▸ hxW
  obtain ⟨c1, hc1⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp h1'
  obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
  have ha : spec (Sum.elim c1 cx) (genA k w) = 1 := by
    simp only [genA, spec_polyW, MvPolynomial.eval_X, Sum.elim_inl]; exact hc1
  have hb : spec (Sum.elim c1 cx) (genB k w) = x := by
    simp only [genB, spec_polyW, MvPolynomial.eval_X, Sum.elim_inr]; exact hcx
  refine ⟨toGen_ne_zero_of_spec _ _ (by rw [ha]; exact one_ne_zero), ?_⟩
  have hle := finrank_spec_le (fprod ![genA k w, genB k w] (wfam k w)) (Sum.elim c1 cx)
  rw [span_spec_fprod, span_toGen_fprod, range_fin_two, range_fin_two, ha, hb,
    span_spec_wfam, span_toGen_wfam, hspanW] at hle
  have h2 : addMulLeft W x ≤ Submodule.span k {1, x} * W :=
    addMulLeft_le_mul (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h3 := Submodule.finrank_mono h2
  have h4 := Submodule.finrank_mono
    (span_pair_mul_le_range_pencil (toGen (genA k w)) (toGen (genB k w)) (genW k w))
  omega

/-- The first case: the generic `a W₀² + b W₀²` fills `W₀³`; specialize. -/
theorem case_one [CharZero k] [FiniteDimensional k F] (W : Submodule k F) {r : ℕ}
    (w : Fin (r + 1) → F) (hwW : ∀ i, w i ∈ W) (hspanW : Submodule.span k (Set.range w) = W)
    (hcase : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
        ↥(Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) {toGen (genA k w), toGen (genB k w)} *
          (genW k w * genW k w)) =
      finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w * (genW k w * genW k w))) :
    ∃ a ∈ W, ∃ b ∈ W, W * (W * W) = Submodule.span k {a, b} * (W * W) := by
  classical
  obtain ⟨p, hp0, hp⟩ :=
    exists_poly_finrank_ge (fprod ![genA k w, genB k w] (fprod (wfam k w) (wfam k w)))
  obtain ⟨t, ht⟩ := exists_eval_ne_zero hp0
  have e1 := hp t ht
  have e2 := finrank_spec_le (fprod (wfam k w) (fprod (wfam k w) (wfam k w))) t
  rw [span_toGen_fprod, span_spec_fprod, range_fin_two, range_fin_two, span_toGen_fprod,
    span_spec_fprod, span_toGen_wfam, span_spec_wfam, hspanW] at e1
  rw [span_toGen_fprod, span_spec_fprod, span_toGen_fprod, span_spec_fprod, span_toGen_wfam,
    span_spec_wfam, hspanW] at e2
  refine ⟨spec t (genA k w), spec_polyW_mem t hwW _, spec t (genB k w), spec_polyW_mem t hwW _, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine mul_le_mul' ?_ le_rfl
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨spec_polyW_mem t hwW _, spec_polyW_mem t hwW _⟩
  · omega

/-- The second case: specialize the generic subspace `S`. -/
theorem case_two [CharZero k] [FiniteDimensional k F] (W : Submodule k F) {r : ℕ}
    (hW : finrank k W = r + 1)
    (w : Fin (r + 1) → F) (hwW : ∀ i, w i ∈ W) (hspanW : Submodule.span k (Set.range w) = W)
    (S : Submodule (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k ⊗[k] F))
    (hSW₀ : S ≤ genW k w) (haS : toGen (genA k w) ∈ S) (hSne : S ≠ genW k w)
    (ha0 : toGen (genA k w) ≠ 0)
    (hcod : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(S * genW k w) +
        finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w) ≤
      finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w * genW k w) +
        finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥S)
    (hex : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(S * S) + (2 * r + 1) + 1 ≤
      finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(S * genW k w) +
        2 * finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥S) :
    ∃ a ∈ W, a ≠ 0 ∧ ∃ S : Submodule k F, S ≤ W ∧ a ∈ S ∧ S ≠ W ∧
      finrank k ↥(S * W) + finrank k W ≤ finrank k ↥(W * W) + finrank k S ∧
      finrank k ↥(S * S) + 2 * finrank k W ≤ finrank k ↥(S * W) + 2 * finrank k S := by
  classical
  obtain ⟨m, c, hcS⟩ := exists_polyW_span S hSW₀
  set sf : Fin (m + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⊗[k] F :=
    fun l => polyW w ((Fin.cons (fun i => MvPolynomial.X (Sum.inl i)) c :
      Fin (m + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) l)
  have gS : Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      (Set.range fun l => toGen (sf l)) = S := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      cases l using Fin.cases with
      | zero => exact haS
      | succ l =>
        rw [SetLike.mem_coe, ← hcS]
        exact Submodule.subset_span ⟨l, rfl⟩
    · rw [← hcS]
      exact Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨l.succ, rfl⟩)
  -- the polynomials to avoid
  obtain ⟨pS, hpS0, hpS⟩ := exists_poly_finrank_ge sf
  obtain ⟨pSW, hpSW0, hpSW⟩ := exists_poly_finrank_ge (fprod sf (wfam k w))
  obtain ⟨pW2, hpW20, hpW2⟩ := exists_poly_finrank_ge (fprod (wfam k w) (wfam k w))
  obtain ⟨pa, hpa0, hpa⟩ := exists_poly_spec_ne_zero (genA k w) ha0
  obtain ⟨t, ht⟩ :=
    exists_eval_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpS0 hpSW0) hpW20) hpa0)
  rw [map_mul, map_mul, map_mul] at ht
  have ht4 := right_ne_zero_of_mul ht
  have ht' := left_ne_zero_of_mul ht
  have ht3 := right_ne_zero_of_mul ht'
  have ht'' := left_ne_zero_of_mul ht'
  have ht2 := right_ne_zero_of_mul ht''
  have ht1 := left_ne_zero_of_mul ht''
  -- rank comparisons at `t`
  have i1 := hpS t ht1
  have i2 := hpSW t ht2
  have i3 := hpW2 t ht3
  have i4 := finrank_spec_le sf t
  have i5 := finrank_spec_le (fprod sf (wfam k w)) t
  have i6 := finrank_spec_le (fprod sf sf) t
  rw [gS] at i1 i4
  rw [span_toGen_fprod, span_spec_fprod, gS, span_toGen_wfam, span_spec_wfam, hspanW] at i2
  rw [span_toGen_fprod, span_spec_fprod, gS, span_toGen_wfam, span_spec_wfam, hspanW] at i5
  rw [span_toGen_fprod, span_spec_fprod, span_toGen_wfam, span_spec_wfam, hspanW] at i3
  rw [span_toGen_fprod, span_spec_fprod, gS] at i6
  have i8 : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w) ≤ r + 1 := by
    have := finrank_range_le_card (R := K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      (fun i => (1 : K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ⊗ₜ[k] w i)
    rw [Fintype.card_fin] at this
    exact this
  have i9 : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥S <
      finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hSW₀ hSne)
  have i7 := finrank_spec_le (wfam k w) t
  rw [span_toGen_wfam, span_spec_wfam, hspanW] at i7
  refine ⟨spec t (genA k w), spec_polyW_mem t hwW _, hpa t ht4,
    Submodule.span k (Set.range fun l => spec t (sf l)), ?_, Submodule.subset_span ⟨0, rfl⟩,
    ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact spec_polyW_mem t hwW _
  · intro hEq
    rw [hEq] at i4
    omega
  · omega
  · omega

/-- **The derivative step over `k`** (`linear_ranges.tex`, §4). For a symmetric `F/k` in
characteristic `0` and `1 ∈ W`, `dim W = r + 1`, `2r + 1 ≤ [F : k]`: either a pencil
`span{a, b}` already gives `W³ = span{a, b} W²`, or there are `a ≠ 0` and `S ⊊ W` containing
`a` with `dim SW + dim W ≤ dim W² + dim S` and `dim S² + 2 dim W ≤ dim SW + 2 dim S`. -/
theorem exists_pencil_dichotomy [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r : ℕ} (hW : finrank k W = r + 1)
    (hN : 2 * r + 1 ≤ finrank k F) :
    (∃ a ∈ W, ∃ b ∈ W, W * (W * W) = Submodule.span k {a, b} * (W * W)) ∨
    (∃ a ∈ W, a ≠ 0 ∧ ∃ S : Submodule k F, S ≤ W ∧ a ∈ S ∧ S ≠ W ∧
      finrank k ↥(S * W) + finrank k W ≤ finrank k ↥(W * W) + finrank k S ∧
      finrank k ↥(S * S) + 2 * finrank k W ≤ finrank k ↥(S * W) + 2 * finrank k S) := by
  classical
  let wb : Basis (Fin (r + 1)) k W := Module.finBasisOfFinrankEq k W hW
  let w : Fin (r + 1) → F := fun i => (wb i : F)
  have hwW : ∀ i, w i ∈ W := fun i => (wb i).property
  have hspanW : Submodule.span k (Set.range w) = W := span_basis_eq wb
  obtain ⟨ha0, hpen⟩ := gen_pencil hsym W h1 hW hN w hspanW
  have haW : toGen (genA k w) ∈ genW k w := toGen_polyW_mem w _
  have hbW : toGen (genB k w) ∈ genW k w := toGen_polyW_mem w _
  have hPW : Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      {toGen (genA k w), toGen (genB k w)} ≤ genW k w := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨haW, hbW⟩
  have hUle : Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      {toGen (genA k w), toGen (genB k w)} * (genW k w * genW k w) ≤
      genW k w * (genW k w * genW k w) := mul_le_mul' hPW le_rfl
  by_cases hcase : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      ↥(Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) {toGen (genA k w), toGen (genB k w)} *
        (genW k w * genW k w)) =
      finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w * (genW k w * genW k w))
  · exact Or.inl (case_one W w hwW hspanW hcase)
  · right
    have hlt := lt_of_le_of_ne hUle (fun h => hcase (by rw [h]))
    obtain ⟨v, hv, hvU⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨φ, hφv, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvU inferInstance
    have hφ0 : ∀ y ∈ Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
        {toGen (genA k w), toGen (genB k w)} * (genW k w * genW k w), φ y = 0 := by
      intro y hy
      have : φ y ∈ (Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
          {toGen (genA k w), toGen (genB k w)} * (genW k w * genW k w)).map φ := ⟨y, hy, rfl⟩
      rw [hφU, Submodule.mem_bot] at this
      exact this
    let S := leftKer (genW k w) (genW k w * genW k w) φ
    have hSdef : ∀ u, u ∈ S ↔ u ∈ genW k w ∧ ∀ z ∈ genW k w * genW k w, φ (u * z) = 0 :=
      fun u => Iff.rfl
    have haS : toGen (genA k w) ∈ S := ⟨haW, fun z hz =>
      hφ0 _ (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert _ _)) hz)⟩
    have hbS : toGen (genB k w) ∈ S := ⟨hbW, fun z hz =>
      hφ0 _ (Submodule.mul_mem_mul
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hz)⟩
    have hSne : S ≠ genW k w := by
      intro hEq
      apply hφv
      refine phi_vanish (S := S) (W := genW k w) (fun u hu z hz => ((hSdef u).1 hu).2 z hz) ?_
      rw [hEq]
      exact hv
    have hDa : ∀ e ∈ genW k w, ∃ D : _ →+ _, IsLeibniz D ∧
        (∀ x ∈ genW k w, D x ∈ genW k w) ∧ D (toGen (genA k w)) = e ∧
          D (toGen (genB k w)) = 0 :=
      fun e he => exists_deriv w Sum.inl Sum.inr Sum.inl_injective
        (fun i j => Sum.inl_ne_inr) he
    have hDb : ∀ e ∈ genW k w, ∃ D : _ →+ _, IsLeibniz D ∧
        (∀ x ∈ genW k w, D x ∈ genW k w) ∧ D (toGen (genA k w)) = 0 ∧
          D (toGen (genB k w)) = e := by
      intro e he
      obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_deriv w Sum.inr Sum.inl Sum.inr_injective
        (fun i j => Sum.inr_ne_inl) he
      exact ⟨D, hD1, hD2, hD4, hD3⟩
    have hex := excess_descent hSdef haS hbS ha0 hDa hDb
    have hcod := codim_bound hSdef
    exact case_two W hW w hwW hspanW S (leftKer_le _ _ _) haS hSne ha0 hcod (by omega)

end Main

end Castelnuovo.GenericPencil
