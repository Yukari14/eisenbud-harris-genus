import Castelnuovo.UniformSym
import Castelnuovo.Separation

/-!
# Symmetric points: the residue field of a closed point with `S_d` monodromy

Source: `linear_ranges.tex`, §1 ("Statements and notation", "Elementary facts used below").

A spanning set of `d` geometric points in `ℙ^r` is *symmetric* over `k` if it is a single closed
point whose normal closure acts as `S_d`. We record the closed point by its residue field `F`
(`[F : k] = d`) and the symmetry by `IsSymmetric k F`: every permutation of the `k`-embeddings
`F → k̄` is induced by an automorphism of `k̄`. The geometric points are the embeddings; the
value of a coordinate `u ∈ F` at the point `σ` is `σ u`.

Main results:
* `finrank_code`: the evaluation code of a `k`-subspace `U ⊆ F` (the vectors `(σ u)_σ`, spanned
  over `k̄`) has the same dimension as `U` ("after extension to a splitting field these are
  coordinatewise products").
* `code_mul`: the code of a product is the product of the codes.
* `separates_code`: uniform position: the code of `U` separates `dim U - 1` positions
  ("a subspace of `F` defined over `k` of dimension `b` has independent evaluations on any `b`
  embeddings").
* `finrank_mul_ge_of_symmetric`: the inequality `(cd)`, `dim UV ≥ min(d, dim U + dim V - 1)`.
* `adjoin_eq_top_of_symmetric`: `k(x) = F` for every `x ∉ k` ("the point stabilizer is maximal
  in `S_N`").
-/

namespace Castelnuovo.Sym

open Module

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- `F/k` is *symmetric*: every permutation of the `k`-embeddings of `F` into an algebraic
closure is induced by an automorphism of the algebraic closure. -/
def IsSymmetric : Prop :=
  ∀ π : Equiv.Perm (F →ₐ[k] AlgebraicClosure k),
    ∃ g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
      ∀ σ : F →ₐ[k] AlgebraicClosure k,
        (g : AlgebraicClosure k →ₐ[k] AlgebraicClosure k).comp σ = π σ

variable {k F}

variable (k) in
/-- The vector of values of `u ∈ F` at the geometric points. -/
def evalVec (u : F) : (F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k := fun σ => σ u

@[simp] theorem evalVec_apply (u : F) (σ : F →ₐ[k] AlgebraicClosure k) : evalVec k u σ = σ u := rfl

theorem evalVec_add (u v : F) : (evalVec k (u + v) : (F →ₐ[k] AlgebraicClosure k) → _) =
    evalVec k u + evalVec k v := by
  funext σ; simp

theorem evalVec_mul (u v : F) : (evalVec k (u * v) : (F →ₐ[k] AlgebraicClosure k) → _) =
    evalVec k u * evalVec k v := by
  funext σ; simp

theorem evalVec_smul (c : k) (u : F) : (evalVec k (c • u) : (F →ₐ[k] AlgebraicClosure k) → _) =
    c • evalVec k u := by
  funext σ; simp [map_smul]

/-- `evalVec` as a `k`-linear map. -/
noncomputable def evalLin : F →ₗ[k] ((F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k) where
  toFun := evalVec k
  map_add' := evalVec_add
  map_smul' := evalVec_smul

@[simp] theorem evalLin_apply (u : F) : (evalLin u : (F →ₐ[k] AlgebraicClosure k) → _) =
    evalVec k u := rfl

/-- The evaluation code of `U ⊆ F`: the span over `k̄` of the value vectors of its elements. -/
noncomputable def code (U : Submodule k F) :
    Submodule (AlgebraicClosure k) ((F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k) :=
  Submodule.span _ (evalVec k '' (U : Set F))

theorem evalVec_mem_code {U : Submodule k F} {u : F} (hu : u ∈ U) : evalVec k u ∈ code U :=
  Submodule.subset_span ⟨u, hu, rfl⟩

/-- The `k̄`-span of the values of a `k`-span is the `k̄`-span of the values. -/
theorem span_evalVec_span (S : Set F) :
    Submodule.span (AlgebraicClosure k)
        (evalVec k '' (Submodule.span k S : Set F) :
          Set ((F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k)) =
      Submodule.span (AlgebraicClosure k) (evalVec k '' S) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have h1 : evalLin u ∈ Submodule.map (evalLin (k := k) (F := F)) (Submodule.span k S) :=
      Submodule.mem_map_of_mem hu
    rw [Submodule.map_span] at h1
    have h2 := Submodule.span_le_restrictScalars k (AlgebraicClosure k)
      (evalLin (k := k) (F := F) '' S) h1
    simpa [Set.image] using h2
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem code_mul (U V : Submodule k F) : code (U * V) = code U * code V := by
  rw [code, code, code, Submodule.span_mul_span, Submodule.mul_eq_span_mul_set,
    span_evalVec_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨evalVec k u, ⟨u, hu, rfl⟩, evalVec k v, ⟨v, hv, rfl⟩, (evalVec_mul u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, evalVec_mul u v⟩

section Separable

variable [FiniteDimensional k F] [Algebra.IsSeparable k F]

theorem card_emb : Fintype.card (F →ₐ[k] AlgebraicClosure k) = finrank k F :=
  AlgHom.card k F (AlgebraicClosure k)

/-- The value vectors of a `k`-basis of `F` are linearly independent over `k̄` (the embeddings
matrix is invertible: its determinant squared is the discriminant). -/
theorem linearIndependent_evalVec_basis {ι : Type*} [Fintype ι]
    (B : Basis ι k F) : LinearIndependent (AlgebraicClosure k) (fun i => evalVec k (B i)) := by
  classical
  have hcard : Fintype.card ι = Fintype.card (F →ₐ[k] AlgebraicClosure k) := by
    rw [card_emb, finrank_eq_card_basis B]
  let e : ι ≃ (F →ₐ[k] AlgebraicClosure k) := Fintype.equivOfCardEq hcard
  have hdet : (Algebra.embeddingsMatrixReindex k (AlgebraicClosure k) B e).det ≠ 0 := by
    intro h0
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k (AlgebraicClosure k) B e
    rw [h0, zero_pow two_ne_zero, map_eq_zero_iff _ (algebraMap k _).injective] at h
    exact Algebra.discr_not_zero_of_basis k B h
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  -- row `i` is `evalVec k (B i) ∘ e`
  have hrow : ∀ i, (Algebra.embeddingsMatrixReindex k (AlgebraicClosure k) B e) i =
      fun j => evalVec k (B i) (e j) := by
    intro i; funext j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
  let φ : ((F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k) ≃ₗ[AlgebraicClosure k]
      (ι → AlgebraicClosure k) := LinearEquiv.funCongrLeft _ _ e
  have hφ : ∀ i, φ (evalVec k (B i)) = (Algebra.embeddingsMatrixReindex k
      (AlgebraicClosure k) B e) i := by
    intro i; rw [hrow]; funext j; simp [φ, LinearEquiv.funCongrLeft_apply]
  have : LinearIndependent (AlgebraicClosure k) (fun i => φ (evalVec k (B i))) := by
    convert hrows using 1
    funext i; rw [hφ]; rfl
  have h2 := LinearIndependent.map' this φ.symm.toLinearMap (by simp)
  convert h2 using 1
  funext i; simp

/-- `k`-linearly independent elements of `F` have `k̄`-linearly independent value vectors. -/
theorem linearIndependent_evalVec {ι : Type*} {v : ι → F} (hv : LinearIndependent k v) :
    LinearIndependent (AlgebraicClosure k) (fun i => evalVec k (v i)) := by
  classical
  let B := Module.finBasis k F
  -- the coordinates of `v` in `B`, mapped to `k̄`
  let c : ι → Fin (finrank k F) → k := fun i => B.repr (v i)
  have hc : LinearIndependent k c := by
    have h1 := hv.map' B.repr.toLinearMap (by simp)
    have h2 := h1.map' (Finsupp.linearEquivFunOnFinite k k _).toLinearMap (by simp)
    convert h2 using 1
    funext i; rfl
  have hcL : LinearIndependent (AlgebraicClosure k)
      (fun i => algebraMap k (AlgebraicClosure k) ∘ c i) :=
    linearIndependent_algebraMap_comp_iff.mpr hc
  -- the map `d ↦ ∑ d_j • evalVec k (B j)` is injective
  have hB := linearIndependent_evalVec_basis B
  let Φ := Fintype.linearCombination (AlgebraicClosure k) (fun j => evalVec k (B j))
  have hΦ : Function.Injective Φ := by
    intro d d' h
    have h0 : ∑ j, (d - d') j • evalVec k (B j) = 0 := by
      have : Φ (d - d') = 0 := by rw [map_sub, h, sub_self]
      simpa [Φ, Fintype.linearCombination_apply] using this
    have := Fintype.linearIndependent_iff.mp hB (d - d') h0
    funext j; exact sub_eq_zero.mp (this j)
  have hv' : ∀ i, Φ (algebraMap k (AlgebraicClosure k) ∘ c i) = evalVec k (v i) := by
    intro i
    conv_rhs => rw [← B.sum_repr (v i)]
    funext σ
    simp [Φ, Fintype.linearCombination_apply, c, Finset.sum_apply, map_sum,
      Algebra.smul_def, mul_comm]
  have h3 := hcL.map' Φ (LinearMap.ker_eq_bot.mpr hΦ)
  convert h3 using 1
  funext i; exact (hv' i).symm

/-- The code of `U` has the dimension of `U`. -/
theorem finrank_code (U : Submodule k F) : finrank (AlgebraicClosure k) (code U) = finrank k U := by
  classical
  let b := Module.finBasis k U
  have hspan : code U = Submodule.span (AlgebraicClosure k)
      (Set.range fun i => evalVec k ((b i : U) : F)) := by
    rw [code]
    have hU' : Submodule.span k (Set.range fun i => ((b i : U) : F)) = U := by
      rw [show (Set.range fun i => ((b i : U) : F)) = U.subtype '' Set.range b by
        rw [← Set.range_comp]; rfl]
      rw [← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [show (U : Set F) = (Submodule.span k (Set.range fun i => ((b i : U) : F)) : Set F) by
      rw [hU'], span_evalVec_span, ← Set.range_comp]
    rfl
  have hli : LinearIndependent (AlgebraicClosure k) (fun i => evalVec k ((b i : U) : F)) :=
    linearIndependent_evalVec (b.linearIndependent.map' U.subtype (by simp))
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- At a symmetric point the value vectors of a `k`-subspace form a symmetric set: every
permutation of the geometric points is realized by an automorphism of `k̄`. -/
theorem code_symm (hsym : IsSymmetric k F) (U : Submodule k F) :
    ∀ π : Equiv.Perm (F →ₐ[k] AlgebraicClosure k),
      ∃ g : AlgebraicClosure k ≃+* AlgebraicClosure k,
        ∀ e ∈ (evalVec k '' (U : Set F)), ∀ s, g (e s) = e (π s) := by
  intro π
  obtain ⟨g, hg⟩ := hsym π
  refine ⟨g.toRingEquiv, ?_⟩
  rintro _ ⟨u, -, rfl⟩ s
  have := congrArg (fun φ : F →ₐ[k] AlgebraicClosure k => φ u) (hg s)
  simpa using this

/-- **Uniform position at a symmetric point.** The code of a nonzero `k`-subspace `U` separates
any `dim U - 1` geometric points from any further one. -/
theorem separates_code (hsym : IsSymmetric k F) {U : Submodule k F} (hU : U ≠ ⊥) :
    Separates (code U) (finrank k U - 1) := by
  classical
  intro Z hZ p hp
  have hb : 0 < finrank k U := by
    rcases Nat.eq_zero_or_pos (finrank k U) with h | h
    · exact absurd (Submodule.finrank_eq_zero.mp h) hU
    · exact h
  have hbd : finrank k U ≤ (Finset.univ : Finset (F →ₐ[k] AlgebraicClosure k)).card := by
    rw [Finset.card_univ, card_emb]; exact Submodule.finrank_le U
  have hcard : (insert p Z).card ≤ finrank k U := by
    rw [Finset.card_insert_of_notMem hp]; omega
  obtain ⟨T, hpZT, -, hTb⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hcard hbd
  let res : code U →ₗ[AlgebraicClosure k] (T → AlgebraicClosure k) :=
    (LinearMap.pi fun t : T => LinearMap.proj (R := AlgebraicClosure k)
      (φ := fun _ : F →ₐ[k] AlgebraicClosure k => AlgebraicClosure k) (t : _)).comp
      (code U).subtype
  have hres : ∀ f t, res f t = (f : (F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k) t :=
    fun _ _ => rfl
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have h0 := Castelnuovo.up_inj (evalVec k '' (U : Set F)) (code_symm hsym U) T
      (by rw [← code, finrank_code, hTb]) f f.2
      (fun t ht => by have := congr_fun (LinearMap.mem_ker.mp hf) ⟨t, ht⟩; simpa [hres] using this)
    exact Subtype.ext h0
  have hdim : finrank (AlgebraicClosure k) (code U) =
      finrank (AlgebraicClosure k) (T → AlgebraicClosure k) := by
    rw [finrank_code, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTb]
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    (fun t => if (t : F →ₐ[k] AlgebraicClosure k) = p then 1 else 0)
  refine ⟨f, f.2, fun z hz => ?_, ?_⟩
  · have hzT : z ∈ T := hpZT (Finset.mem_insert_of_mem hz)
    have h1 := congr_fun hf ⟨z, hzT⟩
    rw [hres] at h1
    have hzp : z ≠ p := fun h => hp (h ▸ hz)
    rw [h1]; simp [hzp]
  · have hpT : p ∈ T := hpZT (Finset.mem_insert_self p Z)
    have h1 := congr_fun hf ⟨p, hpT⟩
    rw [hres] at h1
    rw [h1]; simp

/-- **The product inequality (cd)** at a symmetric point of degree `d = [F : k]`:
`dim UV ≥ min(d, dim U + dim V - 1)` for nonzero `k`-subspaces `U, V ⊆ F`. -/
theorem finrank_mul_ge_of_symmetric (hsym : IsSymmetric k F) {U V : Submodule k F}
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    min (finrank k F) (finrank k U + finrank k V - 1) ≤ finrank k (U * V) := by
  classical
  have h := finrank_mul_ge (separates_code hsym hU) (separates_code hsym hV)
  rw [← code_mul, finrank_code, card_emb] at h
  have hU0 : 0 < finrank k U := by
    rcases Nat.eq_zero_or_pos (finrank k U) with h0 | h0
    · exact absurd (Submodule.finrank_eq_zero.mp h0) hU
    · exact h0
  have hV0 : 0 < finrank k V := by
    rcases Nat.eq_zero_or_pos (finrank k V) with h0 | h0
    · exact absurd (Submodule.finrank_eq_zero.mp h0) hV
    · exact h0
  have : finrank k U - 1 + (finrank k V - 1) + 1 = finrank k U + finrank k V - 1 := by omega
  rwa [this] at h

/-- **A non-constant element of a symmetric field generates it**: `k(x) = F` for `x ∉ k`
(the point stabilizer of `S_d` is a maximal subgroup). -/
theorem adjoin_simple_eq_top (hsym : IsSymmetric k F) {x : F}
    (hx : x ∉ Set.range (algebraMap k F)) : IntermediateField.adjoin k {x} = ⊤ := by
  classical
  by_contra hE
  set E := IntermediateField.adjoin k {x} with hEdef
  -- two embeddings agreeing on `E`
  have hlt : Fintype.card (E →ₐ[k] AlgebraicClosure k) <
      Fintype.card (F →ₐ[k] AlgebraicClosure k) := by
    rw [AlgHom.card, AlgHom.card]
    have hle : finrank k E ≤ finrank k F := by
      rw [← IntermediateField.finrank_eq_finrank_subalgebra]
      exact Submodule.finrank_le (Subalgebra.toSubmodule E.toSubalgebra)
    have hne : finrank k E ≠ finrank k F := fun h =>
      hE (IntermediateField.eq_of_le_of_finrank_eq le_top
        (by rw [IntermediateField.finrank_top']; exact h))
    omega
  obtain ⟨σ1, σ2, h12, hres⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun σ : F →ₐ[k] AlgebraicClosure k => σ.comp (IsScalarTower.toAlgHom k E F)) hlt
  have hx12 : σ1 x = σ2 x := by
    have := congrArg (fun τ : E →ₐ[k] AlgebraicClosure k =>
      τ ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩) hres
    simpa using this
  -- an embedding moving `x`
  obtain ⟨σ3, h3⟩ : ∃ σ3 : F →ₐ[k] AlgebraicClosure k, σ3 x ≠ σ1 x := by
    by_contra hall
    push_neg at hall
    have hli : LinearIndependent k ![(1 : F), x] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · subst ht
        simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hst
        exact ⟨hst, rfl⟩
      · exfalso
        apply hx
        refine ⟨-(s / t), ?_⟩
        have h1 : t • x = -(s • (1 : F)) := eq_neg_of_add_eq_zero_right hst
        have h2 : x = t⁻¹ • -(s • (1 : F)) := by
          rw [← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [h2, Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    have hliK : LinearIndependent (AlgebraicClosure k) ![evalVec k (1 : F), evalVec k x] := by
      convert linearIndependent_evalVec hli using 1
      funext i; fin_cases i <;> rfl
    have hvec : evalVec k x = σ1 x • evalVec k (1 : F) := by
      funext σ; simp [hall σ]
    rw [LinearIndependent.pair_iff] at hliK
    have := hliK (σ1 x) (-1) (by rw [hvec]; simp)
    exact absurd this.2 (by simp)
  have h13 : σ1 ≠ σ3 := fun h => h3 (by rw [h])
  have h23 : σ2 ≠ σ3 := fun h => h3 (by rw [← h, hx12])
  obtain ⟨g, hg⟩ := hsym (Equiv.swap σ2 σ3)
  have hg1 := hg σ1
  have hg2 := hg σ2
  rw [Equiv.swap_apply_of_ne_of_ne h12 h13] at hg1
  rw [Equiv.swap_apply_left] at hg2
  have e1 := congrArg (fun φ : F →ₐ[k] AlgebraicClosure k => φ x) hg1
  have e2 := congrArg (fun φ : F →ₐ[k] AlgebraicClosure k => φ x) hg2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at e1 e2
  rw [← hx12, e1] at e2
  exact h3 e2.symm

end Separable

end Castelnuovo.Sym
