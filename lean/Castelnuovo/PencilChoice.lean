import Castelnuovo.Symmetric
import Castelnuovo.Pencil

/-!
# Choosing a pencil

Source: `linear_ranges.tex`, §3 ("Choosing a pencil"): for general `a, b ∈ W`,
`dim(aW + bW) = 2n + 1`. We take `a = 1` (`1 ∈ W`).

Over `k̄`, uniform position gives `β` in the code of `W` vanishing at `n` geometric points and
nowhere else; then `codeW ∩ β·codeW` is spanned by `β` and `dim(codeW + β·codeW) ≥ 2n + 1`.
"This is a rank-open condition defined over the infinite field `k`": in `k`-coordinates the
vectors `w_j, x·w_j` (`x = Σ c_i w_i`) form a matrix whose entries are polynomials in `c` with
coefficients in `k`; a maximal minor that is nonzero at the `k̄`-point of `β` is a nonzero
polynomial, hence nonzero at some point of `k^{n+1}`.
-/

namespace Castelnuovo.Sym

open Module

section MatrixLemmas

variable {K : Type*} [Field K]

/-- A matrix with independent columns has a nonzero maximal minor. -/
theorem exists_rows_det_ne_zero {N m : ℕ} (A : Matrix (Fin N) (Fin m) K)
    (hA : LinearIndependent K A.col) :
    ∃ r : Fin m → Fin N, (A.submatrix r id).det ≠ 0 := by
  classical
  have hrank : A.rank = m := by
    rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hA, Fintype.card_fin]
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (K := K) A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, Matrix.finrank_span_range_row, hrank] at h1
    exact h1.symm
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent K (A.submatrix (a ∘ e) id).row := by
    have := hli.comp e e.injective
    convert this using 1
    funext j; funext i; rfl
  have hunit := Matrix.linearIndependent_row_iff_isUnit.mp hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- A nonzero minor makes the corresponding columns independent. -/
theorem linearIndependent_cols_of_minor {N m : ℕ} {ι' : Type*} (A : Matrix (Fin N) ι' K)
    (r : Fin m → Fin N) (s : Fin m → ι') (h : (A.submatrix r s).det ≠ 0) :
    LinearIndependent K (A.col ∘ s) := by
  have h1 := Matrix.linearIndependent_cols_of_det_ne_zero h
  refine LinearIndependent.of_comp (LinearMap.funLeft K K r) ?_
  convert h1 using 1
  funext j; funext i; rfl

/-- Over an infinite field a nonzero polynomial is nonzero at some point. -/
theorem exists_eval_ne_zero {k : Type*} [Field k] [Infinite k] {σ : Type*}
    {p : MvPolynomial σ k} (hp : p ≠ 0) : ∃ c : σ → k, MvPolynomial.eval c p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun c => by simp [h c])

end MatrixLemmas

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem span_basis_eq {W : Submodule k F} {n : ℕ} (wb : Basis (Fin n) k W) :
    Submodule.span k (Set.range fun j => (wb j : F)) = W := by
  rw [show (Set.range fun j => (wb j : F)) = W.subtype '' Set.range wb by
    rw [← Set.range_comp]; rfl]
  rw [← Submodule.map_span, wb.span_eq, Submodule.map_top, Submodule.range_subtype]

variable [FiniteDimensional k F] [Algebra.IsSeparable k F]

theorem code_eq_span {W : Submodule k F} {n : ℕ} (wb : Basis (Fin n) k W) :
    code W = Submodule.span (AlgebraicClosure k)
      (Set.range fun j => evalVec k ((wb j : W) : F)) := by
  rw [code]
  rw [show (W : Set F) = (Submodule.span k (Set.range fun j => ((wb j : W) : F)) : Set F) by
    rw [span_basis_eq wb], span_evalVec_span, ← Set.range_comp]
  rfl

/-- **The special pencil over `k̄`.** Some `β` in the code of `W` has
`dim(codeW + β·codeW) ≥ 2n + 1`. -/
theorem exists_special_pencil (hsym : IsSymmetric k F) (W : Submodule k F) (h1 : (1 : F) ∈ W)
    {n : ℕ} (hW : finrank k W = n + 1) (hN : 2 * n + 1 ≤ finrank k F) :
    ∃ β ∈ code W, 2 * n + 1 ≤ finrank (AlgebraicClosure k)
      (code W ⊔ (code W).map (LinearMap.mulLeft (AlgebraicClosure k) β) :
        Submodule (AlgebraicClosure k) ((F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k)) := by
  classical
  have hcardι : Fintype.card (F →ₐ[k] (AlgebraicClosure k)) = finrank k F := card_emb
  have hcode : finrank (AlgebraicClosure k) (code W) = n + 1 := by rw [finrank_code, hW]
  have hW0 : W ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1))
  have hsep := separates_code hsym hW0
  rw [hW, Nat.add_sub_cancel] at hsep
  -- injectivity on `n + 1` points
  have hup : ∀ T : Finset (F →ₐ[k] (AlgebraicClosure k)), n + 1 ≤ T.card →
      ∀ f ∈ code W, (∀ t ∈ T, f t = 0) → f = 0 :=
    fun T hT f hf hfT => Castelnuovo.up_inj (evalVec k '' (W : Set F)) (code_symm hsym W) T
      (by rw [← code, hcode]; exact hT) f hf hfT
  -- `n` points `Z` and a further point `p0`
  obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq
    (show n ≤ (Finset.univ : Finset (F →ₐ[k] (AlgebraicClosure k))).card by rw [Finset.card_univ, hcardι]; omega)
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∉ Z := by
    by_contra h
    push_neg at h
    have := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (F →ₐ[k] (AlgebraicClosure k)))) => h x)
    rw [Finset.card_univ, hcardι] at this
    omega
  obtain ⟨β, hβ, hβZ, hβp0⟩ := hsep Z hZ.le p0 hp0
  -- elements vanishing on `Z` are multiples of `β`
  have hK2 : ∀ u ∈ code W, (∀ z ∈ Z, u z = 0) → u = (u p0 / β p0) • β := by
    intro u hu huZ
    have h0 := hup (insert p0 Z) (by rw [Finset.card_insert_of_notMem hp0, hZ])
      (u - (u p0 / β p0) • β) (sub_mem hu (Submodule.smul_mem _ _ hβ)) (by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htZ
        · simp [div_mul_cancel₀ _ hβp0]
        · simp [huZ t htZ, hβZ t htZ])
    exact sub_eq_zero.mp h0
  -- `β` vanishes nowhere off `Z`
  have hβne : ∀ p, p ∉ Z → β p ≠ 0 := by
    intro p hp hβp
    obtain ⟨u, hu, huZ, hup'⟩ := hsep Z hZ.le p hp
    apply hup'
    rw [hK2 u hu huZ]; simp [hβp]
  -- multiplication by `β` is injective on the code
  have hK3 : ∀ v ∈ code W, β * v = 0 → v = 0 := by
    intro v hv hβv
    refine hup (Finset.univ \ Z) ?_ v hv ?_
    · have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (F →ₐ[k] (AlgebraicClosure k))) Z
      rw [Finset.univ_inter, hZ, Finset.card_univ, hcardι] at this
      omega
    · intro t ht
      have h2 := congr_fun hβv t
      simp only [Pi.mul_apply, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (hβne t (Finset.mem_sdiff.mp ht).2)
  refine ⟨β, hβ, ?_⟩
  set C := code W
  set βC := C.map (LinearMap.mulLeft (AlgebraicClosure k) β)
  have hβC : finrank (AlgebraicClosure k) βC = n + 1 := by
    have hinj : Function.Injective ((LinearMap.mulLeft (AlgebraicClosure k) β).comp C.subtype) := by
      intro a c hac
      have h3 : β * ((a : _) - c) = 0 := by
        have : β * (a : _) = β * c := hac
        rw [mul_sub, this, sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hK3 _ (sub_mem a.2 c.2) h3))
    rw [← hcode, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp,
      Submodule.range_subtype]
  have hinter : C ⊓ βC ≤ (AlgebraicClosure k) ∙ β := by
    rintro u ⟨huC, v, hv, rfl⟩
    have hvanish : ∀ z ∈ Z, (LinearMap.mulLeft (AlgebraicClosure k) β v) z = 0 := by
      intro z hz; simp [hβZ z hz]
    rw [hK2 _ huC hvanish]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self β)
  have h7 : finrank (AlgebraicClosure k) ↥(C ⊓ βC) ≤ 1 := by
    refine (Submodule.finrank_mono hinter).trans ?_
    have := finrank_span_le_card (R := (AlgebraicClosure k)) ({β} : Set ((F →ₐ[k] (AlgebraicClosure k)) → (AlgebraicClosure k)))
    simpa using this
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq C βC
  rw [hcode, hβC] at h6
  omega

/-- **Choosing a pencil** (§3): some `x ∈ W` has `dim(W + xW) ≥ 2n + 1`. -/
theorem exists_pencil_ge [Infinite k] (hsym : IsSymmetric k F) (W : Submodule k F)
    (h1 : (1 : F) ∈ W) {n : ℕ} (hW : finrank k W = n + 1) (hN : 2 * n + 1 ≤ finrank k F) :
    ∃ x ∈ W, 2 * n + 1 ≤ finrank k (addMulLeft W x) := by
  classical
  obtain ⟨β, hβ, hβdim⟩ := exists_special_pencil hsym W h1 hW hN
  let wb : Basis (Fin (n + 1)) k W := Module.finBasisOfFinrankEq k W hW
  let w : Fin (n + 1) → F := fun j => (wb j : F)
  let B : Basis (Fin (finrank k F)) k F := Module.finBasis k F
  -- coordinates of `β` in the basis `evalVec (w j)` of the code
  obtain ⟨cs, hcs⟩ := (Submodule.mem_span_range_iff_exists_fun (AlgebraicClosure k)).mp
    ((code_eq_span wb) ▸ hβ)
  -- the polynomial matrix of the vectors `w_j, x w_j` in `k`-coordinates, `x = Σ c_i w_i`
  let M : Matrix (Fin (finrank k F)) (Fin (n + 1) ⊕ Fin (n + 1))
      (MvPolynomial (Fin (n + 1)) k) :=
    Matrix.of fun r => Sum.elim (fun j => MvPolynomial.C (B.repr (w j) r))
      (fun j => ∑ i, MvPolynomial.X i * MvPolynomial.C (B.repr (w i * w j) r))
  -- the special point over `k̄`
  let φ : MvPolynomial (Fin (n + 1)) k →+* AlgebraicClosure k :=
    MvPolynomial.eval₂Hom (algebraMap k (AlgebraicClosure k)) cs
  let MK := M.map φ
  let Ψ : (Fin (finrank k F) → AlgebraicClosure k) →ₗ[AlgebraicClosure k]
      ((F →ₐ[k] AlgebraicClosure k) → AlgebraicClosure k) :=
    Fintype.linearCombination (AlgebraicClosure k) (fun r => evalVec k (B r))
  have hΨinj : Function.Injective Ψ := by
    have hB := linearIndependent_evalVec_basis B
    intro u v huv
    have h0 : ∑ r, (u - v) r • evalVec k (B r) = 0 := by
      have : Ψ (u - v) = 0 := by rw [map_sub, huv, sub_self]
      simpa [Ψ, Fintype.linearCombination_apply] using this
    have := Fintype.linearIndependent_iff.mp hB (u - v) h0
    funext r; exact sub_eq_zero.mp (this r)
  have hΨcoord : ∀ f : F,
      Ψ (fun r => algebraMap k (AlgebraicClosure k) (B.repr f r)) = evalVec k f := by
    intro f
    conv_rhs => rw [← B.sum_repr f]
    funext σ
    simp [Ψ, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, Algebra.smul_def]
  have hcol1 : ∀ j, Ψ (MK.col (Sum.inl j)) = evalVec k (w j) := by
    intro j
    have : MK.col (Sum.inl j) = fun r => algebraMap k _ (B.repr (w j) r) := by
      funext r; simp [MK, M, φ, Matrix.col_apply]
    rw [this, hΨcoord]
  have hcol2 : ∀ j, Ψ (MK.col (Sum.inr j)) = β * evalVec k (w j) := by
    intro j
    have : MK.col (Sum.inr j) =
        ∑ i, cs i • fun r => algebraMap k (AlgebraicClosure k) (B.repr (w i * w j) r) := by
      funext r; simp [MK, M, φ, Matrix.col_apply, Finset.sum_apply]
    rw [this, map_sum]
    simp only [map_smul, hΨcoord, evalVec_mul]
    rw [← hcs, Finset.sum_mul]
    simp only [smul_mul_assoc]
    rfl
  have hspanΨ : Submodule.span (AlgebraicClosure k) (Set.range (Ψ ∘ MK.col)) =
      code W ⊔ (code W).map (LinearMap.mulLeft (AlgebraicClosure k) β) := by
    have hfun : Ψ ∘ MK.col =
        Sum.elim (fun j => evalVec k (w j)) (fun j => β * evalVec k (w j)) := by
      funext idx; rcases idx with j | j
      · exact hcol1 j
      · exact hcol2 j
    rw [hfun, Set.Sum.elim_range, Submodule.span_union, code_eq_span wb, Submodule.map_span,
      ← Set.range_comp]
    rfl
  have hrankK : 2 * n + 1 ≤ finrank (AlgebraicClosure k)
      (Submodule.span (AlgebraicClosure k) (Set.range MK.col)) := by
    have h2 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective Ψ hΨinj (Submodule.span _ (Set.range MK.col)))
    rw [h2, Submodule.map_span, ← Set.range_comp, hspanΨ]
    exact hβdim
  -- `2n + 1` independent columns
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (K := AlgebraicClosure k) MK.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hκ : 2 * n + 1 ≤ Fintype.card κ := by
    have := finrank_span_eq_card hli
    rw [hspan] at this; omega
  obtain ⟨emb⟩ : Nonempty (Fin (2 * n + 1) ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hκ)
  let s : Fin (2 * n + 1) → Fin (n + 1) ⊕ Fin (n + 1) := a ∘ emb
  have hlis : LinearIndependent (AlgebraicClosure k) (MK.submatrix id s).col := by
    have := hli.comp emb emb.injective
    convert this using 1
    funext j; funext i; rfl
  obtain ⟨r, hr⟩ := exists_rows_det_ne_zero (MK.submatrix id s) hlis
  -- the minor is a nonzero polynomial over `k`
  set p := (M.submatrix r s).det with hp_def
  have hφp : φ p = ((MK.submatrix id s).submatrix r id).det := by
    rw [hp_def, RingHom.map_det]; rfl
  have hp0 : p ≠ 0 := fun h => hr (by rw [← hφp, h, map_zero])
  obtain ⟨c, hc⟩ := exists_eval_ne_zero hp0
  -- at the `k`-point `c`
  let Mk := M.map (MvPolynomial.eval c)
  have hdet : (Mk.submatrix r s).det ≠ 0 := by
    have : MvPolynomial.eval c p = (Mk.submatrix r s).det := by
      rw [hp_def, RingHom.map_det]; rfl
    rw [← this]; exact hc
  have hcols := linearIndependent_cols_of_minor Mk r s hdet
  set x : F := ∑ i, c i • w i with hx_def
  have hxW : x ∈ W := Submodule.sum_mem _ fun i _ => W.smul_mem _ (wb i).property
  let g : Fin (n + 1) ⊕ Fin (n + 1) → F := Sum.elim w (fun j => x * w j)
  have hMkcol : ∀ idx, Mk.col idx = B.equivFun (g idx) := by
    rintro (j | j)
    · funext r; simp [Mk, M, g, Matrix.col_apply, Basis.equivFun_apply]
    · funext r
      have e1 : x * w j = ∑ i, c i • (w i * w j) := by
        rw [hx_def, Finset.sum_mul]; simp only [smul_mul_assoc]
      rw [show g (Sum.inr j) = x * w j from rfl, e1, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply]
      simp [Mk, M, Matrix.col_apply]
  have hmem : ∀ idx, g idx ∈ addMulLeft W x := by
    rintro (j | j)
    · exact (le_sup_left : W ≤ addMulLeft W x) (wb j).property
    · exact (le_sup_right : W.map (LinearMap.mulLeft k x) ≤ addMulLeft W x)
        ⟨w j, (wb j).property, rfl⟩
  let g' : Fin (2 * n + 1) → addMulLeft W x := fun j => ⟨g (s j), hmem (s j)⟩
  have hg' : LinearIndependent k g' := by
    refine LinearIndependent.of_comp (B.equivFun.toLinearMap.comp (addMulLeft W x).subtype) ?_
    convert hcols using 1
    funext j
    simp [g', hMkcol]
  have := hg'.fintype_card_le_finrank
  exact ⟨x, hxW, by simpa using this⟩

/-- **Choosing a pencil** (§3): some `x ∈ W` has `dim(W + xW) = 2n + 1`. -/
theorem exists_pencil [Infinite k] (hsym : IsSymmetric k F) (W : Submodule k F)
    (h1 : (1 : F) ∈ W) {n : ℕ} (hW : finrank k W = n + 1) (hN : 2 * n + 1 ≤ finrank k F) :
    ∃ x ∈ W, finrank k (addMulLeft W x) = 2 * n + 1 := by
  obtain ⟨x, hxW, hx⟩ := exists_pencil_ge hsym W h1 hW hN
  refine ⟨x, hxW, le_antisymm ?_ hx⟩
  -- `x = x · 1 ∈ W ∩ xW`
  have hle := Submodule.finrank_sup_add_finrank_inf_eq W (W.map (LinearMap.mulLeft k x))
  have hxP : finrank k (W.map (LinearMap.mulLeft k x)) ≤ n + 1 :=
    hW ▸ Submodule.finrank_map_le _ W
  by_cases hx0 : x = 0
  · have : addMulLeft W x = W := by
      refine le_antisymm (sup_le le_rfl ?_) le_sup_left
      rintro _ ⟨w, -, rfl⟩
      simp [hx0]
    rw [this, hW]; omega
  · have hxmem : x ∈ W ⊓ W.map (LinearMap.mulLeft k x) :=
      ⟨hxW, ⟨1, h1, by simp⟩⟩
    have hpos : 0 < finrank k ↥(W ⊓ W.map (LinearMap.mulLeft k x)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hxmem⟩, fun h => hx0 (congrArg Subtype.val h)⟩
    have h3 : addMulLeft W x = W ⊔ W.map (LinearMap.mulLeft k x) := rfl
    rw [h3]; omega

end Castelnuovo.Sym
