import Castelnuovo.PtsCProj
import Castelnuovo.TwoStep

/-!
# Theorem `pts`, case (C): the two-step bound for the projected excess

Source: `eh_large_ranges.tex`, §6, Lemma `lem:twostep`.

Put `m = d - 2r - 1 - γ` and `B_* = 2γ + (2γ+1)²/m`. If `r > B_*` then after projecting from
`r - u` points (`u ≥ γ + 1`) the quadratic Hilbert function of the remaining points is at most
`2u + 1 + ⌊B_*⌋` (`finrank_WJ_mul_le`).

* `exists_min_ratio`: a nonzero subspace minimizing `dim UΛ / dim Λ`;
* `abstract_twostep`: the two-step argument with `(cd)` in a symmetric field;
* `h2_projSet_chain`: Lemma `tangent` (`h2_projSet_le`) iterated, `γ_u ≤ γ_{u-1}`;
* `finrank_WJ_mul_le_core`: the bound at `u = γ + 1`, with `T` the restriction of the
  trace-annihilator of `W²`.
-/

namespace Castelnuovo.PtsC

open Module Castelnuovo.Sym

/-! ### A subspace of minimal ratio -/

theorem exists_min_ratio {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (f : Submodule K A → ℕ) (N : ℕ) (hf : ∀ X, f X ≤ N)
    (T : Submodule K A) (hT : T ≠ ⊥) :
    ∃ X ≤ T, X ≠ ⊥ ∧ ∀ X' ≤ T, f X * finrank K X' ≤ f X' * finrank K X := by
  classical
  let D := finrank K A
  let S : Finset (ℕ × ℕ) := ((Finset.range (N + 1)) ×ˢ (Finset.range (D + 1))).filter
    (fun p => ∃ X ≤ T, X ≠ ⊥ ∧ f X = p.1 ∧ finrank K X = p.2)
  have hmemS : ∀ X ≤ T, X ≠ ⊥ → (f X, finrank K X) ∈ S := by
    intro X hX hX0
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (hf X), Nat.lt_succ_of_le (Submodule.finrank_le X)⟩,
      X, hX, hX0, rfl, rfl⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => (p.1 : ℚ) / p.2) ⟨_, hmemS T le_rfl hT⟩
  obtain ⟨X, hXT, hX0, hf1, hf2⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨X, hXT, hX0, fun X' hX'T => ?_⟩
  by_cases hX'0 : X' = ⊥
  · subst hX'0; simp
  have h1 := hmin _ (hmemS X' hX'T hX'0)
  have hpos : 0 < finrank K X := Nat.pos_of_ne_zero fun h => hX0 (Submodule.finrank_eq_zero.mp h)
  have hpos' : 0 < finrank K X' :=
    Nat.pos_of_ne_zero fun h => hX'0 (Submodule.finrank_eq_zero.mp h)
  simp only at h1
  rw [← hf1, ← hf2, div_le_div_iff₀ (by exact_mod_cast hpos) (by exact_mod_cast hpos')] at h1
  exact_mod_cast h1

/-! ### The two-step argument in a symmetric field -/

theorem mul_ne_bot {K L : Type*} [Field K] [Field L] [Algebra K L] {U V : Submodule K L}
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) : U * V ≠ ⊥ := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  intro h
  have : u * v ∈ U * V := Submodule.mul_mem_mul hu hv
  rw [h, Submodule.mem_bot] at this
  exact mul_ne_zero hu0 hv0 this

/-- **The two-step bound** (`lem:twostep`, abstract form). In a symmetric field of degree `D`,
if `dim UT ≤ l`, `m = dim T ≤ l` and `l² < mD`, then `(dim U² - 1) m ≤ l² - m²`. -/
theorem abstract_twostep {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L]
    (hsym : IsSymmetric K L) {U T : Submodule K L} (hU : U ≠ ⊥) (hT : T ≠ ⊥) {l : ℕ}
    (hUT : finrank K ↥(U * T) ≤ l) (hl : l * l < finrank K T * finrank K L)
    (hml : finrank K T ≤ l) :
    finrank K ↥(U * U) * finrank K T + finrank K T * finrank K T ≤ l * l + finrank K T := by
  obtain ⟨Λ, hΛT, hΛ0, hmin⟩ := exists_min_ratio (fun X : Submodule K L => finrank K ↥(U * X))
    (finrank K L)
    (fun X => Submodule.finrank_le _) T hT
  have hmin' : ∀ X' ≤ Λ, finrank K ↥(U * Λ) * finrank K X' ≤ finrank K ↥(U * X') * finrank K Λ :=
    fun X' hX' => hmin X' (hX'.trans hΛT)
  have h2s := two_step U Λ hmin'
  have hTm := hmin T le_rfl
  have hcd := finrank_mul_ge_of_symmetric hsym (mul_ne_bot hU hU) hΛ0
  rw [mul_assoc] at hcd
  set lam := finrank K Λ with hlam
  set x := finrank K ↥(U * Λ) with hx
  set m := finrank K T with hm
  set D := finrank K L with hD
  set X2 := finrank K ↥(U * U) with hX2
  set Y := finrank K ↥(U * (U * Λ)) with hY
  have hlampos : 0 < lam := Nat.pos_of_ne_zero fun h => hΛ0 (Submodule.finrank_eq_zero.mp h)
  have hlamm : lam ≤ m := Submodule.finrank_mono hΛT
  have hX2pos : 0 < X2 :=
    Nat.pos_of_ne_zero fun h => mul_ne_bot hU hU (Submodule.finrank_eq_zero.mp h)
  -- `x m ≤ l λ`
  have hxm : x * m ≤ l * lam := hTm.trans (Nat.mul_le_mul_right _ hUT)
  -- `x² m² ≤ l² λ²`
  have hsq : (x * m) * (x * m) ≤ (l * lam) * (l * lam) := Nat.mul_le_mul hxm hxm
  rcases le_total D (X2 + lam - 1) with hcase | hcase
  · exfalso
    have hDY : D ≤ Y := (min_eq_left hcase ▸ hcd)
    -- `D λ m² ≤ Y λ m² ≤ x² m² ≤ l² λ²`
    have h1 : D * lam * (m * m) ≤ (l * l) * (lam * lam) := by
      calc D * lam * (m * m) ≤ Y * lam * (m * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDY)
        _ ≤ x ^ 2 * (m * m) := Nat.mul_le_mul_right _ h2s
        _ = (x * m) * (x * m) := by ring
        _ ≤ (l * lam) * (l * lam) := hsq
        _ = (l * l) * (lam * lam) := by ring
    -- cancel `λ`: `D m² ≤ l² λ ≤ l² m`
    have h2 : D * (m * m) ≤ (l * l) * lam := by
      have : (D * (m * m)) * lam ≤ ((l * l) * lam) * lam := by
        calc (D * (m * m)) * lam = D * lam * (m * m) := by ring
          _ ≤ (l * l) * (lam * lam) := h1
          _ = ((l * l) * lam) * lam := by ring
      exact Nat.le_of_mul_le_mul_right this hlampos
    have h3 : D * (m * m) ≤ (l * l) * m := h2.trans (Nat.mul_le_mul_left _ hlamm)
    have hmpos : 0 < m := lt_of_lt_of_le hlampos hlamm
    have h4 : D * m ≤ l * l := by
      have : (D * m) * m ≤ (l * l) * m := by rw [mul_assoc]; exact h3
      exact Nat.le_of_mul_le_mul_right this hmpos
    have : l * l < D * m := by rw [mul_comm D m]; exact hl
    omega
  · have hYge : X2 + lam - 1 ≤ Y := (min_eq_right hcase ▸ hcd)
    -- `(X2 + λ - 1) λ m² ≤ l² λ²`
    have h1 : (X2 + lam - 1) * lam * (m * m) ≤ (l * l) * (lam * lam) := by
      calc (X2 + lam - 1) * lam * (m * m) ≤ Y * lam * (m * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hYge)
        _ ≤ x ^ 2 * (m * m) := Nat.mul_le_mul_right _ h2s
        _ = (x * m) * (x * m) := by ring
        _ ≤ (l * lam) * (l * lam) := hsq
        _ = (l * l) * (lam * lam) := by ring
    have h2 : (X2 + lam - 1) * (m * m) ≤ (l * l) * lam := by
      have : ((X2 + lam - 1) * (m * m)) * lam ≤ ((l * l) * lam) * lam := by
        calc ((X2 + lam - 1) * (m * m)) * lam = (X2 + lam - 1) * lam * (m * m) := by ring
          _ ≤ (l * l) * (lam * lam) := h1
          _ = ((l * l) * lam) * lam := by ring
      exact Nat.le_of_mul_le_mul_right this hlampos
    -- in `ℤ`: `X2 m² - m² ≤ λ (l² - m²) ≤ m (l² - m²)`
    have hmpos : 0 < m := lt_of_lt_of_le hlampos hlamm
    have hz : ((X2 : ℤ) + lam - 1) * (m * m) ≤ (l * l) * lam := by
      have : ((X2 + lam - 1 : ℕ) : ℤ) = (X2 : ℤ) + lam - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h2
    have hlm : (m : ℤ) ≤ l := by exact_mod_cast hml
    have hlamz : (lam : ℤ) ≤ m := by exact_mod_cast hlamm
    have h5 : ((X2 : ℤ) - 1) * (m * m) ≤ (m : ℤ) * ((l * l) - m * m) := by
      have e1 : ((X2 : ℤ) - 1) * (m * m) ≤ lam * ((l * l) - m * m) := by nlinarith
      have e2 : (lam : ℤ) * ((l * l) - m * m) ≤ m * ((l * l) - m * m) := by
        apply mul_le_mul_of_nonneg_right hlamz
        nlinarith
      linarith
    have hmz : (0 : ℤ) < m := by exact_mod_cast hmpos
    have h6 : ((X2 : ℤ) - 1) * m ≤ (l * l) - m * m := by
      have : (((X2 : ℤ) - 1) * m) * m ≤ ((l * l) - m * m) * m := by nlinarith
      exact le_of_mul_le_mul_right this hmz
    have : (X2 : ℤ) * m + m * m ≤ l * l + m := by linarith
    exact_mod_cast this

/-! ### Invariance of `h2` and the iterated tangent lemma -/

section Chain

variable {K : Type*} [Field K] {ι : Type*}

theorem h2_comp_equiv {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (e : V ≃ₗ[K] V') (Q : ι → V) : h2 K (e ∘ Q) = h2 K Q := by
  have : LinearMap.range (evalQ K (e ∘ Q)) = LinearMap.range (evalQ K Q) := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      exact ⟨q.comp e.toLinearMap, by funext s; simp⟩
    · rintro _ ⟨q, rfl⟩
      refine ⟨q.comp e.symm.toLinearMap, ?_⟩
      funext s; simp
  rw [h2, h2, this]

theorem h2_proj_projSet {V : Type*} [AddCommGroup V] [Module K V] (P : ι → V) (C : Set ι)
    (i : ι) : h2 K (proj (K := K) (projSet (K := K) P C) i) =
      h2 K (projSet (K := K) P (insert i C)) := by
  set S := Submodule.span K (P '' C)
  set T := K ∙ P i
  have h1 : (K ∙ projSet (K := K) P C i) = T.map S.mkQ := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have h2' : S ⊔ T = Submodule.span K (P '' insert i C) := by
    rw [Set.image_insert_eq, Submodule.span_insert, sup_comm]
  let e := (Submodule.quotEquivOfEq _ _ h1).trans
    ((Submodule.quotientQuotientEquivQuotientSup S T).trans (Submodule.quotEquivOfEq _ _ h2'))
  rw [← h2_comp_equiv e]
  congr 1

end Chain

section Main

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

open scoped Classical

/-- **Lemma `tangent` iterated**: `h_{Γ_u}(2) ≤ h_{Γ_{u'}}(2) + 2(u - u')` for `u ≥ u' ≥ γ + 1`. -/
theorem h2_projSet_chain (hsym : IsSymmetric k F) {w : Fin (r + 1) → F}
    (hw : LinearIndependent k w) {γ : ℕ} (hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ)
    (hd : 2 * r + 2 * γ + 3 ≤ finrank k F) :
    ∀ (n : ℕ) (C C' : Finset (F →ₐ[k] Ω)), C ⊆ C' → (C' \ C).card = n → C'.card + γ + 1 ≤ r →
      h2 Ω (projSet (K := Ω) (pts k w) (C : Set (F →ₐ[k] Ω))) ≤
        h2 Ω (projSet (K := Ω) (pts k w) (C' : Set (F →ₐ[k] Ω))) + 2 * n
  | 0, C, C', hCC', hn, _ => by
      have : C' \ C = ∅ := Finset.card_eq_zero.mp hn
      have hCeq : C = C' := le_antisymm hCC' (Finset.sdiff_eq_empty_iff_subset.mp this)
      subst hCeq; simp
  | n + 1, C, C', hCC', hn, hC' => by
      obtain ⟨i, hi⟩ : (C' \ C).Nonempty := Finset.card_pos.mp (by omega)
      have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
      have hiC' : i ∈ C' := (Finset.mem_sdiff.mp hi).1
      have hcard : C.card + 1 ≤ C'.card := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCC', fun h => hiC
          (h ▸ hiC')⟩)
        omega
      have hdE : 2 * r + 2 * γ + 3 ≤ Fintype.card (F →ₐ[k] Ω) := by rw [AlgHom.card]; exact hd
      have step := h2_projSet_le (pts k w) two_ne_zero (pts_span hw) (pts_sym hsym w)
        (u := r - C.card) hh2 hdE C (by omega) (by omega) i hiC
      rw [h2_proj_projSet, ← Finset.coe_insert] at step
      have hsub : insert i C ⊆ C' := Finset.insert_subset hiC' hCC'
      have hn' : (C' \ insert i C).card = n := by
        have h1 : C' \ insert i C = (C' \ C).erase i := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [h1, Finset.card_erase_of_mem hi, hn]; rfl
      have ih := h2_projSet_chain hsym hw hh2 hd n (insert i C) C' hsub hn' hC'
      omega

/-- The restriction of a `k`-subspace of `F` to the remaining point keeps its dimension. -/
theorem finrank_resJ (hsym : IsSymmetric k F) (X : Submodule k F) (J : Finset (F →ₐ[k] Ω))
    {τ : F →ₐ[k] Ω} (hτ : τ ∉ J) (h : finrank k X + J.card ≤ finrank k F) :
    finrank (kJ J) ↥(Submodule.span (kJ J) (τJ J τ '' (X : Set F))) = finrank k X := by
  let b := Module.finBasis k X
  let v : Fin (finrank k X) → F := fun i => (b i : F)
  have hspan : Submodule.span (kJ J) (τJ J τ '' (X : Set F)) =
      Submodule.span (kJ J) (Set.range fun i => τJ J τ (v i)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (⟨x, hx⟩ : X) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr _).symm
      have hx'' : x = ∑ i, b.repr ⟨x, hx⟩ i • v i := by
        have := congrArg Subtype.val hx'
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this
      rw [hx'', map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, ← algebraMap_smul (kJ J)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨v i, (b i).2, rfl⟩
  have hli : LinearIndependent (kJ J) (fun i => τJ J τ (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    -- the values vanish at the points outside `J`
    let f : (F →ₐ[k] Ω) → Ω := ∑ i, (a i : Ω) • evalVec k (v i)
    have hf : f ∈ code X := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (evalVec_mem_code (b i).2)
    have hfJ : ∀ σ ∈ Jᶜ, f σ = 0 := by
      intro σ hσ
      obtain ⟨ψ, rfl⟩ := exists_embJ hsym J hτ (Finset.mem_compl.mp hσ)
      have := congrArg ψ ha
      rw [map_sum, map_zero] at this
      rw [← this]
      simp only [f, Finset.sum_apply, Pi.smul_apply, evalVec_apply, embJ_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ψ.commutes]
      rfl
    have hf0 : f = 0 := up_inj (evalVec k '' (X : Set F)) (code_symm hsym X) Jᶜ
      (by rw [← Sym.code, finrank_code, Finset.card_compl, AlgHom.card]; omega) f hf hfJ
    have hliE : LinearIndependent Ω (fun i => evalVec k (v i)) :=
      linearIndependent_evalVec (b.linearIndependent.map' X.subtype (by simp))
    have := Fintype.linearIndependent_iff.mp hliE (fun i => (a i : Ω)) (by rw [← hf0])
    intro i
    exact Subtype.ext (this i)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- The trace of a form vanishing at the centres times an element of the trace-annihilator of
`W²`, against `W`, vanishes on the remaining point. -/
theorem trace_vanish (hsym : IsSymmetric k F) {w : Fin (r + 1) → F} {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) (J : Finset (F →ₐ[k] Ω)) {τ : F →ₐ[k] Ω}
    (hτ : τ ∉ J) {c : Fin (r + 1) → kJ J} (hc : c ∈ annK w J) {t : F}
    (ht : t ∈ (Algebra.traceForm k F).orthogonal (W * W)) {x : F} (hx : x ∈ W) :
    Algebra.trace (kJ J) (FJ J τ) (τJ J τ x * (linJ w J τ c * τJ J τ t)) = 0 := by
  apply (algebraMap (kJ J) Ω).injective
  rw [map_zero, trace_eq_sum_embeddings (E := Ω)]
  let g : (F →ₐ[k] Ω) → Ω := fun σ => σ x * evM (pts k w) (incl J c) σ * σ t
  have h1 : ∀ ψ : FJ J τ →ₐ[kJ J] Ω,
      ψ (τJ J τ x * (linJ w J τ c * τJ J τ t)) = g (embJ J τ ψ) := by
    intro ψ
    rw [map_mul, map_mul, embJ_linJ]
    simp only [g, embJ_apply]
    ring
  simp_rw [h1]
  have h2 : ∑ ψ : FJ J τ →ₐ[kJ J] Ω, g (embJ J τ ψ) = ∑ σ ∈ Jᶜ, g σ := by
    rw [Finset.sum_subtype Jᶜ (p := fun σ => σ ∉ J) (fun σ => by simp)]
    exact Fintype.sum_equiv (embEquiv hsym J hτ) _ _ (fun ψ => rfl)
  rw [h2, Finset.sum_subset (Finset.subset_univ _) (fun σ _ hσ => by
    have : σ ∈ J := by simpa using hσ
    simp [g, evM_apply, mem_annK.mp hc σ this])]
  -- expand
  have h3 : ∀ σ : F →ₐ[k] Ω, g σ = ∑ m, (c m : Ω) * σ (x * w m * t) := by
    intro σ
    simp only [g, evM_apply, incl_apply, pts_apply, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.mul_sum, ← trace_eq_sum_embeddings (K := k) (E := Ω)]
  have : Algebra.trace k F (x * w m * t) = 0 := by
    have hmem : x * w m ∈ W * W := Submodule.mul_mem_mul hx (hwW ▸ Submodule.subset_span
      ⟨m, rfl⟩)
    have := (Algebra.traceForm k F).mem_orthogonal_iff.mp ht _ hmem
    rwa [Algebra.traceForm_apply] at this
  rw [this, map_zero, mul_zero]


/-- `W_J T ⊥ W` under the trace form of `FJ / kJ`. -/
theorem WJ_mul_le_orthogonal (hsym : IsSymmetric k F) {w : Fin (r + 1) → F} {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) (J : Finset (F →ₐ[k] Ω)) {τ : F →ₐ[k] Ω}
    (hτ : τ ∉ J) :
    WJ w J τ * Submodule.span (kJ J)
        (τJ J τ '' ((Algebra.traceForm k F).orthogonal (W * W) : Set F)) ≤
      (Algebra.traceForm (kJ J) (FJ J τ)).orthogonal
        (Submodule.span (kJ J) (τJ J τ '' (W : Set F))) := by
  rw [Submodule.mul_le]
  rintro _ ⟨c, hc, rfl⟩ z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨x, hx, rfl⟩ := hs
      rw [Algebra.traceForm_apply]
      exact trace_vanish hsym hwW J hτ hc ht hx
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add s1 s2 _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | smul a s _ h => rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add z1 z2 _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
  | smul a z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem twostep_arith_hyp {m γ r : ℕ} (hmpos : 0 < m) (hr : 2 * γ + (2 * γ + 1) ^ 2 / m < r) :
    (m + 2 * γ + 1) * (m + 2 * γ + 1) < m * (m + r + 2 * γ + 2) := by
  have hqm := Nat.div_add_mod ((2 * γ + 1) ^ 2) m
  have hmod := Nat.mod_lt ((2 * γ + 1) ^ 2) hmpos
  generalize (2 * γ + 1) ^ 2 / m = q at hqm hr
  generalize (2 * γ + 1) ^ 2 % m = ρ at hqm hmod
  obtain ⟨e, rfl⟩ : ∃ e, r = 2 * γ + q + 1 + e := ⟨r - (2 * γ + q + 1), by omega⟩
  nlinarith

theorem twostep_arith_concl {m γ X2 : ℕ} (hmpos : 0 < m)
    (main : X2 * m + m * m ≤ (m + 2 * γ + 1) * (m + 2 * γ + 1) + m) :
    X2 ≤ 2 * (γ + 1) + 1 + (2 * γ + (2 * γ + 1) ^ 2 / m) := by
  have hqm := Nat.div_add_mod ((2 * γ + 1) ^ 2) m
  have hmod := Nat.mod_lt ((2 * γ + 1) ^ 2) hmpos
  generalize (2 * γ + 1) ^ 2 / m = q at hqm ⊢
  generalize (2 * γ + 1) ^ 2 % m = ρ at hqm hmod
  by_contra hcon
  push_neg at hcon
  have h1 : (4 * γ + 3 + q + 1) * m ≤ X2 * m := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **Lemma `twostep`, level `u = γ + 1`.** After projecting from `r - γ - 1` points,
`dim W_J² ≤ 2(γ+1) + 1 + ⌊B_*⌋`, `B_* = 2γ + (2γ+1)²/m`, `m = d - 2r - 1 - γ`, provided
`r > ⌊B_*⌋`. -/
theorem finrank_WJ_mul_le_core (hsym : IsSymmetric k F) {w : Fin (r + 1) → F}
    (hw : LinearIndependent k w) {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W)
    {γ : ℕ} (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) < r)
    (J : Finset (F →ₐ[k] Ω)) (hJ : J.card + γ + 1 = r) {τ : F →ₐ[k] Ω} (hτ : τ ∉ J) :
    finrank (kJ J) ↥(WJ w J τ * WJ w J τ) ≤
      2 * (γ + 1) + 1 + (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) := by
  haveI : Algebra.IsSeparable k F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hW : finrank k W = r + 1 := by rw [← hwW, finrank_span_eq_card hw, Fintype.card_fin]
  have hT0d : finrank k ((Algebra.traceForm k F).orthogonal (W * W)) =
      finrank k F - 2 * r - 1 - γ := by
    rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate k F), hW2]
    omega
  have hTd : finrank (kJ J) (Submodule.span (kJ J)
      (τJ J τ '' ((Algebra.traceForm k F).orthogonal (W * W) : Set F))) =
        finrank k F - 2 * r - 1 - γ := by
    rw [finrank_resJ hsym _ J hτ (by omega), hT0d]
  have hSd : finrank (kJ J) (Submodule.span (kJ J) (τJ J τ '' (W : Set F))) = r + 1 := by
    rw [finrank_resJ hsym W J hτ (by omega), hW]
  have hFJ := finrank_FJ hsym J hτ
  have hl : finrank (kJ J) ↥(WJ w J τ * Submodule.span (kJ J)
      (τJ J τ '' ((Algebra.traceForm k F).orthogonal (W * W) : Set F))) ≤
        (finrank k F - 2 * r - 1 - γ) + 2 * γ + 1 := by
    refine (Submodule.finrank_mono (WJ_mul_le_orthogonal hsym hwW J hτ)).trans (le_of_eq ?_)
    rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate _ _), hSd]
    omega
  have hU : WJ w J τ ≠ ⊥ := by
    intro h
    have := finrank_WJ hsym hw J hτ (by omega) (by omega)
    rw [h, finrank_bot] at this
    omega
  have hTne : Submodule.span (kJ J)
      (τJ J τ '' ((Algebra.traceForm k F).orthogonal (W * W) : Set F)) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hTd; omega
  have hd' : finrank (kJ J) (FJ J τ) = (finrank k F - 2 * r - 1 - γ) + r + 2 * γ + 2 := by
    omega
  have hll : ((finrank k F - 2 * r - 1 - γ) + 2 * γ + 1) * ((finrank k F - 2 * r - 1 - γ) +
      2 * γ + 1) < finrank (kJ J) (Submodule.span (kJ J)
        (τJ J τ '' ((Algebra.traceForm k F).orthogonal (W * W) : Set F))) *
          finrank (kJ J) (FJ J τ) := by
    rw [hTd, hd']
    exact twostep_arith_hyp (by omega) hr
  have main := abstract_twostep (isSymmetric_FJ hsym J hτ) hU hTne hl hll (by omega)
  rw [hTd] at main
  exact twostep_arith_concl (by omega) main

/-- **Lemma `twostep`.** If `r > ⌊B_*⌋` then after projecting from `r - u` of the points,
`u ≥ γ + 1`, the projected linear series satisfies `dim W_J² ≤ 2u + 1 + ⌊B_*⌋`. -/
theorem finrank_WJ_mul_le (hsym : IsSymmetric k F) {w : Fin (r + 1) → F}
    (hw : LinearIndependent k w) {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W)
    {γ : ℕ} (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) < r)
    {u : ℕ} (hu : γ + 1 ≤ u) (J : Finset (F →ₐ[k] Ω)) (hJ : J.card + u = r) {τ : F →ₐ[k] Ω}
    (hτ : τ ∉ J) :
    finrank (kJ J) ↥(WJ w J τ * WJ w J τ) ≤
      2 * u + 1 + (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) := by
  have hsub : J ⊆ Finset.univ.erase τ := fun σ hσ =>
    Finset.mem_erase.mpr ⟨fun h => hτ (h ▸ hσ), Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase τ).card = finrank k F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AlgHom.card]
  obtain ⟨J', hJJ', hJ'τ, hJ'⟩ := Finset.exists_subsuperset_card_eq hsub
    (n := r - γ - 1) (by omega) (by omega)
  have hτ' : τ ∉ J' := fun h => (Finset.mem_erase.mp (hJ'τ h)).1 rfl
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  have hchain := h2_projSet_chain hsym hw hh2 hd (u - γ - 1) J J' hJJ'
    (by rw [Finset.card_sdiff_of_subset hJJ']; omega) (by omega)
  rw [h2_projSet_eq_WJ hsym hw J hτ (by omega), h2_projSet_eq_WJ hsym hw J' hτ' (by omega)]
    at hchain
  have hcore := finrank_WJ_mul_le_core hsym hw hwW hW2 hd hr J' (by omega) hτ'
  omega

end Main

end Castelnuovo.PtsC
