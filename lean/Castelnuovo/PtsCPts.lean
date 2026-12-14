import Castelnuovo.PtsCLink

/-!
# Theorem `pts`, case (C): the projected points

* `piL`: the projection `π_J` as a linear map; `sub_piJ_mem`;
* linear general position of the projected points (`piJ_ne_zero`, `piJ_nonprop`, `piJ_li2`);
* `exists_dual`: forms `λ_p` dual to the points of `J₀`;
* `finrank_tang_piJ`: the tangent bound of `finrank_tang_le_two` in ambient coordinates;
* `exists_rel`: a quadric through the points projected from `J \ {p}` whose polar at `x_p` is
  not identically zero on the points projected from `J` (dimension count, level `u + 1`).
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
open scoped Classical

theorem exists_lc_eq {Ω : Type*} [Field Ω] {r : ℕ} (f : Module.Dual Ω (Fin (r + 1) → Ω)) :
    ∃ c : Fin (r + 1) → Ω, ∀ v, lc c v = f v := by
  refine ⟨fun m => f (Pi.single m 1), fun v => ?_⟩
  conv_rhs => rw [show v = ∑ m, v m • (Pi.single m 1 : Fin (r + 1) → Ω) by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, lc_apply, mul_comm]

section Pts

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

/-- The projection `π_J` as a linear map. -/
noncomputable def piL (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) : (Fin (r + 1) → Ω) →ₗ[Ω] (Fin (r + 1) → Ω) where
  toFun := piJ w lm J
  map_add' a b := by
    simp only [piJ, map_add, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c a := by
    simp only [piJ, map_smul, smul_eq_mul, smul_sub, Finset.smul_sum, smul_smul,
      RingHom.id_apply]

theorem piL_apply (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (v : Fin (r + 1) → Ω) : piL w lm J v = piJ w lm J v := rfl

theorem sub_piJ_mem (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (v : Fin (r + 1) → Ω) :
    v - piJ w lm J v ∈ Submodule.span Ω (pts k w '' ↑J) := by
  rw [piJ, sub_sub_cancel]
  exact Submodule.sum_mem _ fun p hp =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)

theorem pts_notMem_span (hsym : IsSymmetric k F) {w : Fin (r + 1) → F}
    (hw : LinearIndependent k w) (T : Finset (F →ₐ[k] Ω)) (hT : T.card ≤ r + 1)
    {σ : F →ₐ[k] Ω} (hσ : σ ∈ T) :
    pts k w σ ∉ Submodule.span Ω (pts k w '' ↑(T.erase σ)) := by
  have li := pts_linearIndependent hsym hw T hT
  have h := li.notMem_span_image (s := {j : T | (j : F →ₐ[k] Ω) ≠ σ}) (x := ⟨σ, hσ⟩)
    (by simp)
  have e : (fun j : T => pts k w (j : F →ₐ[k] Ω)) '' {j : T | (j : F →ₐ[k] Ω) ≠ σ} =
      pts k w '' ↑(T.erase σ) := by
    ext y
    constructor
    · rintro ⟨⟨a, haT⟩, ha, rfl⟩
      exact ⟨a, Finset.mem_erase.mpr ⟨ha, haT⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, (Finset.mem_erase.mp ha).2⟩, (Finset.mem_erase.mp ha).1, rfl⟩
  rw [e] at h
  exact h

variable (hsym : IsSymmetric k F) {w : Fin (r + 1) → F} (hw : LinearIndependent k w)
include hsym hw

theorem piJ_ne_zero (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω) {J : Finset (F →ₐ[k] Ω)}
    (hJr : J.card + 1 ≤ r + 1) {σ : F →ₐ[k] Ω} (hσ : σ ∉ J) : piJ w lm J (pts k w σ) ≠ 0 := by
  intro h0
  have hmem := sub_piJ_mem w lm J (pts k w σ)
  rw [h0, sub_zero] at hmem
  apply pts_notMem_span hsym hw (insert σ J) (by rw [Finset.card_insert_of_notMem hσ]; omega)
    (Finset.mem_insert_self σ J)
  rwa [Finset.erase_insert hσ]

theorem piJ_nonprop (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω) {J : Finset (F →ₐ[k] Ω)}
    (hJr : J.card + 2 ≤ r + 1) {σ τ : F →ₐ[k] Ω} (hσ : σ ∉ J) (hτ : τ ∉ J) (hστ : σ ≠ τ)
    (a : Ω) : piJ w lm J (pts k w τ) ≠ a • piJ w lm J (pts k w σ) := by
  intro h
  have h0 : piL w lm J (pts k w τ - a • pts k w σ) = 0 := by
    rw [map_sub, map_smul, piL_apply, piL_apply, h, sub_self]
  have hmem := sub_piJ_mem w lm J (pts k w τ - a • pts k w σ)
  rw [← piL_apply, h0, sub_zero] at hmem
  have hτσ : τ ∉ insert σ J := by
    rw [Finset.mem_insert]; push_neg; exact ⟨Ne.symm hστ, hτ⟩
  apply pts_notMem_span hsym hw (insert τ (insert σ J))
    (by rw [Finset.card_insert_of_notMem hτσ, Finset.card_insert_of_notMem hσ]; omega)
    (Finset.mem_insert_self τ _)
  rw [Finset.erase_insert hτσ]
  have e : pts k w τ = (pts k w τ - a • pts k w σ) + a • pts k w σ := by abel
  rw [e]
  refine Submodule.add_mem _ (Submodule.span_mono ?_ hmem)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, Finset.mem_insert_self σ J, rfl⟩))
  exact Set.image_mono (by intro x hx; exact Finset.mem_insert_of_mem hx)

theorem piJ_li2 (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω) {J : Finset (F →ₐ[k] Ω)}
    (hJr : J.card + 2 ≤ r + 1) {σ τ : F →ₐ[k] Ω} (hσ : σ ∉ J) (hτ : τ ∉ J) (hστ : σ ≠ τ) :
    LinearIndependent Ω ![piJ w lm J (pts k w σ), piJ w lm J (pts k w τ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right (piJ_ne_zero hsym hw lm (by omega) hσ), rfl⟩
  · exfalso
    apply piJ_nonprop hsym hw lm hJr hσ hτ hστ (-s / t)
    have : t • piJ w lm J (pts k w τ) = -(s • piJ w lm J (pts k w σ)) := eq_neg_of_add_eq_zero_right hst
    calc piJ w lm J (pts k w τ) = t⁻¹ • (t • piJ w lm J (pts k w τ)) := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = (-s / t) • piJ w lm J (pts k w σ) := by
          rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp

/-- Forms dual to the points of `J₀`. -/
theorem exists_dual (J₀ : Finset (F →ₐ[k] Ω)) (hJ₀ : J₀.card ≤ r + 1) :
    ∃ lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω,
      ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0 := by
  have H : ∀ p ∈ J₀, ∃ c : Fin (r + 1) → Ω,
      ∀ q ∈ J₀, lc c (pts k w q) = if p = q then 1 else 0 := by
    intro p hp
    have hns := pts_notMem_span hsym hw J₀ hJ₀ hp
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hns inferInstance
    obtain ⟨c, hc⟩ := exists_lc_eq ((f (pts k w p))⁻¹ • f)
    refine ⟨c, fun q hq => ?_⟩
    rw [hc, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hpq
    · subst hpq; exact inv_mul_cancel₀ hf0
    · have hmem : f (pts k w q) ∈ (Submodule.span Ω (pts k w '' ↑(J₀.erase p))).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span
          ⟨q, Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩, rfl⟩)
      rw [hf] at hmem
      rw [(Submodule.mem_bot Ω).mp hmem, mul_zero]
  choose! lm hlm using H
  exact ⟨lm, hlm⟩

omit hsym hw in
theorem mkQ_piJ (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω) (J : Finset (F →ₐ[k] Ω))
    (v : Fin (r + 1) → Ω) :
    (Submodule.span Ω (pts k w '' ↑J)).mkQ (piJ w lm J v) =
      (Submodule.span Ω (pts k w '' ↑J)).mkQ v := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have := Submodule.neg_mem _ (sub_piJ_mem w lm J v)
  rwa [neg_sub] at this

/-- **The tangent bound in ambient coordinates.** -/
theorem finrank_tang_piJ {γ u : ℕ} (hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ)
    (hd : 2 * r + 2 * γ + 3 ≤ finrank k F) {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJJ : J ⊆ J₀) (hJ : J.card + u = r) (hu : γ + 2 ≤ u)
    {i : F →ₐ[k] Ω} (hi : i ∉ J) :
    finrank Ω (tang Ω (fun s => piJ w lm J (pts k w s)) i) ≤ 2 := by
  set U := Submodule.span Ω (pts k w '' ↑J) with hU
  have hUk : U ≤ LinearMap.ker (piL w lm J) := by
    rw [hU, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact piJ_pts hlam hJJ hp
  let f := U.liftQ (piL w lm J) hUk
  have hgf : ∀ y, U.mkQ (f y) = y := by
    intro y
    obtain ⟨v, rfl⟩ := U.mkQ_surjective y
    simp only [f, Submodule.liftQ_mkQ, piL_apply]
    exact mkQ_piJ lm J v
  have hdE : 2 * r + 2 * γ + 3 ≤ Fintype.card (F →ₐ[k] Ω) := by rw [AlgHom.card]; exact hd
  obtain ⟨hle, hne⟩ := finrank_tang_le_two (pts k w) (pts_span hw) (pts_sym hsym w) hh2 hdE J hJ hu
    i hi
  have e : (fun s => piJ w lm J (pts k w s)) =
      fun s => f (projSet (K := Ω) (pts k w) (J : Set (F →ₐ[k] Ω)) s) := by
    funext s
    show piJ w lm J (pts k w s) = U.liftQ (piL w lm J) hUk (Submodule.Quotient.mk (pts k w s))
    rw [Submodule.liftQ_apply, piL_apply]
  rw [e, finrank_tang_retract f U.mkQ hgf _ i hne]
  exact hle

theorem h2_projSet_empty :
    h2 Ω (projSet (K := Ω) (pts k w) ((∅ : Finset (F →ₐ[k] Ω)) : Set (F →ₐ[k] Ω))) =
      h2 Ω (pts k w) := by
  have hbot : Submodule.span Ω (pts k w '' ((∅ : Finset (F →ₐ[k] Ω)) : Set (F →ₐ[k] Ω))) = ⊥ := by
    rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
  rw [← h2_comp_equiv (Submodule.quotEquivOfEqBot _ hbot)]
  congr 1

/-- **The relation quadric** (dimension count at level `u + 1`). -/
theorem exists_rel {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) < r)
    {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω} {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJJ : J ⊆ J₀) {u : ℕ} (hJ : J.card + u = r) (hu : γ + 1 ≤ u)
    (huB : 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) < u)
    {p : F →ₐ[k] Ω} (hp : p ∈ J) :
    ∃ q : QuadraticForm Ω (Fin (r + 1) → Ω),
      (∀ s, q (piJ w lm (J.erase p) (pts k w s)) = 0) ∧
      ∃ σ, σ ∉ J ∧ QuadraticMap.polar q (pts k w p) (piJ w lm J (pts k w σ)) ≠ 0 := by
  by_contra H
  push_neg at H
  set J' := J.erase p with hJ'
  set U' := Submodule.span Ω (pts k w '' ↑J') with hU'
  set Q' := projSet (K := Ω) (pts k w) (J' : Set (F →ₐ[k] Ω)) with hQ'
  have hJcard : J.card ≤ r + 1 := by omega
  have hpJ' : p ∉ J' := Finset.notMem_erase p J
  have hQp : Q' p ≠ 0 := by
    intro h0
    apply pts_notMem_span hsym hw J hJcard hp
    rw [hQ', projSet, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have htop : tang Ω Q' p = ⊤ := by
    rw [eq_top_iff]
    intro τ' _
    obtain ⟨y, rfl⟩ := U'.mkQ_surjective τ'
    intro q' hq'
    set q := q'.comp U'.mkQ with hq
    have hqs : ∀ s, q (piJ w lm J' (pts k w s)) = 0 := by
      intro s
      rw [hq, QuadraticMap.comp_apply, mkQ_piJ]
      exact hq' s
    have hℓ := H q hqs
    let ℓ := QuadraticMap.polarBilin q (pts k w p)
    have hℓapp : ∀ v, ℓ v = QuadraticMap.polar q (pts k w p) v := fun v => rfl
    have hJcase : ∀ t ∈ J, ℓ (pts k w t) = 0 := by
      intro t ht
      rw [hℓapp, hq, polar_comp]
      by_cases htp : t = p
      · subst htp
        rw [QuadraticMap.polar_self]
        have : q' (U'.mkQ (pts k w t)) = 0 := hq' t
        rw [this, smul_zero]
      · have h0 : U'.mkQ (pts k w t) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨t, Finset.mem_erase.mpr ⟨htp, ht⟩, rfl⟩
        rw [h0, QuadraticMap.polar_zero_right]
    have hspanJ : Submodule.span Ω (pts k w '' ↑J) ≤ LinearMap.ker ℓ := by
      rw [Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact hJcase t ht
    have hall : ∀ s, ℓ (pts k w s) = 0 := by
      intro s
      by_cases hs : s ∈ J
      · exact hJcase s hs
      · have e : pts k w s = piJ w lm J (pts k w s) + (pts k w s - piJ w lm J (pts k w s)) := by
          abel
        rw [e, map_add, hℓapp, hℓ s hs, zero_add]
        exact hspanJ (sub_piJ_mem w lm J _)
    have hℓ0 : ℓ = 0 := by
      have htop' : Submodule.span Ω (Set.range (pts k w)) ≤ LinearMap.ker ℓ := by
        rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        exact hall s
      rw [pts_span hw, top_le_iff, LinearMap.ker_eq_top] at htop'
      exact htop'
    have := congrArg (fun φ : Module.Dual Ω (Fin (r + 1) → Ω) => φ y) hℓ0
    simp only [hℓapp, LinearMap.zero_apply, hq, polar_comp] at this
    exact this
  have e1 := h2_eq_h2_proj_add_tang (two_ne_zero (α := Ω)) Q' p hQp
  rw [htop, finrank_top, hQ', h2_proj_projSet] at e1
  have hins : insert p (J' : Set (F →ₐ[k] Ω)) = (J : Set (F →ₐ[k] Ω)) := by
    rw [hJ', ← Finset.coe_insert, Finset.insert_erase hp]
  rw [hins] at e1
  -- the dimension of the quotient
  have hli := pts_linearIndependent hsym hw J' (by rw [hJ']; have := Finset.card_erase_le (s := J) (a := p); omega)
  have hrange : Set.range (fun j : J' => pts k w (j : F →ₐ[k] Ω)) = pts k w '' ↑J' := by
    ext y
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  have hU'dim : finrank Ω (Submodule.span Ω (pts k w '' ↑J')) = J'.card := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
  have hquot := (Submodule.span Ω (pts k w '' ↑J')).finrank_quotient_add_finrank
  rw [hU'dim, Module.finrank_fin_fun] at hquot
  have hJ'card : J'.card + 1 = J.card := Finset.card_erase_add_one hp
  -- the upper bound at level `u + 1`
  have hup := finrank_WJ_mul_le hsym hw hwW hW2 hd hr (u := u + 1) (by omega) J' (by omega) hpJ'
  rw [← h2_projSet_eq_WJ hsym hw J' hpJ' (by omega)] at hup
  -- the lower bound at level `u`
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  have hchain := h2_projSet_chain hsym hw hh2 hd J.card ∅ J (Finset.empty_subset J)
    (by rw [Finset.sdiff_empty]) (by omega)
  rw [h2_projSet_empty hsym hw, h2_pts_eq_finrank hsym hw hwW, hW2] at hchain
  omega

end Pts

end Castelnuovo.PtsC
