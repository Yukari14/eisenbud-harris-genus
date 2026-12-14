import Castelnuovo.EnlargeLift
import Castelnuovo.Mix

/-!
# Lemma `enlarge`

Source: `linear_ranges.tex`, Section 4, Lemma `enlarge`.

Setting (function-field form). `F / k` is a function field with all places of degree one.
`P_0, …, P_{d−1}` are distinct marked places. `S ≤ W ≤ k^d` are the coordinate spaces
(`dim W = r + 1`, `codim_W S = c ≥ 1`, `dim SW ≤ 2r + 1 + λ`, `2c + λ < r`). The
`S`-coordinates are given on the curve by a linear map `σ : S → L(G)` with `σ(u)(P_i) = u_i`
(`G` effective of degree `e`, off the marks), and `σ(S)` is birational.

Conclusion: the `W`-coordinates are given on the curve by a linear map `τ : W → F` extending `σ`
with `τ(t)(P_i) = t_i`, whose image lies in `L(G')` for a divisor `G'` of degree at most
`r + c + λ`.

Inputs kept as hypotheses (classical, as in the README):
* `hgal` — the paper's "the final lift is unique, hence Galois invariant; its intrinsic
  maximum defect is invariant under the transitive action on the marks": the maximum defect of
  a lift of defect degree `≤ 3e` has the same coefficient at every mark;
* `hzW` — linear general position of the marked points for `W`;
* `UniformSections` — a general hyperplane section of a birational system consists of distinct
  points in uniform position (characteristic zero, Harris).
-/

namespace Castelnuovo.Enlarge

open Module TauCeti WithZero AlgebraicGeometry
open scoped Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {d : ℕ} {P : Fin d → Place k F}

/-- The ratios of the elements of `U` generate `F`: `U` defines a birational map. -/
def Birational (U : Submodule k F) : Prop :=
  ∃ u0 ∈ U, u0 ≠ 0 ∧ IntermediateField.adjoin k ((fun u => u / u0) '' (U : Set F)) = ⊤

/-- **Uniform position of a general hyperplane section** (classical; characteristic zero). For a
birational subsystem `U ⊆ V` and the exact pole divisor `G` of `V`, some `f ∈ V` cuts out
`deg G` distinct places off `G`, where the restrictions of `U` and `V` separate as many points
as their ranks allow. -/
def UniformSections (hF : IsFunctionField k F) : Prop :=
  ∀ (U V : Submodule k F) (G : Divisor k F), U ≤ V → Birational U →
    IsLeast {D | V ≤ riemannRochSpace D} G →
    ∃ f ∈ V, ∃ hf0 : f ≠ 0, ∃ Q : Fin (Divisor.degree G).toNat → Place k F,
      ∃ hQd : ∀ j, (Q j).degree = 1,
        Function.Injective Q ∧ zeroDiv hF G hf0 = marked Q Finset.univ ∧
        (∀ j, G.coeff (Q j) = 0) ∧
        Separates (evalOn Q hQd U) (min (finrank k U) (finrank k V - 1) - 1) ∧
        Separates (evalOn Q hQd V) (finrank k V - 2)

/-- The exact pole divisor of a nonzero system exists. -/
theorem exists_least_pole (hF : IsFunctionField k F) {V : Submodule k F} (hV : V ≠ ⊥)
    {D0 : Divisor k F} (hD0 : V ≤ riemannRochSpace D0) :
    ∃ G, IsLeast {D | V ≤ riemannRochSpace D} G := by
  have hnn : ∀ D, V ≤ riemannRochSpace D → 0 ≤ Divisor.degree D := by
    intro D hD
    by_contra hneg
    push Not at hneg
    rw [riemannRochSpace_eq_bot_of_degree_neg hF hneg] at hD
    exact hV (eq_bot_iff.mpr hD)
  have hexn : ∃ n : ℕ, ∃ D, V ≤ riemannRochSpace D ∧ Divisor.degree D = n :=
    ⟨(Divisor.degree D0).toNat, D0, hD0, (Int.toNat_of_nonneg (hnn D0 hD0)).symm⟩
  obtain ⟨D, hD, hDn⟩ := Nat.find_spec hexn
  refine ⟨D, hD, fun D' hD' => ?_⟩
  have hinf : V ≤ riemannRochSpace (D ⊓ D') := by
    rw [riemannRochSpace_inf]; exact le_inf hD hD'
  have hmin := Nat.find_min' hexn ⟨D ⊓ D', hinf, (Int.toNat_of_nonneg (hnn _ hinf)).symm⟩
  have h1 := Divisor.degree_le_of_le (inf_le_left : D ⊓ D' ≤ D)
  have h2 := hnn _ hinf
  have heq := Divisor.eq_of_le_of_degree_eq hF (inf_le_left : D ⊓ D' ≤ D) (by omega)
  exact inf_eq_left.mp heq

/-- A symmetric defect of degree `< d` misses every mark. -/
theorem coeff_marks_eq_zero (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P)
    {R : Divisor k F} (hR0 : 0 ≤ R) (hRd : Divisor.degree R < d)
    (hsym : ∀ i j, R.coeff (P i) = R.coeff (P j)) : ∀ i, R.coeff (P i) = 0 := by
  intro i
  have h0 : 0 ≤ R.coeff (P i) := by simpa using WeilDivisor.coeff_le_coeff hR0 (P i)
  by_contra hne
  have h1 : ∀ j, 1 ≤ R.coeff (P j) := fun j => by rw [hsym j i]; omega
  have hle : marked P Finset.univ ≤ R := by
    rw [WeilDivisor.le_iff]
    intro Q
    by_cases hQ : ∃ j, P j = Q
    · obtain ⟨j, rfl⟩ := hQ
      rw [coeff_marked_of_mem P hP (Finset.mem_univ j)]
      exact h1 j
    · push Not at hQ
      rw [coeff_marked_of_forall_ne P (fun j _ => hQ j)]
      simpa using WeilDivisor.coeff_le_coeff hR0 Q
  have := Divisor.degree_le_of_le hle
  rw [degree_marked P hdeg, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The value vector of a function is unique when the defect misses the marks. -/
theorem Fits.vec_eq {D R : Divisor k F} {f : F} {t t' : Fin d → k}
    (hRP : ∀ i, R.coeff (P i) = 0) (h : Fits P D R f t) (h' : Fits P D R f t') : t = t' := by
  funext i
  by_contra hne
  have hlt : (P i).valuation (algebraMap k F (t i - t' i)) < 1 := by
    have e : algebraMap k F (t i - t' i) =
        (f - algebraMap k F (t' i)) - (f - algebraMap k F (t i)) := by rw [map_sub]; ring
    rw [e]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · refine (h'.2 i).trans_lt ?_
      rw [hRP i, ← exp_zero, exp_lt_exp]; norm_num
    · refine (h.2 i).trans_lt ?_
      rw [hRP i, ← exp_zero, exp_lt_exp]; norm_num
  rw [val_const_eq_one _ (sub_ne_zero.mpr hne)] at hlt
  exact lt_irrefl _ hlt

/-- A lift with defect missing the marks is injective. -/
theorem injective_of_fits {D R : Divisor k F} (hRP : ∀ i, R.coeff (P i) = 0)
    {τ : (Fin d → k) →ₗ.[k] F} (hτ : FitsOn P D R τ) : Function.Injective τ.toFun := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro t ht
  rw [LinearMap.mem_ker] at ht
  have h1 := hτ t
  have h2 : Fits P D R (τ t) 0 := by
    have : τ t = 0 := ht
    rw [this]; exact fits_zero D R
  have := Fits.vec_eq hRP h1 h2
  exact (Submodule.mem_bot k).mpr (Subtype.ext this)

/-- **Product relations hold on the curve.** `dim σ(S)·τ(W) ≤ dim SW`. -/
theorem finrank_range_mul_le (hF : IsFunctionField k F) (hdeg : ∀ Q : Place k F, Q.degree = 1)
    (hP : Function.Injective P) {G R : Divisor k F} (hR0 : 0 ≤ R)
    (hGP : ∀ i, G.coeff (P i) = 0) (hRP : ∀ i, R.coeff (P i) = 0)
    {σ τ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ) (hτ : FitsOn P G R τ)
    (hdd : 2 * Divisor.degree G + Divisor.degree R < d) :
    finrank k ↥(LinearMap.range σ.toFun * LinearMap.range τ.toFun) ≤
      finrank k ↥(σ.domain * τ.domain) := by
  set X := LinearMap.range σ.toFun * LinearMap.range τ.toFun with hX
  have hGG : ∀ i, (G + G).coeff (P i) = 0 := fun i => by
    rw [WeilDivisor.coeff_add, hGP i]; rfl
  have hvec : ∀ x ∈ X, ∃ w, w ∈ σ.domain * τ.domain ∧ Fits P (G + G) R x w := by
    intro x hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_)
      (fun x y ⟨w, hw, hf⟩ ⟨w', hw', hf'⟩ => ⟨w + w', Submodule.add_mem _ hw hw', hf.add hf'⟩)
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp ha
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hb
    refine ⟨(u : Fin d → k) * t, Submodule.mul_mem_mul u.2 t.2, ?_⟩
    have := (hσ u).mul le_rfl hR0 (hτ t)
    rwa [zero_add] at this
  choose E hEmem hEfit using fun x : X => hvec x x.2
  have hadd : ∀ x y : X, E (x + y) = E x + E y := fun x y =>
    Fits.vec_eq hRP (hEfit (x + y)) ((hEfit x).add (hEfit y))
  have hsmul : ∀ (c : k) (x : X), E (c • x) = c • E x := fun c x =>
    Fits.vec_eq hRP (hEfit (c • x)) ((hEfit x).smul c)
  let E' : X →ₗ[k] ↥(σ.domain * τ.domain) :=
    { toFun := fun x => ⟨E x, hEmem x⟩
      map_add' := fun x y => Subtype.ext (hadd x y)
      map_smul' := fun c x => Subtype.ext (hsmul c x) }
  have hinj : Function.Injective E' := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hE0 : E x = 0 := congrArg Subtype.val hx
    have h1 := hEfit x
    rw [hE0] at h1
    have := Fits.eq hF hdeg hP hGG h1 (fits_zero (P := P) (G + G) R) (by
      rw [sup_idem, map_add]; omega)
    exact (Submodule.mem_bot k).mpr (Subtype.ext this)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **Lemma `enlarge`.** -/
theorem enlarge [IsAlgClosed k] (hF : IsFunctionField k F)
    (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    (hbir : Birational (LinearMap.range σ.toFun))
    {W : Submodule k (Fin d → k)} (hSW' : σ.domain ≤ W)
    {r c lam : ℕ} (hc : 1 ≤ c) (hS : finrank k σ.domain + c = r + 1)
    (hW : finrank k W = r + 1)
    (hSW : finrank k ↥(σ.domain * W) ≤ 2 * r + 1 + lam) (hcl : 2 * c + lam < r)
    (hzW : ∀ w ∈ W, w ≠ 0 → (zeroSet w).card ≤ r) (her : e + r < d) (hd7 : 7 * e < d)
    (hgal : ∀ τ : (Fin d → k) →ₗ.[k] F, σ ≤ τ → τ.domain = W → ∀ R : Divisor k F,
      IsLeast {R | 0 ≤ R ∧ FitsOn P G R τ} R → Divisor.degree R ≤ 3 * e →
      ∀ i j, R.coeff (P i) = R.coeff (P j))
    (hUS : UniformSections hF) :
    ∃ τ : (Fin d → k) →ₗ.[k] F, σ ≤ τ ∧ τ.domain = W ∧
      (∀ t : τ.domain, ∀ i,
        (P i).valuation (τ t - algebraMap k F ((t : Fin d → k) i)) < 1) ∧
      ∃ G' : Divisor k F, LinearMap.range τ.toFun ≤ riemannRochSpace G' ∧
        Divisor.degree G' ≤ r + c + lam := by
  obtain ⟨τ, hστ, hτW, R, hR, hRd⟩ :=
    exists_lift hF hdeg hP hGP he hσ hSW' hS hW hSW hcl hzW her hd7
  have hRP := coeff_marks_eq_zero hdeg hP hR.1.1 (by omega) (hgal τ hστ hτW R hR hRd)
  have hτfit := hR.1.2
  refine ⟨τ, hστ, hτW, fun t i => ?_, ?_⟩
  · refine ((hτfit t).2 i).trans_lt ?_
    rw [hRP i, ← exp_zero, exp_lt_exp]; norm_num
  -- the two systems on the curve
  set U := LinearMap.range σ.toFun with hU
  set V := LinearMap.range τ.toFun with hV
  have hUV : U ≤ V := by
    rintro x ⟨u, rfl⟩
    exact ⟨⟨u, hστ.1 u.2⟩, (hστ.2 rfl).symm⟩
  have hVle : V ≤ riemannRochSpace (G + R) := by
    rintro x ⟨t, rfl⟩
    exact (hτfit t).1
  have hU0 : U ≠ ⊥ := by
    obtain ⟨u0, hu0, hu00, -⟩ := hbir
    intro h; rw [h] at hu0; exact hu00 ((Submodule.mem_bot k).mp hu0)
  have hV0 : V ≠ ⊥ := fun h => hU0 (eq_bot_iff.mpr (h ▸ hUV))
  obtain ⟨G', hG'⟩ := exists_least_pole hF hV0 hVle
  refine ⟨G', hG'.1, ?_⟩
  obtain ⟨f, hfV, hf0, Q, hQd, hQ, hD, hQG, hUa, hVb⟩ := hUS U V G' hUV hbir hG'
  have hmix := mix hF hQ hQd hUV hG'.1 hQG hfV hf0 hD hUa hVb
  -- dimensions
  have hRP0 : ∀ i, (0 : Divisor k F).coeff (P i) = 0 := fun i => WeilDivisor.coeff_zero _
  have hUdim : finrank k U = finrank k σ.domain :=
    LinearMap.finrank_range_of_inj (injective_of_fits hRP0 hσ)
  haveI : FiniteDimensional k τ.domain := by rw [hτW]; infer_instance
  have hVdim : finrank k V = r + 1 := by
    rw [LinearMap.finrank_range_of_inj (injective_of_fits hRP hτfit), hτW, hW]
  have hprod := finrank_range_mul_le hF hdeg hP hR.1.1 hGP hRP hσ hτfit (by rw [he]; omega)
  have hdomW : finrank k ↥(σ.domain * τ.domain) = finrank k ↥(σ.domain * W) := by rw [hτW]
  rw [hdomW] at hprod
  have hG'nn : 0 ≤ Divisor.degree G' := by
    by_contra hneg
    push Not at hneg
    have : V ≤ riemannRochSpace G' := hG'.1
    rw [riemannRochSpace_eq_bot_of_degree_neg hF hneg] at this
    exact hV0 (eq_bot_iff.mpr this)
  have hmin : min (finrank k U) (finrank k V - 1) = finrank k U := by
    rw [hUdim, hVdim]; apply min_eq_left; omega
  rw [hmin, hUdim, hVdim] at hmix
  have hs1 : 1 ≤ finrank k ↥σ.domain := by omega
  have hab : finrank k ↥σ.domain - 1 + (r + 1 - 2) + 1 = finrank k ↥σ.domain + r - 1 := by
    omega
  rw [hab] at hmix
  have hmix' := hmix.trans (hprod.trans hSW)
  rcases le_total (Divisor.degree G').toNat (finrank k ↥σ.domain + r - 1) with h | h
  · rw [min_eq_left h] at hmix'
    have := Int.toNat_of_nonneg hG'nn
    omega
  · rw [min_eq_right h] at hmix'
    omega

end Castelnuovo.Enlarge
