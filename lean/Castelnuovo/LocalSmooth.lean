import Castelnuovo.LocalOne

/-!
# Section 3: the marked point is smooth

Source: `linear_ranges.tex`, §3 "Localizing at evaluation": "By (inc), `dim S'^j ≥ jb + 1 −
(b − s + 1)`. If `𝒜_𝔪` were not normal, some `u` integral over it would lie outside, and the
elements `z^i u` would give `N` independent classes modulo `𝒜`; with `ℓ(jH) ≤ jb + 1` this
forces `N ≤ b − s + 1 < N`." Then the valuation ring of the point is the local ring itself.

* `IncBound` is the classical growth inequality (inc) of the Hilbert function of a curve
  (Castelnuovo; characteristic zero, uniform position), stated for the image of a function field
  under a linear system `U ⊆ L((z)_∞)` containing `1` and `z`.
* `inLoc_of_mem_rr` (the counting step): every `u ∈ L(j (z)_∞)` lies in the local ring
  `R_𝔪 = {a/t : χ(t) ≠ 0}`.
* `inLoc_of_mem_valuationSubring`: hence every element of the valuation ring of the point does
  (the valuation ring is the localization of the integral closure of `k[z]`, TauCeti).
-/

namespace Castelnuovo.LocalSmooth

open Module Polynomial TauCeti IntermediateField

/-- **Castelnuovo's growth inequality (inc)** (`linear_ranges.tex`, (inc)): for a nondegenerate
curve `Y ⊆ ℙ^r` of degree `e`, `h_Y(j) - h_Y(j-1) ≥ min(e, 1 + j(r-1))`. Here the curve is the
image of the function field `K` (constant field `k`) under a linear system `U ⊆ L((z)_∞)`
containing `1` and `z` and generating `K` (so the map is birational and has no base points:
`e = deg (z)_∞ = [K : k(z)]`, `r = dim U - 1`), and `h_Y(j) = dim U^j`. -/
def IncBound (k : Type) [Field k] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (hK : IsFunctionField k K), IsIntegrallyClosedIn k K →
    ∀ (z : Kˣ) (U : Submodule k K), (1 : K) ∈ U → (z : K) ∈ U →
      U ≤ riemannRochSpace (Divisor.poles hK z) →
      IntermediateField.adjoin k (U : Set K) = ⊤ →
      ∀ j : ℕ, 1 ≤ j →
        finrank k ↥(U ^ (j - 1)) + min (finrank k⟮(z : K)⟯ K) (1 + j * (finrank k U - 2)) ≤
          finrank k ↥(U ^ j)

variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]

theorem pow_le_pow_of_le {U L : Submodule k K} (h : U ≤ L) : ∀ n : ℕ, U ^ n ≤ L ^ n
  | 0 => le_rfl
  | n + 1 => by rw [pow_succ, pow_succ]; exact Submodule.mul_le.mpr fun a ha c hc => Submodule.mul_mem_mul (pow_le_pow_of_le h n ha) (h hc)

theorem pow_le_toSubmodule {U : Submodule k K} {S : Subalgebra k K}
    (h : U ≤ Subalgebra.toSubmodule S) : ∀ n : ℕ, U ^ n ≤ Subalgebra.toSubmodule S
  | 0 => by rw [pow_zero]; exact Submodule.one_le.mpr S.one_mem
  | n + 1 => by
    rw [pow_succ]
    exact (Submodule.mul_le.mpr fun a ha c hc => Submodule.mul_mem_mul (pow_le_toSubmodule h n ha) (h hc)).trans
      (Submodule.mul_le.mpr fun a ha c hc => S.mul_mem ha hc)

/-- From (inc): `dim U^{i+1} ≥ s + i b` once `b ≤ 2s - 3`. -/
theorem finrank_pow_ge (hinc : IncBound k) (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K) (z : Kˣ) (U : Submodule k K) (h1 : (1 : K) ∈ U)
    (hz : (z : K) ∈ U) (hUH : U ≤ riemannRochSpace (Divisor.poles hK z))
    (hgen : IntermediateField.adjoin k (U : Set K) = ⊤) (s : ℕ) (hsU : s ≤ finrank k U)
    (hb : finrank k⟮(z : K)⟯ K + 3 ≤ 2 * s) :
    ∀ i : ℕ, s + i * finrank k⟮(z : K)⟯ K ≤ finrank k ↥(U ^ (i + 1))
  | 0 => by rw [zero_mul, add_zero, zero_add, pow_one]; exact hsU
  | i + 1 => by
    have ih := finrank_pow_ge hinc hK hKk z U h1 hz hUH hgen s hsU hb i
    have h := hinc K hK hKk z U h1 hz hUH hgen (i + 1 + 1) (by omega)
    rw [show i + 1 + 1 - 1 = i + 1 by omega] at h
    have hm : 2 * (s - 2) ≤ (i + 1 + 1) * (finrank k U - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmin : min (finrank k⟮(z : K)⟯ K) (1 + (i + 1 + 1) * (finrank k U - 2)) =
        finrank k⟮(z : K)⟯ K := min_eq_left (by omega)
    rw [hmin] at h
    rw [add_mul, one_mul]
    generalize i * finrank k⟮(z : K)⟯ K = m at ih ⊢
    omega

/-- **Poles of integral elements**: a function integral over `k[z]` lies in `L(j (z)_∞)` for
some `j`. -/
theorem exists_mem_nsmul_poles (hK : IsFunctionField k K) (z : Kˣ) {u : K}
    (hu : u ∈ integralClosure (Algebra.adjoin k {(z : K)}) K) :
    ∃ j : ℕ, u ∈ riemannRochSpace (j • Divisor.poles hK z) := by
  set S : Set (Place k K) := {P | (z : K)⁻¹ ∈ P.integers}
  have hzS : (z : K)⁻¹ ∈ holomorphyRing S := mem_holomorphyRing_iff.mpr fun P hP => hP
  have hreg := (mem_integralClosure_adjoin_iff hK).mp hu
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_holomorphyRing hK hzS (z := u)
    (fun P _ hP => hreg P (by rwa [inv_inv] at hP))
  refine ⟨n, ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord hu0]
  intro P
  rw [AlgebraicGeometry.WeilDivisor.coeff_nsmul, Divisor.coeff_poles]
  have hz0 : (z : K) ≠ 0 := z.ne_zero
  by_cases hP : 0 ≤ P.ord (z : K)
  · rw [max_eq_right (by omega), mul_zero, neg_zero]
    exact P.mem_integers_iff_ord_nonneg.mp (hreg P (P.mem_integers_iff_ord_nonneg.mpr hP))
  · push_neg at hP
    rw [max_eq_left (by omega)]
    have hPS : P ∈ S := P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv]; omega)
    have h2 := P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp hn) P hPS)
    rw [P.ord_mul (pow_ne_zero _ (inv_ne_zero hz0)) hu0, P.ord_pow, P.ord_inv] at h2
    linarith

set_option maxHeartbeats 1000000 in
/-- **The counting step** (§3): every `u ∈ L(j₀ (z)_∞)` lies in the local ring at the point. -/
theorem inLoc_of_mem_rr (hinc : IncBound k) (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K)
    {R₀ : Type} [CommRing R₀] [Algebra k R₀] (φ : R₀ →ₐ[k] K) (χ : R₀ →ₐ[k] F)
    [FiniteDimensional k F] {x : F} (hxF : IntermediateField.adjoin k {x} = ⊤)
    (z₀ : R₀) (z : K) (hφz : φ z₀ = z) (hz : z ≠ 0) (htr : Transcendental k z) (hχz : χ z₀ = x)
    (U : Submodule k K) (hUR : U ≤ Subalgebra.toSubmodule φ.range)
    (h1U : (1 : K) ∈ U) (hzU : z ∈ U)
    (hUH : U ≤ riemannRochSpace (Divisor.poles hK (Units.mk0 z hz)))
    (hUgen : IntermediateField.adjoin k (U : Set K) = ⊤)
    (s : ℕ) (hsU : s ≤ finrank k U) (hsb : s ≤ finrank k⟮z⟯ K + 1)
    (hb : finrank k⟮z⟯ K + 3 ≤ 2 * s) (hsn : s ≤ finrank k F)
    (j₀ : ℕ) (u : K) (hu : u ∈ riemannRochSpace (j₀ • Divisor.poles hK (Units.mk0 z hz))) :
    ∃ t a : R₀, χ t ≠ 0 ∧ φ t * u = φ a := by
  classical
  by_contra hcon
  push_neg at hcon
  set H := Divisor.poles hK (Units.mk0 z hz) with hHdef
  set bb := finrank k⟮z⟯ K with hbbdef
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hcon 1 0 (by rw [map_one]; exact one_ne_zero) (by rw [mul_zero, map_zero])
  have hH0 : 0 ≤ H := Divisor.poles_nonneg hK _
  have hdegH : Divisor.degree H = (bb : ℤ) := Divisor.degree_poles hK (Units.mk0 z hz) htr
  set N := bb + 2 - s with hNdef
  set j := j₀ + N + 1 with hjdef
  -- `dim U^j ≥ s + (j-1) b`
  have hpow : s + (j - 1) * bb ≤ finrank k ↥(U ^ (j - 1 + 1)) :=
    finrank_pow_ge hinc hK hKk (Units.mk0 z hz) U h1U hzU hUH hUgen s hsU hb (j - 1)
  rw [show j - 1 + 1 = j by omega] at hpow
  -- `ℓ(jH) ≤ jb + 1`
  have hdimj : finrank k (riemannRochSpace (j • H)) ≤ j * bb + 1 := by
    have h := Divisor.dim_le_degree_posPart_add_one hK hKk (j • H)
    rw [Divisor.dim_def, posPart_of_nonneg (nsmul_nonneg hH0 j), map_nsmul, hdegH,
      nsmul_eq_mul] at h
    exact_mod_cast h
  haveI hFD : FiniteDimensional k (riemannRochSpace (j • H)) :=
    finiteDimensional_riemannRochSpace hK _
  -- `U^j ⊆ L(jH)` and `U^j ⊆ R`
  have hzH : z ∈ riemannRochSpace H := hUH hzU
  have hUj_L : U ^ j ≤ riemannRochSpace (j • H) :=
    (pow_le_pow_of_le hUH j).trans (riemannRochSpace_pow_le_riemannRochSpace_nsmul H j)
  have hUj_R : U ^ j ≤ Subalgebra.toSubmodule φ.range := pow_le_toSubmodule hUR j
  -- the polynomial multiples `p(z) u`, `deg p < N`
  let Ψ : k[X] →ₗ[k] K := (LinearMap.mulRight k u).comp (Polynomial.aeval z).toLinearMap
  have hΨ : Function.Injective Ψ := by
    intro p q hpq
    have h1 : aeval z p * u = aeval z q * u := hpq
    exact (transcendental_iff_injective.mp htr) (mul_right_cancel₀ hu0 h1)
  set W := (Polynomial.degreeLT k N).map Ψ with hWdef
  have hWfin : finrank k W = N := by
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ψ hΨ _),
      LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv k N), Module.finrank_fin_fun]
  -- `W ∩ U^j = 0`
  have hnat : (minpoly k x).natDegree = finrank k F := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k x), hxF,
      IntermediateField.finrank_top']
  have hdisj : W ⊓ U ^ j = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwW, hwU⟩
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hwW
    obtain ⟨a, ha⟩ := φ.mem_range.mp (hUj_R hwU)
    have hφp : aeval z p = φ (aeval z₀ p) := by rw [← hφz]; exact Polynomial.aeval_algHom_apply φ z₀ p
    have hcz : χ (aeval z₀ p) = 0 := by
      by_contra hne
      refine hcon _ a hne ?_
      rw [← hφp, ha]; rfl
    rw [← Polynomial.aeval_algHom_apply, hχz] at hcz
    have hp0 : p = 0 := by
      by_contra hp0
      have hdeg := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k x hp0 hcz)
      rw [Polynomial.mem_degreeLT] at hp
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
      omega
    rw [hp0, map_zero]
    exact Submodule.zero_mem _
  -- `W ⊆ L(jH)`
  have hW_L : W ≤ riemannRochSpace (j • H) := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hw
    have hpN : p.natDegree < N := by
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [natDegree_zero]; omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp)
    have hpz : aeval z p ∈ riemannRochSpace (N • H) := by
      rw [Polynomial.aeval_eq_sum_range' hpN]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      have hi' : i ≤ N := (Finset.mem_range.mp hi).le
      exact riemannRochSpace_mono (nsmul_le_nsmul_left hH0 hi')
        (riemannRochSpace_pow_le_riemannRochSpace_nsmul H i (Submodule.pow_mem_pow _ hzH i))
    have h := mul_mem_riemannRochSpace_add hpz hu
    refine riemannRochSpace_mono ?_ h
    rw [← add_nsmul]
    exact nsmul_le_nsmul_left hH0 (by omega)
  -- the count
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le hW_L
  haveI : FiniteDimensional k ↥(U ^ j) := Submodule.finiteDimensional_of_le hUj_L
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (U ^ j)
  rw [hdisj, finrank_bot, add_zero, hWfin] at hsup
  have hle : finrank k ↥(W ⊔ U ^ j) ≤ finrank k (riemannRochSpace (j • H)) :=
    Submodule.finrank_mono (sup_le hW_L hUj_L)
  have h3 : N + finrank k ↥(U ^ j) ≤ j * bb + 1 := by
    rw [← hsup]; exact hle.trans hdimj
  have hj : j * bb = (j - 1) * bb + bb := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show j - 1 + 1 = j by omega]
  rw [hj] at h3
  generalize (j - 1) * bb = m at hpow h3
  generalize finrank k ↥(U ^ j) = d at hpow h3
  omega

/-- **The valuation ring of the point is the local ring** (§3): given that every function
integral over `k[z]` lies in `R_𝔪`, so does every element of a valuation ring of `K` dominating
`R_𝔪` — it is the localization of the Dedekind domain `R_z` at the centre (TauCeti). -/
theorem inLoc_of_mem_valuationSubring (hK : IsFunctionField k K)
    {R₀ : Type} [CommRing R₀] (φ : R₀ →+* K) (χ : R₀ →+* F)
    (z : K) (htr : Transcendental k z)
    (B : ValuationSubring K) (hBtop : B ≠ ⊤) (hkB : ∀ c : k, algebraMap k K c ∈ B)
    (hzB : z ∈ B)
    (hunit : ∀ t, χ t ≠ 0 → φ t ≠ 0 ∧ (φ t)⁻¹ ∈ B)
    (hnon : ∀ a, χ a = 0 → φ a ∈ B.nonunits)
    (hO : ∀ o ∈ integralClosure (Algebra.adjoin k {z}) K, ∃ t a, χ t ≠ 0 ∧ φ t * o = φ a)
    (v : K) (hv : v ∈ B) : ∃ t a, χ t ≠ 0 ∧ φ t * v = φ a := by
  classical
  haveI := isDedekindDomain_integralClosure_adjoin hK z
  haveI := isFractionRing_integralClosure_adjoin hK htr
  set O := integralClosure (Algebra.adjoin k {z}) K
  set 𝔓 := Place.ofValuationSubring hK hkB hBtop
  have hint : 𝔓.integers = B := Place.integers_ofValuationSubring hK hkB hBtop
  have hzP : z ∈ 𝔓.integers := hint ▸ hzB
  have hR : ∀ r : O, algebraMap O K r ∈ 𝔓.integers := fun r =>
    𝔓.mem_integers_of_isIntegral_adjoin hzP r.2
  have heq := 𝔓.valuationSubringAtPrime_eq_integers hR
  have hv' : v ∈ IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K (𝔓.center hR) := by
    rw [heq, hint]; exact hv
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (𝔓.center hR).asIdeal.primeCompl
    (⟨v, hv'⟩ : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K (𝔓.center hR))
  have hnd' : v * algebraMap O K (d : O) = algebraMap O K n := by
    have := congrArg Subtype.val hnd
    rw [IsScalarTower.algebraMap_apply O
        (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K (𝔓.center hR)) K,
      IsScalarTower.algebraMap_apply O
        (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K (𝔓.center hR)) K]
    exact this
  -- `d` is a unit at the point
  have hdval : 𝔓.valuation (algebraMap O K (d : O)) = 1 := by
    have h1 := 𝔓.mem_integers_iff.mp (hR d)
    have h2 : ¬ 𝔓.valuation (algebraMap O K (d : O)) < 1 := fun h =>
      d.property ((Place.mem_center_asIdeal 𝔓 hR).mpr h)
    exact le_antisymm h1 (not_lt.mp h2)
  have hd0 : algebraMap O K (d : O) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdval; exact zero_ne_one hdval
  have hdinv : (algebraMap O K (d : O))⁻¹ ∈ B := by
    rw [← hint, 𝔓.mem_integers_iff, map_inv₀, hdval, inv_one]
  have hdB : algebraMap O K (d : O) ∈ B := hint ▸ hR d
  obtain ⟨t₁, a₁, ht₁, h₁⟩ := hO _ (d : O).property
  obtain ⟨t₂, a₂, ht₂, h₂⟩ := hO _ n.property
  -- `χ(a₁) ≠ 0`
  have ha₁ : χ a₁ ≠ 0 := by
    intro h0
    rcases (B.mem_nonunits_iff_or).mp (hnon a₁ h0) with h | h
    · obtain ⟨hφt, -⟩ := hunit t₁ ht₁
      have h₁' : φ t₁ * ((d : O) : K) = φ a₁ := h₁
      rw [h] at h₁'
      exact mul_ne_zero hφt hd0 h₁'
    · apply h
      obtain ⟨hφt, hinvt⟩ := hunit t₁ ht₁
      have h₁' : φ t₁ * algebraMap O K (d : O) = φ a₁ := h₁
      rw [← h₁', mul_inv]
      exact B.mul_mem _ _ hinvt hdinv
  refine ⟨a₁ * t₂, a₂ * t₁, by rw [map_mul]; exact mul_ne_zero ha₁ ht₂, ?_⟩
  have h₁' : φ t₁ * algebraMap O K (d : O) = φ a₁ := h₁
  have h₂' : φ t₂ * algebraMap O K n = φ a₂ := h₂
  rw [map_mul, map_mul, ← h₁', ← h₂', ← hnd']
  ring

end Castelnuovo.LocalSmooth
