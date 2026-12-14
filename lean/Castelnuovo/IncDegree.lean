import Castelnuovo.PtsEnd
import Castelnuovo.TerminalLemma
import Castelnuovo.UPT

/-!
# The degree of a curve through the points, below the Bézout bound

`eh_large_ranges.tex`, proof of Theorem A, the case `j ≤ 4` (the "Degree" paragraph of the
incidence theorem). Let `D` be a curve through the symmetric point `Γ` (a `CurveThrough`), with
least pole divisor `G₀` of degree `e₀`.

* For `i e₀ < d` the evaluation of `V^i` at the point is injective (Bézout), so
  `h_D(i) = h_Γ(i)` (`finrank_pow_eq`).
* A general element `z` of the coordinate space has pole divisor exactly `G₀`
  (`exists_poles_eq`), so the growth inequality (inc) applies to the coordinate space itself.
* Hence `h_Γ(j) − h_Γ(j−1) ≥ min(e₀, 1 + j(r − 1))`; when the increment `s` is below
  `1 + j(r − 1)` this gives `e₀ ≤ s` (`curveThrough_le_increment`).
-/

namespace Castelnuovo.IncDegree

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.PtsA
  Castelnuovo.PtsEnd Castelnuovo.LocalSmooth IntermediateField

open scoped Classical

variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]

/-- **Bézout at a place of large degree**, for `n • G`. -/
theorem eq_zero_of_vanish_nsmul (hK : IsFunctionField k K) {G : Divisor k K} (hG0 : 0 ≤ G)
    (𝔓 : Place k K) {n : ℕ} (hdeg : (n : ℤ) * Divisor.degree G < 𝔓.degree) {f : K}
    (hf : f ∈ riemannRochSpace (n • G)) (hf𝔓 : 𝔓.valuation f < 1) : f = 0 := by
  by_contra hf0
  set c : ℤ := (n • G).coeff 𝔓 + 1
  set D' : Divisor k K := n • G - c • WeilDivisor.ofPoint 𝔓
  have hc : 1 ≤ c := by
    have : 0 ≤ (n • G).coeff 𝔓 := by
      rw [WeilDivisor.coeff_nsmul]
      have := hG0 𝔓
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      exact mul_nonneg (Nat.cast_nonneg _) this
    omega
  have hmem : f ∈ riemannRochSpace D' := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
    intro Q
    by_cases hQ : Q = 𝔓
    · subst hQ
      have hpos := (Q.valuation_lt_one_iff_ord_pos hf0).mp hf𝔓
      have hD : D'.coeff Q = -1 := by
        simp only [D', WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_self, c]
        ring
      rw [hD]; omega
    · have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf Q
      have hD : D'.coeff Q = (n • G).coeff Q := by
        simp only [D', WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne hQ]
        ring
      rw [hD]; exact h1
  have hdeg' : Divisor.degree D' < 0 := by
    have e1 : Divisor.degree D' = (n : ℤ) * Divisor.degree G - c * 𝔓.degree := by
      simp only [D', map_sub, map_zsmul, map_nsmul, Divisor.degree_ofPoint, smul_eq_mul,
        nsmul_eq_mul]
    have : (1 : ℤ) * 𝔓.degree ≤ c * 𝔓.degree :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    rw [e1]
    linarith
  have := TauCeti.riemannRochSpace_eq_bot_of_degree_neg hK hdeg'
  rw [this] at hmem
  exact hf0 ((Submodule.mem_bot k).mp hmem)

/-- The inclusion of the valuation ring as a `k`-algebra map. -/
noncomputable def incl (𝔓 : Place k K) : 𝔓.integers →ₐ[k] K := IsScalarTower.toAlgHom k _ K

theorem incl_injective (𝔓 : Place k K) : Function.Injective (incl 𝔓) :=
  fun _ _ h => Subtype.ext h

/-- **`h_D(i) = h_Γ(i)` below the Bézout bound.** If the lifted coordinate space `V` has least
pole divisor `G₀` not meeting the point, and `i · deg G₀ < deg 𝔓`, then `dim V^i = dim W^i`. -/
theorem finrank_pow_eq [FiniteDimensional k F] (hK : IsFunctionField k K) {𝔓 : Place k K}
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) {W : Submodule k F} {L : W →ₗ[k] K}
    (hLρ : ∀ w : W, ∃ h : L w ∈ 𝔓.integers, ρ ⟨L w, h⟩ = w) {G₀ : Divisor k K} (hG0 : 0 ≤ G₀)
    (hLG : LinearMap.range L ≤ riemannRochSpace G₀) {i : ℕ}
    (hi : 1 ≤ i) (hdeg : (i : ℤ) * Divisor.degree G₀ < 𝔓.degree) :
    finrank k ↥(LinearMap.range L ^ i) = finrank k ↥(W ^ i) := by
  set V := LinearMap.range L with hVdef
  set ι := incl 𝔓
  set Vint : Submodule k 𝔓.integers := Submodule.comap ι.toLinearMap V with hVint
  -- every element of `V` is integral at `𝔓`
  have hint : ∀ x ∈ V, x ∈ 𝔓.integers := by
    rintro _ ⟨w, rfl⟩
    exact (hLρ w).1
  have hmapV : Submodule.map ι.toLinearMap Vint = V := by
    apply le_antisymm
    · exact Submodule.map_comap_le _ _
    · intro x hx
      exact ⟨⟨x, hint x hx⟩, hx, rfl⟩
  have hmapW : Submodule.map ρ.toLinearMap Vint = W := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hy
      obtain ⟨h, hρ⟩ := hLρ w
      have : y = ⟨L w, h⟩ := Subtype.ext hw.symm
      subst this
      simp only [AlgHom.toLinearMap_apply]
      rw [hρ]
      exact w.2
    · intro w hw
      obtain ⟨h, hρ⟩ := hLρ ⟨w, hw⟩
      exact ⟨⟨L ⟨w, hw⟩, h⟩, ⟨⟨w, hw⟩, rfl⟩, hρ⟩
  have hVi : Submodule.map ι.toLinearMap (Vint ^ i) = V ^ i := by
    rw [Submodule.map_pow, hmapV]
  have hWi : Submodule.map ρ.toLinearMap (Vint ^ i) = W ^ i := by
    rw [Submodule.map_pow, hmapW]
  -- `ρ` is injective on `Vint^i`
  have hVpow : V ^ i ≤ riemannRochSpace (i • G₀) := pow_le_riemannRochSpace hLG hi
  have hinj : Function.Injective (ρ.toLinearMap.domRestrict (Vint ^ i)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ hx0
    rw [Submodule.mem_bot]
    have hzero : ρ x = 0 := hx0
    have hmax : x ∈ IsLocalRing.maximalIdeal 𝔓.integers := by
      rw [← ker_eq_maximalIdeal hρ]; exact hzero
    have hlt := (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp hmax
    have hxV : ι x ∈ V ^ i := by rw [← hVi]; exact ⟨x, hx, rfl⟩
    have h0 := eq_zero_of_vanish_nsmul hK hG0 𝔓 hdeg (hVpow hxV) hlt
    apply Subtype.ext
    exact Subtype.ext h0
  have h1 : finrank k ↥(W ^ i) = finrank k ↥(Vint ^ i) := by
    rw [← hWi, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
  have h2 : finrank k ↥(V ^ i) = finrank k ↥(Vint ^ i) := by
    rw [← hVi]
    exact (Submodule.equivMapOfInjective _ (incl_injective 𝔓) _).finrank_eq.symm
  rw [h1, h2]

/-- **A general element has the least pole divisor.** Over an infinite field, some element of
`V` has pole divisor exactly the least pole divisor `G ≠ 0` of `V`. -/
theorem exists_poles_eq [Infinite k] (hK : IsFunctionField k K) {V : Submodule k K}
    {G : Divisor k K} (hG : IsLeast {D | V ≤ riemannRochSpace D} G) (hG0 : 0 ≤ G) (hGne : G ≠ 0) :
    ∃ z : Kˣ, (z : K) ∈ V ∧ Divisor.poles hK z = G := by
  set S := G.support with hS
  let p : S → Submodule k V := fun P =>
    Submodule.comap V.subtype (riemannRochSpace (G - WeilDivisor.ofPoint (P : Place k K)))
  have hp : ∀ P, p P ≠ ⊤ := by
    intro P htop
    obtain ⟨v, hvV, hv0, hvP⟩ := PtsB.exists_attains hG (P : Place k K)
    have hmem : (⟨v, hvV⟩ : V) ∈ p P := htop ▸ Submodule.mem_top
    have h := (mem_riemannRochSpace_iff_neg_le_ord hv0).mp hmem (P : Place k K)
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at h
    omega
  have hcard : (Finset.univ : Finset S).card < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _
  have hss := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp hcard
  obtain ⟨v, -, hvnot⟩ := Set.exists_of_ssubset hss
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe, not_exists] at hvnot
  have hSne : S.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; exact hGne
  obtain ⟨P₀, hP₀⟩ := hSne
  have hv0 : (v : K) ≠ 0 := by
    intro h0
    apply hvnot ⟨P₀, hP₀⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, h0]
    exact zero_mem _
  have hvG := hG.1 v.2
  refine ⟨Units.mk0 (v : K) hv0, v.2, ?_⟩
  ext Q
  show (Divisor.poles hK (Units.mk0 (v : K) hv0)).coeff Q = G.coeff Q
  rw [Divisor.coeff_poles, Units.val_mk0]
  have hge := (mem_riemannRochSpace_iff_neg_le_ord hv0).mp hvG Q
  have hQ0 : 0 ≤ G.coeff Q := by
    change 0 ≤ G Q
    simpa using hG0 Q
  by_cases hQ : Q ∈ S
  · have hnot := hvnot ⟨Q, hQ⟩
    have hlt : Q.ord (v : K) < -G.coeff Q + 1 := by
      by_contra hc
      push Not at hc
      apply hnot
      rw [Submodule.mem_comap, Submodule.subtype_apply, mem_riemannRochSpace_iff_neg_le_ord hv0]
      intro Q'
      by_cases hQ' : Q' = Q
      · subst hQ'
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ', sub_zero]
        exact (mem_riemannRochSpace_iff_neg_le_ord hv0).mp hvG Q'
    omega
  · have hz : G.coeff Q = 0 := by
      change G Q = 0
      simpa [hS, Finsupp.mem_support_iff] using hQ
    omega

/-- **Theorem A, the case `j ≤ 4`.** Let `W` (with `1 ∈ W`, `dim W = r + 1`) be the coordinate
space of the symmetric point, `j ≥ 2`, and `s = h_Γ(j) − h_Γ(j − 1) < 1 + j(r − 1)`. A curve
through the point of degree `e` with `je < d` has degree at most `s`. -/
theorem curveThrough_le_increment [CharZero k] [FiniteDimensional k F] (hinc : IncBound k)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r e j s : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hj : 2 ≤ j) (hs : finrank k ↥(W ^ j) = finrank k ↥(W ^ (j - 1)) + s)
    (hsr : s < 1 + j * (r - 1)) (hcur : CurveThrough W h1 e) (hje : j * e < finrank k F) :
    CurveThrough W h1 s := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  set V : Submodule k K := LinearMap.range L with hVdef
  have h1V : (1 : K) ∈ V := ⟨⟨1, h1⟩, hL1⟩
  have hV0 : V ≠ ⊥ := fun h0 => one_ne_zero ((Submodule.mem_bot k).mp (h0 ▸ h1V))
  have hVG : V ≤ riemannRochSpace G := by rintro _ ⟨s, rfl⟩; exact hLG s
  obtain ⟨G₀, hG₀⟩ := exists_least_pole hK hV0 hVG
  have hG₀nn : 0 ≤ G₀ := PtsB.nonneg_of_one_mem (hG₀.1 h1V)
  have hLinj : Function.Injective L := by
    intro a b hab
    obtain ⟨ha, hρa⟩ := hLρ a
    obtain ⟨hb, hρb⟩ := hLρ b
    apply Subtype.ext
    rw [← hρa, ← hρb]
    congr 1
    exact Subtype.ext hab
  have hV1 : finrank k V = r + 1 := by
    rw [hVdef, LinearMap.finrank_range_of_inj hLinj, hW]
  have hdimG₀ : ((r + 1 : ℕ) : ℤ) ≤ Divisor.degree G₀ + 1 := by
    have h1 := Divisor.dim_le_degree_posPart_add_one hK hKk G₀
    rw [posPart_eq_self.mpr hG₀nn] at h1
    have h2 : finrank k V ≤ Divisor.dim G₀ := by
      haveI := finiteDimensional_riemannRochSpace hK G₀
      exact Submodule.finrank_mono hG₀.1
    rw [hV1] at h2
    have : ((r + 1 : ℕ) : ℤ) ≤ (Divisor.dim G₀ : ℤ) := by exact_mod_cast h2
    linarith
  have hdegG₀ : Divisor.degree G₀ ≤ (e : ℤ) :=
    (Divisor.degree_le_of_le (hG₀.2 hVG)).trans hdegG
  have hG₀ne : G₀ ≠ 0 := by
    intro h0; rw [h0, Divisor.degree_zero] at hdimG₀; push_cast at hdimG₀; omega
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨z, hzV, hz⟩ := exists_poles_eq hK hG₀ hG₀nn hG₀ne
  -- `z` is transcendental: an algebraic element is a constant and has no poles
  have htr : ¬ IsAlgebraic k (z : K) := by
    intro halg
    obtain ⟨c, hc⟩ := hKk.isIntegral_iff.mp halg.isIntegral
    apply hG₀ne
    rw [← hz]
    ext Q
    rw [Divisor.coeff_poles, ← hc, Place.ord_algebraMap]
    simp
  have hdegz : (finrank k⟮(z : K)⟯ K : ℤ) = Divisor.degree G₀ := by
    rw [← Divisor.degree_poles hK z htr, hz]
  have hgenV : IntermediateField.adjoin k (V : Set K) = ⊤ := by
    rw [hVdef, LinearMap.coe_range]; exact hgen
  have hinc' := hinc K hK hKk z V h1V hzV (by rw [hz]; exact hG₀.1) hgenV j (by omega)
  have hd : (𝔓.degree : ℤ) = finrank k F := by rw [degree_eq_of_surjective hρ]
  have hVj : finrank k ↥(V ^ j) = finrank k ↥(W ^ j) :=
    finrank_pow_eq hK hρ hLρ hG₀nn hG₀.1 (by omega) (by
      rw [hd]
      have : (j : ℤ) * Divisor.degree G₀ ≤ (j : ℤ) * e :=
        mul_le_mul_of_nonneg_left hdegG₀ (by omega)
      have : ((j * e : ℕ) : ℤ) < finrank k F := by exact_mod_cast hje
      push_cast at this
      linarith)
  have hVj1 : finrank k ↥(V ^ (j - 1)) = finrank k ↥(W ^ (j - 1)) :=
    finrank_pow_eq hK hρ hLρ hG₀nn hG₀.1 (by omega) (by
      rw [hd]
      have : ((j - 1 : ℕ) : ℤ) * Divisor.degree G₀ ≤ (j : ℤ) * e := by
        have h0 : (0 : ℤ) ≤ Divisor.degree G₀ := by omega
        have : ((j - 1 : ℕ) : ℤ) ≤ j := by omega
        nlinarith
      have : ((j * e : ℕ) : ℤ) < finrank k F := by exact_mod_cast hje
      push_cast at this
      linarith)
  rw [hVj, hVj1, hV1, hs] at hinc'
  have hmin : min (finrank k⟮(z : K)⟯ K) (1 + j * (r + 1 - 2)) ≤ s := by omega
  have hrr : r + 1 - 2 = r - 1 := by omega
  rw [hrr] at hmin
  have hes : finrank k⟮(z : K)⟯ K ≤ s := by
    rcases le_total (finrank k⟮(z : K)⟯ K) (1 + j * (r - 1)) with h | h
    · rwa [min_eq_left h] at hmin
    · rw [min_eq_right h] at hmin; omega
  refine ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G₀, hρ, hL1, hLρ, hgen, ?_,
    fun w => hG₀.1 ⟨w, rfl⟩⟩
  rw [← hdegz]
  exact_mod_cast hes

end Castelnuovo.IncDegree
