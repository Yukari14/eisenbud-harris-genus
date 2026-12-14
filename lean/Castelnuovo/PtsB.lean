import Castelnuovo.UPT

/-!
# Theorem `pts`, case (B): the Veronese branch

Source: `linear_ranges.tex`, §4, "The derivative step", first case. If `W³ = aW² + bW²` for some
`a, b ∈ W`, then `W⁴ = aW³ + bW³`, so each rank increment after `W²` is at most `r + γ`. The points
in their quadratic Veronese embedding (coordinates `W²`, dimension `R = 2r + γ`) then have excess
`η = h(4) − 1 − 2R ≤ γ`, and part (A) gives a curve of degree at most `R + η` through them. Its
degree is less than `d/2`, so it lies on all Veronese quadrics and descends to a curve of degree at
most `(R + η)/2 ≤ r + γ` for `W`.

In function-field form the descent is short: the lift `L` of `W²` restricts to a lift `ψ` of `W`,
which is multiplicative by Bézout at the place of degree `d > 2 deg G`; the values of `ψ` generate
the same function field; and the exact pole divisor `G'` of `ψ(W)` satisfies `2G' ≤ G`.
-/

namespace Castelnuovo.PtsB

open Module TauCeti AlgebraicGeometry Castelnuovo.Sym Castelnuovo.PtsA

variable {k F : Type} [Field k] [Field F] [Algebra k F]

section Curve

variable {K : Type} [Field K] [Algebra k K]

/-- A divisor whose Riemann–Roch space contains `1` is effective. -/
theorem nonneg_of_one_mem {G : Divisor k K} (h : (1 : K) ∈ riemannRochSpace G) : 0 ≤ G := by
  rw [WeilDivisor.nonneg_iff]
  intro P
  have := (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mp h P
  rw [Place.ord_one] at this
  omega

/-- The least pole divisor of a space of functions is attained at every place. -/
theorem exists_attains {V : Submodule k K} {G : Divisor k K}
    (hG : IsLeast {D | V ≤ riemannRochSpace D} G) (P : Place k K) :
    ∃ v ∈ V, v ≠ 0 ∧ P.ord v = -G.coeff P := by
  by_contra hno
  push_neg at hno
  have hle : V ≤ riemannRochSpace (G - WeilDivisor.ofPoint P) := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord hv0]
    intro Q
    have hQ := (mem_riemannRochSpace_iff_neg_le_ord hv0).mp (hG.1 hv) Q
    by_cases hQP : Q = P
    · subst hQP
      have := hno v hv hv0
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]
      omega
    · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP]
      omega
  have hP := (WeilDivisor.nonneg_iff _).mp (sub_nonneg.mpr (hG.2 hle)) P
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hP
  omega

end Curve

theorem curveThrough_mono {W : Submodule k F} {h1 : (1 : F) ∈ W} {e e' : ℕ}
    (h : CurveThrough W h1 e) (hee : e ≤ e') : CurveThrough W h1 e' := by
  obtain ⟨K, i1, i2, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdeg, hLG⟩ := h
  exact ⟨K, i1, i2, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen,
    hdeg.trans (by exact_mod_cast hee), hLG⟩

/-- **Descent through the quadratic Veronese embedding.** If the points lie on a curve of degree
`e` in the coordinates `W²` and `2e < d`, they lie on a curve of degree `⌊e/2⌋` in the
coordinates `W`. -/
theorem curveThrough_half {W : Submodule k F} (h1 : (1 : F) ∈ W) {e : ℕ}
    (h11 : (1 : F) ∈ W * W) (hc : CurveThrough (W * W) h11 e) (hd : 2 * e < finrank k F) :
    CurveThrough W h1 (e / 2) := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdeg, hLG⟩ := hc
  have hWW : W ≤ W * W := fun w hw => by simpa using Submodule.mul_mem_mul hw h1
  let ψ : W →ₗ[k] K := L ∘ₗ Submodule.inclusion hWW
  have hG0 : 0 ≤ G := nonneg_of_one_mem (by simpa [hL1] using hLG ⟨1, h11⟩)
  have hdegN : 2 * Divisor.degree G < 𝔓.degree := by
    rw [degree_eq_of_surjective hρ]
    have : (2 * e : ℤ) < finrank k F := by exact_mod_cast hd
    linarith
  have hker := ker_eq_maximalIdeal hρ
  -- the restricted lift is multiplicative
  have hmul : ∀ w w' : W,
      L ⟨(w : F) * w', Submodule.mul_mem_mul w.2 w'.2⟩ = ψ w * ψ w' := by
    intro w w'
    obtain ⟨hw, hwρ⟩ := hLρ ⟨w, hWW w.2⟩
    obtain ⟨hw', hwρ'⟩ := hLρ ⟨w', hWW w'.2⟩
    obtain ⟨hww, hwwρ⟩ := hLρ ⟨(w : F) * w', Submodule.mul_mem_mul w.2 w'.2⟩
    have hfL : ψ w * ψ w' - L ⟨(w : F) * w', Submodule.mul_mem_mul w.2 w'.2⟩ ∈
        riemannRochSpace (G + G) := by
      refine sub_mem (mul_mem_riemannRochSpace_add (hLG _) (hLG _)) ?_
      exact riemannRochSpace_mono (le_add_of_nonneg_left hG0) (hLG _)
    have hfm : 𝔓.valuation
        (ψ w * ψ w' - L ⟨(w : F) * w', Submodule.mul_mem_mul w.2 w'.2⟩) < 1 := by
      have h0 : ((⟨ψ w, hw⟩ : 𝔓.integers) * ⟨ψ w', hw'⟩ - ⟨_, hww⟩ : 𝔓.integers) ∈
          RingHom.ker ρ := by
        rw [RingHom.mem_ker, map_sub, map_mul]
        show ρ ⟨L ⟨w, hWW w.2⟩, hw⟩ * ρ ⟨L ⟨w', hWW w'.2⟩, hw'⟩ - ρ ⟨_, hww⟩ = 0
        rw [hwρ, hwρ', hwwρ]
        simp
      rw [hker] at h0
      exact (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp h0
    exact (sub_eq_zero.mp (eq_zero_of_vanish hK hG0 𝔓 hdegN hfL hfm)).symm
  -- the exact pole divisor of `ψ(W)`
  set V := LinearMap.range ψ with hV
  have hVG : V ≤ riemannRochSpace G := by
    rintro _ ⟨w, rfl⟩
    exact hLG _
  have h1V : (1 : K) ∈ V := ⟨⟨1, h1⟩, hL1⟩
  have hV0 : V ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1V))
  obtain ⟨G', hG'⟩ := Enlarge.exists_least_pole hK hV0 hVG
  have h2G : G' + G' ≤ G := by
    apply sub_nonneg.mp
    rw [WeilDivisor.nonneg_iff]
    intro P
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add]
    obtain ⟨v, hvV, hv0, hvP⟩ := exists_attains hG' P
    obtain ⟨w, rfl⟩ := hvV
    have hvv : ψ w * ψ w ∈ riemannRochSpace G := by rw [← hmul]; exact hLG _
    have h := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hv0 hv0)).mp hvv P
    rw [P.ord_mul hv0 hv0, hvP] at h
    omega
  have hdeg2 : 2 * Divisor.degree G' ≤ Divisor.degree G := by
    have := Divisor.degree_nonneg (sub_nonneg.mpr h2G)
    rw [map_sub, map_add] at this
    linarith
  have hdeg' : Divisor.degree G' ≤ ((e / 2 : ℕ) : ℤ) := by omega
  -- the values of `ψ` generate the function field
  have hgen' : IntermediateField.adjoin k (Set.range ψ) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine Submodule.mul_induction_on'
      (C := fun x hx => L ⟨x, hx⟩ ∈ IntermediateField.adjoin k (Set.range ψ)) ?_ ?_ hx
    · intro m hm n hn
      rw [hmul ⟨m, hm⟩ ⟨n, hn⟩]
      exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · intro x hx y hy ihx ihy
      have : L ⟨x + y, add_mem hx hy⟩ = L ⟨x, hx⟩ + L ⟨y, hy⟩ := by
        rw [← map_add]; rfl
      rw [this]
      exact add_mem ihx ihy
  exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, ψ, G', hρ, hL1,
    fun w => hLρ ⟨w, hWW w.2⟩, hgen', hdeg', fun w => hG'.1 (LinearMap.mem_range_self ψ w)⟩

section Pencil

/-- Multiplying by a single element does not raise the dimension. -/
theorem span_singleton_mul_le (c : F) (X : Submodule k F) :
    Submodule.span k {c} * X ≤ X.map (LinearMap.mulLeft k c) := by
  rw [Submodule.mul_le]
  intro s hs x hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ t ⟨x, hx, rfl⟩

/-- **The rank of a pencil product**: `dim (aX + bX) + dim Y ≤ 2 dim X` when `aY, bY ⊆ X` and
`ab ≠ 0`, since `abY ⊆ aX ∩ bX`. -/
theorem finrank_pair_mul_add_le [FiniteDimensional k F] {a b : F} (hab : a * b ≠ 0)
    {X Y : Submodule k F} (haY : ∀ y ∈ Y, a * y ∈ X) (hbY : ∀ y ∈ Y, b * y ∈ X) :
    finrank k ↥(Submodule.span k {a, b} * X) + finrank k Y ≤ 2 * finrank k X := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  set P := X.map (LinearMap.mulLeft k a) with hP
  set Q := X.map (LinearMap.mulLeft k b) with hQ
  have hPd : finrank k P = finrank k X :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ ha) X).finrank_eq.symm
  have hQd : finrank k Q = finrank k X :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ hb) X).finrank_eq.symm
  have hYd : finrank k ↥(Y.map (LinearMap.mulLeft k (a * b))) = finrank k Y :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ hab) Y).finrank_eq.symm
  have hle : Submodule.span k {a, b} * X ≤ P ⊔ Q := by
    rw [Submodule.mul_le]
    intro s hs x hx
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hs
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    exact add_mem (Submodule.smul_mem _ c (Submodule.mem_sup_left ⟨x, hx, rfl⟩))
      (Submodule.smul_mem _ d (Submodule.mem_sup_right ⟨x, hx, rfl⟩))
  have hinf : Y.map (LinearMap.mulLeft k (a * b)) ≤ P ⊓ Q := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨b * y, hbY y hy, ?_⟩, ⟨a * y, haY y hy, ?_⟩⟩
    · simp only [LinearMap.mulLeft_apply, mul_assoc]
    · simp only [LinearMap.mulLeft_apply]; ring
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_mono hinf
  omega

/-- A degenerate pencil does not raise the dimension. -/
theorem finrank_pair_mul_le_of_mul_eq_zero [FiniteDimensional k F] {a b : F} (hab : a * b = 0)
    (X : Submodule k F) : finrank k ↥(Submodule.span k {a, b} * X) ≤ finrank k X := by
  rcases mul_eq_zero.mp hab with ha | hb
  · rw [ha, Submodule.span_insert_zero]
    exact (Submodule.finrank_mono (span_singleton_mul_le b X)).trans
      (Submodule.finrank_map_le _ _)
  · rw [hb, Set.pair_comm, Submodule.span_insert_zero]
    exact (Submodule.finrank_mono (span_singleton_mul_le a X)).trans
      (Submodule.finrank_map_le _ _)

end Pencil

/-- **Theorem `pts`, case (B), the Veronese branch** (§4, "The derivative step", first case):
`Γ` symmetric of degree `d`, `W ∋ 1`, `dim W = r + 1`, `dim W² = 2r + 1 + γ`, `2γ < r`,
`d ≥ 11r + 1`, and `W³ = aW² + bW²` for some `a, b ∈ W`. Then `Γ` lies on a curve of degree at
most `r + γ`. Only the uniform position theorem is assumed. -/
theorem pts_B_veronese [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k (W * W) = 2 * r + 1 + γ)
    (hB : 2 * γ < r) (hd : 11 * r + 1 ≤ finrank k F)
    {a b : F} (ha : a ∈ W) (hb : b ∈ W)
    (h3 : W * (W * W) = Submodule.span k {a, b} * (W * W)) :
    CurveThrough W h1 (r + γ) := by
  have h11 : (1 : F) ∈ W * W := by simpa using Submodule.mul_mem_mul h1 h1
  have hW0 : W ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1))
  have hW20 : W * W ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h11))
  -- (cd) for `W · W²` and `W² · W²`
  have hcd3 := finrank_mul_ge_of_symmetric hsym hW0 hW20
  have hcd4 := finrank_mul_ge_of_symmetric hsym hW20 hW20
  -- the pencil is nondegenerate
  have hab : a * b ≠ 0 := by
    intro hab0
    have := finrank_pair_mul_le_of_mul_eq_zero hab0 (W * W)
    rw [← h3] at this
    omega
  -- the rank increments after `W²` are at most `r + γ`
  have hinc3 := finrank_pair_mul_add_le hab (X := W * W) (Y := W)
    (fun y hy => Submodule.mul_mem_mul ha hy) (fun y hy => Submodule.mul_mem_mul hb hy)
  rw [← h3, hW] at hinc3
  have h4 : W * W * (W * W) = Submodule.span k {a, b} * (W * (W * W)) :=
    calc W * W * (W * W) = W * (Submodule.span k {a, b} * (W * W)) := by rw [mul_assoc, h3]
      _ = Submodule.span k {a, b} * (W * (W * W)) := mul_left_comm _ _ _
  have hinc4 := finrank_pair_mul_add_le hab (X := W * (W * W)) (Y := W * W)
    (fun y hy => Submodule.mul_mem_mul ha hy) (fun y hy => Submodule.mul_mem_mul hb hy)
  rw [← h4] at hinc4
  -- part (A) for the Veronese coordinates `W²`
  set h4n := finrank k ↥(W * W * (W * W)) with hh4n
  have hA := UPT.pts_A_of_upt hsym hupt (W * W) h11 (r := 2 * r + γ)
    (γ := h4n - 1 - 2 * (2 * r + γ)) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhalf := curveThrough_half h1 h11 hA (by omega)
  exact curveThrough_mono hhalf (by omega)

end Castelnuovo.PtsB
