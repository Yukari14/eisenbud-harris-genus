import Castelnuovo.PtsCRep

/-!
# Theorem `pts`, case (C): curves inside a fixed function field

* `AY ι Φ x y`: the map `X_m ↦ Φ(X_m) + x_m y` (one restored coordinate);
* `GoodCurve`: a map `A` into `K` through points `v σ` (`σ ∈ S`), killing the quadrics through
  the points, with the cotangent condition at every point (all the input Tool T needs);
* Tool T inside `K` (`GoodCurve.ker_le`), uniqueness of places (`GoodCurve.uniq`);
* `pole_bound`: the restored coordinate has at most a simple extra pole, at the place over `x`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Enlarge
open scoped Classical

section AY

variable {Ω : Type*} [Field Ω] {n : ℕ} {K : Type*} [Field K]

/-- One restored coordinate: `X_m ↦ Φ(X_m) + x_m y`. -/
noncomputable def AY (ι : Ω →+* K) (Φ : MvPolynomial (Fin (n + 1)) Ω →+* K)
    (x : Fin (n + 1) → Ω) (y : K) : MvPolynomial (Fin (n + 1)) Ω →+* K :=
  eval₂Hom ι (fun m => Φ (X m) + ι (x m) * y)

variable {ι : Ω →+* K} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}

theorem AY_C (x : Fin (n + 1) → Ω) (y : K) (c : Ω) : AY ι Φ x y (C c) = ι c := by
  simp [AY]

theorem AY_X (x : Fin (n + 1) → Ω) (y : K) (m : Fin (n + 1)) :
    AY ι Φ x y (X m) = Φ (X m) + ι (x m) * y := by
  simp [AY]

theorem AY_lin (hC : ∀ c, Φ (C c) = ι c) (x : Fin (n + 1) → Ω) (y : K)
    (c : Fin (n + 1) → Ω) : AY ι Φ x y (linPoly c) = Φ (linPoly c) + ι (lc c x) * y := by
  rw [map_linPoly (AY_C x y), map_linPoly hC, lc_apply, map_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AY_X, map_mul]
  ring

end AY

section Good

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K] {ε : Ω →+* k'}

/-- A map into `K` through the points `v σ`, `σ ∈ S`, with everything Tool T needs. -/
structure GoodCurve (ε : Ω →+* k') (A : MvPolynomial (Fin (n + 1)) Ω →+* K) (S : Set E)
    (v : E → Fin (n + 1) → Ω) : Prop where
  hC : ∀ c, A (C c) = algebraMap k' K (ε c)
  ne : ∀ σ ∈ S, v σ ≠ 0
  near : ∀ σ ∈ S, ∃ Q : Place k' K, NearPt Q ((algebraMap k' K).comp ε) A (v σ)
  quad : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → A (quadPoly q) = 0
  cot : ∀ i ∈ S, ∀ ν : Fin (n + 1) → Ω, lc ν (v i) = 1 → ∃ t, eval (v i) t = 0 ∧
    RingHom.ker (eval (v i)) ≤ Ideal.span {t} ⊔ RingHom.ker (eval (v i)) ^ 2 ⊔ quadIdeal v ν ∧
    deh ((algebraMap k' K).comp ε) A ν t ≠ 0

variable {A A' : MvPolynomial (Fin (n + 1)) Ω →+* K} {S : Set E} {v : E → Fin (n + 1) → Ω}

theorem GoodCurve.hC' (g : GoodCurve ε A S v) (c : Ω) :
    A (C c) = ((algebraMap k' K).comp ε) c := g.hC c

theorem NearPt.lin_ne {Q : Place k' K} {B : MvPolynomial (Fin (n + 1)) Ω →+* K}
    (hC : ∀ c, B (C c) = algebraMap k' K (ε c)) {x : Fin (n + 1) → Ω}
    (hQ : NearPt Q ((algebraMap k' K).comp ε) B x) {c : Fin (n + 1) → Ω} (hc : lc c x ≠ 0) :
    B (linPoly c) ≠ 0 := by
  obtain ⟨h, hh⟩ := hQ.lin hC
  exact right_ne_zero_of_mul ((hh c).ne_zero (triv_algebraMap Q ε) hc)

/-- **Tool T inside `K`.** -/
theorem GoodCurve.ker_le (g : GoodCurve ε A S v) (g' : GoodCurve ε A' S v) {i : E}
    (hi : i ∈ S) {ν : Fin (n + 1) → Ω} (hν : lc ν (v i) = 1) :
    RingHom.ker (deh ((algebraMap k' K).comp ε) A ν) ≤
      RingHom.ker (deh ((algebraMap k' K).comp ε) A' ν) := by
  obtain ⟨t, htm, hcot, ht⟩ := g.cot i hi ν hν
  obtain ⟨Q, hQ⟩ := g.near i hi
  obtain ⟨Q', hQ'⟩ := g'.near i hi
  have h1 : lc ν (v i) ≠ 0 := by rw [hν]; exact one_ne_zero
  have hI := quadIdeal_le_ker g.hC v ν (hQ.lin_ne g.hC h1) g.quad
  have hI' := quadIdeal_le_ker g'.hC v ν (hQ'.lin_ne g'.hC h1) g'.quad
  haveI : (RingHom.ker (eval (v i))).IsPrime := RingHom.ker_isPrime _
  refine ker_eq_ker (RingHom.ker (eval (v i))) (quadIdeal v ν) t htm hcot _ _ hI hI'
    (fun s hs => ?_) (fun s hs => ?_) ht
  · exact (hQ.deh_near g.hC hν s).ne_zero (triv_algebraMap Q ε) hs
  · exact (hQ'.deh_near g'.hC hν s).ne_zero (triv_algebraMap Q' ε) hs

theorem GoodCurve.ker_eq (g : GoodCurve ε A S v) (g' : GoodCurve ε A' S v) {i : E}
    (hi : i ∈ S) {ν : Fin (n + 1) → Ω} (hν : lc ν (v i) = 1) :
    RingHom.ker (deh ((algebraMap k' K).comp ε) A ν) =
      RingHom.ker (deh ((algebraMap k' K).comp ε) A' ν) :=
  le_antisymm (g.ker_le g' hi hν) (g'.ker_le g hi hν)

/-- **Uniqueness of the place through a point**, with a uniformizer. -/
theorem GoodCurve.uniq (g : GoodCurve ε A S v) {i : E} (hi : i ∈ S) {ν₀ : Fin (n + 1) → Ω}
    (hν₀ : A (linPoly ν₀) ≠ 0)
    (hgen : Subfield.closure (Set.range (deh ((algebraMap k' K).comp ε) A ν₀)) = ⊤) :
    ∃ (ν : Fin (n + 1) → Ω) (t : MvPolynomial (Fin (n + 1)) Ω), lc ν (v i) = 1 ∧
      eval (v i) t = 0 ∧ deh ((algebraMap k' K).comp ε) A ν t ≠ 0 ∧
      ∃ P₀ : Place k' K, NearPt P₀ ((algebraMap k' K).comp ε) A (v i) ∧
        ∀ Q : Place k' K, NearPt Q ((algebraMap k' K).comp ε) A (v i) →
          Q = P₀ ∧ Q.ord (deh ((algebraMap k' K).comp ε) A ν t) = 1 := by
  obtain ⟨ν, hν⟩ := exists_norm (g.ne i hi)
  obtain ⟨t, htm, hcot, ht⟩ := g.cot i hi ν hν
  obtain ⟨P₀, hP₀⟩ := g.near i hi
  have h1 : lc ν (v i) ≠ 0 := by rw [hν]; exact one_ne_zero
  have hAν := hP₀.lin_ne g.hC h1
  have hgen' := gen_of_gen g.hC' hAν hgen
  have hI := quadIdeal_le_ker g.hC v ν hAν g.quad
  refine ⟨ν, t, hν, htm, ht, P₀, hP₀, fun Q hQ => ?_⟩
  exact unique_place g.hC hν hI htm hcot ht hgen' hQ hP₀

/-- A projection of a point of a map. -/
theorem NearPt.subst {Q : Place k' K} {B : MvPolynomial (Fin (n + 1)) Ω →+* K}
    (hC : ∀ c, B (C c) = algebraMap k' K (ε c)) {z : Fin (n + 1) → Ω}
    (hQ : NearPt Q ((algebraMap k' K).comp ε) B z)
    (pr π : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) (hpr : ∀ c x, lc (pr c) x = lc c (π x)) :
    NearPt Q ((algebraMap k' K).comp ε) (B.comp (substL pr)) (π z) := by
  obtain ⟨h, hh⟩ := hQ.lin hC
  refine ⟨h, fun m => ?_⟩
  rw [RingHom.comp_apply, substL_X]
  have := hh (pr (Pi.single m 1))
  rwa [hpr, lc_single_left] at this

/-- A representative of a curve in another field is a good curve. -/
theorem GoodCurve.of_rep {k₂ K₂ : Type*} [Field k₂] [Field K₂] [Algebra k₂ K₂] {ε₂ : Ω →+* k₂}
    (h2 : (2 : Ω) ≠ 0) (hε : Function.Surjective ε) {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K₂}
    {G₂ : Divisor k₂ K₂}
    {P₂ : E → Place k₂ K₂} (c₂ : IsCurve ε₂ Φ G₂ P₂ S v) {e : K₂ ≃+* K} {h : K} (hh : h ≠ 0)
    (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k' K (ε c))
    (hA : ∀ c, A (C c) = algebraMap k' K (ε c))
    (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c)))
    (hS : ∀ σ, v σ ≠ 0 → σ ∈ S)
    (hq : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ (quadPoly q) = 0)
    (htang : ∀ i ∈ S, finrank Ω (tang Ω v i) ≤ 2) {σ₁ σ₂ : E}
    (hli : LinearIndependent Ω ![v σ₁, v σ₂]) : GoodCurve ε A S v where
  hC := hA
  ne := c₂.ne
  near σ hσ := ⟨_, nearPt_rep_symm hε he hrep hh (c₂.near σ hσ)⟩
  quad q hqv := by
    rw [quad_rep hA c₂.hC he hrep, hq q hqv, map_zero, mul_zero]
  cot i hi ν hν := by
    obtain ⟨-, t, htm, hcot, ht⟩ := c₂.exists_cot h2 hS hq hi hν (htang i hi) hli
    refine ⟨t, htm, hcot, ?_⟩
    rw [deh_rep hA he hrep hh ν, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact (map_ne_zero e).mpr ht

end Good

section Pole

variable {Ω : Type*} [Field Ω] {n : ℕ}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K] {ε : Ω →+* k'}

theorem val_le_of_ord_ge {Q : Place k' K} {f : K} (hf : f ≠ 0) {j : ℤ} (h : j ≤ Q.ord f) :
    Q.valuation f ≤ WithZero.exp (-j) := by
  rw [(Q.ord_eq_iff_valuation_eq_exp_neg hf).mp rfl, WithZero.exp_le_exp]
  omega

theorem val_div_le {Q : Place k' K} {G : Divisor k' K} {f y : K}
    (hf : f ∈ riemannRochSpace G) (hy : y ≠ 0) {j : ℤ} (h : Q.ord y + j ≤ -G.coeff Q) :
    Q.valuation (f / y) ≤ WithZero.exp (-j) := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_div, map_zero]; exact zero_le'
  have hfo := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf Q
  apply val_le_of_ord_ge (div_ne_zero hf0 hy)
  rw [Place.ord_div Q hf0 hy]
  omega

/-- **The restored coordinate has at most a simple extra pole.** -/
theorem pole_bound {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K} {G : Divisor k' K}
    (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c)) (hmem : ∀ m, Φ (X m) ∈ riemannRochSpace G)
    {x : Fin (n + 1) → Ω} {y : K} {P₀ : Place k' K}
    (huniq : ∀ Q : Place k' K,
      NearPt Q ((algebraMap k' K).comp ε) (AY ((algebraMap k' K).comp ε) Φ x y) x → Q = P₀)
    {ν : Fin (n + 1) → Ω} {t : MvPolynomial (Fin (n + 1)) Ω} (hν : lc ν x = 1)
    (htm : eval x t = 0)
    (ht : deh ((algebraMap k' K).comp ε) (AY ((algebraMap k' K).comp ε) Φ x y) ν t ≠ 0)
    (hord : P₀.ord (deh ((algebraMap k' K).comp ε) (AY ((algebraMap k' K).comp ε) Φ x y) ν t) = 1) :
    y ∈ riemannRochSpace (G + WeilDivisor.ofPoint P₀) := by
  set ι := (algebraMap k' K).comp ε with hι
  have hC' : ∀ c, Φ (C c) = ι c := hC
  set A := AY ι Φ x y with hA
  by_cases hy : y = 0
  · rw [hy]; exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord hy]
  intro Q
  rw [WeilDivisor.coeff_add, coeff_ofPoint_ite]
  by_contra hlt
  push_neg at hlt
  have hlin : ∀ c, Φ (linPoly c) ∈ riemannRochSpace G := map_linPoly_mem hC hmem
  have hδ : ∀ c, Q.valuation (Φ (linPoly c) / y) < 1 := by
    intro c
    have h1 := val_div_le (Q := Q) (hlin c) hy (j := 1) (by split_ifs at hlt <;> omega)
    exact h1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  -- `Q` lies over `x`
  have hQ : NearPt Q ι A x := by
    refine ⟨y⁻¹, fun m => ?_⟩
    have e : y⁻¹ * A (X m) - ι (x m) = Φ (linPoly (Pi.single m 1)) / y := by
      rw [hA, AY_X, linPoly_single]; field_simp; ring
    unfold Near; rw [e]; exact hδ _
  have hQP := huniq Q hQ
  subst hQP
  rw [if_pos rfl] at hlt
  have hδ2 : ∀ c, Q.valuation (Φ (linPoly c) / y) ≤ WithZero.exp (-2) :=
    fun c => val_div_le (hlin c) hy (by omega)
  have hι1 : Triv Q ι := triv_algebraMap Q ε
  -- the dehomogenized coordinates are `x` modulo order two
  have hAν : A (linPoly ν) = y * (1 + Φ (linPoly ν) / y) := by
    rw [hA, AY_lin hC', hν, map_one, one_mul]; field_simp; ring
  have hval1 : Q.valuation (1 + Φ (linPoly ν) / y) = 1 := by
    have h1 := hδ ν
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h1), Valuation.map_one]
  have hu0 : (1 + Φ (linPoly ν) / y) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hval1; exact zero_ne_one hval1
  have hZ : ∀ m, Q.valuation (A (X m) / A (linPoly ν) - ι (x m)) ≤ WithZero.exp (-2) := by
    intro m
    have e : A (X m) / A (linPoly ν) - ι (x m) =
        (Φ (linPoly (Pi.single m 1)) / y - ι (x m) * (Φ (linPoly ν) / y)) /
          (1 + Φ (linPoly ν) / y) := by
      have hX : A (X m) = y * (Φ (linPoly (Pi.single m 1)) / y + ι (x m)) := by
        have h3 : y * (Φ (linPoly (Pi.single m 1)) / y) = Φ (X m) := by
          rw [linPoly_single]; field_simp
        rw [mul_add, h3, hA, AY_X]; ring
      rw [hX, hAν, mul_div_mul_left _ _ hy, eq_div_iff hu0, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [e, Valuation.map_div, hval1, div_one]
    refine (Valuation.map_sub _ _ _).trans (max_le (hδ2 _) ?_)
    rw [Valuation.map_mul]
    calc _ ≤ 1 * WithZero.exp (-2) := mul_le_mul' (hι1.le_one _) (hδ2 ν)
      _ = _ := one_mul _
  have hev := val_sub_eval₂_le hι1 (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    (fun m => A (X m) / A (linPoly ν)) x hZ t
  rw [htm, map_zero, sub_zero] at hev
  have hge := ord_ge_of_val_le ht hev
  omega

end Pole

end Castelnuovo.PtsC
