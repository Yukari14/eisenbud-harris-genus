import Castelnuovo.PtsCCot2

/-!
# Theorem `pts`, case (C): curves through points over `k̄`, abstractly

A *curve through the points* `v σ` (`σ ∈ S`) is a ring map `Φ : Ω[X₀,…,X_n] → K` into a function
field `K / k'`, constant on `Ω` via `ε : Ω → k'`, with `Φ(X_m) ∈ L(G)`, and at every `σ ∈ S` a place
where `(h · Φ(X_m))_m` has the value `v σ` for some scaling `h`.

* `IsCurve.bezout_quad`: the quadrics through enough points vanish on the curve.
* `ker_deh_eq`: Tool T — two curves through the same points, killing the quadrics through them,
  with tangent dimension `≤ 2` at a common point, have the same dehomogenized kernel.
* `exists_hom_of_ker_eq`: equal kernels give a map of the generated fields.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial
open scoped Classical

section Deh

variable {Ω : Type*} [Field Ω] {n : ℕ} {K : Type*} [Field K]

/-- The dehomogenization of `Φ` by the linear form `ν`. -/
noncomputable def deh (ι : Ω →+* K) (Φ : MvPolynomial (Fin (n + 1)) Ω →+* K)
    (ν : Fin (n + 1) → Ω) : MvPolynomial (Fin (n + 1)) Ω →+* K :=
  eval₂Hom ι (fun m => Φ (X m) / Φ (linPoly ν))

variable {ι : Ω →+* K} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}

theorem map_linPoly (hC : ∀ c, Φ (C c) = ι c) (c : Fin (n + 1) → Ω) :
    Φ (linPoly c) = ∑ m, ι (c m) * Φ (X m) := by
  simp [linPoly, map_sum, map_mul, hC]

theorem deh_C (ν : Fin (n + 1) → Ω) (c : Ω) : deh ι Φ ν (C c) = ι c := by
  simp [deh]

theorem deh_X (ν : Fin (n + 1) → Ω) (m : Fin (n + 1)) :
    deh ι Φ ν (X m) = Φ (X m) / Φ (linPoly ν) := by
  simp [deh]

theorem deh_linPoly (hC : ∀ c, Φ (C c) = ι c) (ν c : Fin (n + 1) → Ω) :
    deh ι Φ ν (linPoly c) = Φ (linPoly c) / Φ (linPoly ν) := by
  rw [map_linPoly hC, Finset.sum_div]
  simp only [linPoly, map_sum, map_mul, deh_C, deh_X, mul_div_assoc]

theorem map_quadPoly (hC : ∀ c, Φ (C c) = ι c) (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    Φ (quadPoly q) = ∑ a, ∑ b, ι (bq q a b) * Φ (X a) * Φ (X b) := by
  simp [quadPoly, map_sum, map_mul, hC]

theorem deh_quadPoly (hC : ∀ c, Φ (C c) = ι c) (ν : Fin (n + 1) → Ω)
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    deh ι Φ ν (quadPoly q) = Φ (quadPoly q) / Φ (linPoly ν) ^ 2 := by
  rw [map_quadPoly hC, Finset.sum_div]
  simp only [quadPoly, map_sum, map_mul, deh_C, deh_X, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The scaled evaluation of a quadric. -/
theorem eval₂_quadPoly (hC : ∀ c, Φ (C c) = ι c) (h : K)
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    eval₂Hom ι (fun m => h * Φ (X m)) (quadPoly q) = h ^ 2 * Φ (quadPoly q) := by
  rw [map_quadPoly hC, Finset.mul_sum]
  simp only [quadPoly, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Deh

section Curve

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K]

/-- A curve through the points `v σ`, `σ ∈ S`. -/
structure IsCurve (ε : Ω →+* k') (Φ : MvPolynomial (Fin (n + 1)) Ω →+* K) (G : Divisor k' K)
    (P : E → Place k' K) (S : Set E) (v : E → Fin (n + 1) → Ω) : Prop where
  hC : ∀ c, Φ (C c) = algebraMap k' K (ε c)
  mem : ∀ m, Φ (X m) ∈ riemannRochSpace G
  ne : ∀ σ ∈ S, v σ ≠ 0
  near : ∀ σ ∈ S, ∃ h : K, ∀ m, Near (P σ) ((algebraMap k' K).comp ε) (h * Φ (X m)) (v σ m)

variable {ε : Ω →+* k'} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K} {G : Divisor k' K}
  {P : E → Place k' K} {S : Set E} {v : E → Fin (n + 1) → Ω}

theorem IsCurve.hC' (hc : IsCurve ε Φ G P S v) (c : Ω) :
    Φ (C c) = ((algebraMap k' K).comp ε) c := hc.hC c

theorem IsCurve.mono (hc : IsCurve ε Φ G P S v) {S' : Set E} (h : S' ⊆ S) :
    IsCurve ε Φ G P S' v :=
  ⟨hc.hC, hc.mem, fun σ hσ => hc.ne σ (h hσ), fun σ hσ => hc.near σ (h hσ)⟩

theorem IsCurve.near_lin (hc : IsCurve ε Φ G P S v) {σ : E} (hσ : σ ∈ S) :
    ∃ h : K, ∀ c, Near (P σ) ((algebraMap k' K).comp ε) (h * Φ (linPoly c)) (lc c (v σ)) := by
  obtain ⟨h, hh⟩ := hc.near σ hσ
  refine ⟨h, fun c => ?_⟩
  have hι := triv_algebraMap (P σ) ε
  rw [map_linPoly hc.hC', Finset.mul_sum, lc_apply]
  refine Near.sum _ fun m _ => ?_
  rw [mul_left_comm]
  exact (near_const (c m)).mul hι (hh m)

theorem IsCurve.lin_zero (hc : IsCurve ε Φ G P S v) {c : Fin (n + 1) → Ω}
    (h0 : Φ (linPoly c) = 0) {σ : E} (hσ : σ ∈ S) : lc c (v σ) = 0 := by
  obtain ⟨h, hh⟩ := hc.near_lin hσ
  exact (hh c).eq_zero (triv_algebraMap (P σ) ε) (by rw [h0, mul_zero])

theorem IsCurve.linPoly_ne (hc : IsCurve ε Φ G P S v) {c : Fin (n + 1) → Ω} {σ : E}
    (hσ : σ ∈ S) (hc0 : lc c (v σ) ≠ 0) : Φ (linPoly c) ≠ 0 :=
  fun h0 => hc0 (hc.lin_zero h0 hσ)

theorem IsCurve.deh_near (hc : IsCurve ε Φ G P S v) {σ : E} (hσ : σ ∈ S)
    {ν : Fin (n + 1) → Ω} (hν : lc ν (v σ) = 1) (f : MvPolynomial (Fin (n + 1)) Ω) :
    Near (P σ) ((algebraMap k' K).comp ε) (deh ((algebraMap k' K).comp ε) Φ ν f)
      (eval (v σ) f) := by
  obtain ⟨h, hh⟩ := hc.near_lin hσ
  have hι := triv_algebraMap (P σ) ε
  have hν' := hh ν
  rw [hν] at hν'
  have hh0 : h * Φ (linPoly ν) ≠ 0 := hν'.ne_zero hι one_ne_zero
  have h0 : h ≠ 0 := left_ne_zero_of_mul hh0
  apply near_eval₂ hι
  intro m
  have := (hh (Pi.single m 1)).div hι hν' one_ne_zero
  rw [lc_single_left, div_one, linPoly_single, mul_div_mul_left _ _ h0] at this
  exact this

theorem IsCurve.injOn (hc : IsCurve ε Φ G P S v)
    (hv : ∀ σ ∈ S, ∀ τ ∈ S, ∀ a : Ω, v τ = a • v σ → σ = τ) : Set.InjOn P S := by
  intro σ hσ τ hτ hP
  obtain ⟨h, hh⟩ := hc.near σ hσ
  obtain ⟨h', hh'⟩ := hc.near τ hτ
  rw [← hP] at hh'
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp (hc.ne σ hσ)
  have hι := triv_algebraMap (P σ) ε
  have h0 : h * Φ (X m₀) ≠ 0 := (hh m₀).ne_zero hι hm₀
  have hh0 : h ≠ 0 := left_ne_zero_of_mul h0
  have hX0 : Φ (X m₀) ≠ 0 := right_ne_zero_of_mul h0
  refine hv σ hσ τ hτ (v τ m₀ / v σ m₀) (funext fun m => ?_)
  have hr := ((hh' m₀).div hι (hh m₀) hm₀).mul hι (hh m)
  have e : h' * Φ (X m₀) / (h * Φ (X m₀)) * (h * Φ (X m)) = h' * Φ (X m) := by
    field_simp
  rw [e] at hr
  rw [Pi.smul_apply, smul_eq_mul]
  exact (hh' m).unique hι hr

/-- **Bézout for quadrics.** -/
theorem IsCurve.bezout_quad (hK : IsFunctionField k' K) (hdeg : ∀ Q : Place k' K, Q.degree = 1)
    (hc : IsCurve ε Φ G P S v) (h2 : (2 : Ω) ≠ 0) (T : Finset E) (hTS : ∀ σ ∈ T, σ ∈ S)
    (hinj : Set.InjOn P T) (hT : 2 * Divisor.degree G < T.card)
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) (hq : ∀ σ ∈ T, q (v σ) = 0) :
    Φ (quadPoly q) = 0 := by
  set f := Φ (quadPoly q) with hf
  have hfL : f ∈ riemannRochSpace (G + G) := by
    rw [hf, map_quadPoly hc.hC']
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    rw [mul_assoc, RingHom.comp_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (mul_mem_riemannRochSpace_add (hc.mem a) (hc.mem b))
  refine bezout hK hdeg hfL (T.image P) (fun _ => 1) ?_ ?_
  · intro Q hQ hf0
    obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hQ
    have hσ := hTS σ hσT
    obtain ⟨h, hh⟩ := hc.near σ hσ
    have hι := triv_algebraMap (P σ) ε
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp (hc.ne σ hσ)
    have h0 : h * Φ (X m₀) ≠ 0 := (hh m₀).ne_zero hι hm₀
    have hh0 : h ≠ 0 := left_ne_zero_of_mul h0
    have hX0 : Φ (X m₀) ≠ 0 := right_ne_zero_of_mul h0
    have hord0 : (P σ).ord (h * Φ (X m₀)) = 0 := ord_eq_zero_of_near hι (hh m₀) hm₀
    rw [Place.ord_mul _ hh0 hX0] at hord0
    have hXG := (mem_riemannRochSpace_iff_neg_le_ord hX0).mp (hc.mem m₀) (P σ)
    have hn := near_eval₂ hι (fun m => h * Φ (X m)) (v σ) hh (quadPoly q)
    rw [eval_quadPoly h2, hq σ hσT, eval₂_quadPoly hc.hC'] at hn
    have hpos := ord_pos_of_near hn (mul_ne_zero (pow_ne_zero 2 hh0) hf0)
    rw [Place.ord_mul _ (pow_ne_zero 2 hh0) hf0, Place.ord_pow] at hpos
    rw [WeilDivisor.coeff_add]
    push_cast at hpos ⊢
    omega
  · simp only [Finset.sum_const, Nat.cast_one, nsmul_eq_mul, mul_one]
    rw [Finset.card_image_of_injOn hinj, map_add]
    omega

end Curve

section ToolT

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}

theorem quadIdeal_le_ker {k' K : Type*} [Field k'] [Field K] [Algebra k' K] {ε : Ω →+* k'}
    {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K} (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c))
    (v : E → Fin (n + 1) → Ω) (ν : Fin (n + 1) → Ω) (hν : Φ (linPoly ν) ≠ 0)
    (hq : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ (quadPoly q) = 0) :
    quadIdeal v ν ≤ RingHom.ker (deh ((algebraMap k' K).comp ε) Φ ν) := by
  have hC' : ∀ c, Φ (C c) = ((algebraMap k' K).comp ε) c := hC
  rw [quadIdeal, Ideal.span_le]
  rintro f (hf | ⟨q, hqv, rfl⟩)
  · rw [Set.mem_singleton_iff] at hf
    rw [hf, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, deh_linPoly hC', div_self hν,
      sub_self]
  · rw [SetLike.mem_coe, RingHom.mem_ker, deh_quadPoly hC', hq q hqv, zero_div]

/-- The cotangent condition at a point of a curve killing the quadrics through the points. -/
theorem IsCurve.exists_cot (h2 : (2 : Ω) ≠ 0) {v : E → Fin (n + 1) → Ω}
    {k₁ K₁ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁] {ε₁ : Ω →+* k₁}
    {Φ₁ : MvPolynomial (Fin (n + 1)) Ω →+* K₁} {G₁ : Divisor k₁ K₁} {P₁ : E → Place k₁ K₁}
    {S₁ : Set E}
    (c₁ : IsCurve ε₁ Φ₁ G₁ P₁ S₁ v)
    (hS₁ : ∀ σ, v σ ≠ 0 → σ ∈ S₁)
    (hq₁ : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ₁ (quadPoly q) = 0)
    {i : E} (hi₁ : i ∈ S₁) {ν : Fin (n + 1) → Ω} (hν : lc ν (v i) = 1)
    (htang : finrank Ω (tang Ω v i) ≤ 2) {σ₁ σ₂ : E} (hli : LinearIndependent Ω ![v σ₁, v σ₂]) :
    quadIdeal v ν ≤ RingHom.ker (deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν) ∧
    ∃ t, eval (v i) t = 0 ∧
      RingHom.ker (eval (v i)) ≤
        Ideal.span {t} ⊔ RingHom.ker (eval (v i)) ^ 2 ⊔ quadIdeal v ν ∧
      deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν t ≠ 0 := by
  set ι₁ := (algebraMap k₁ K₁).comp ε₁
  set φ := deh ι₁ Φ₁ ν with hφdef
  have hν1 : Φ₁ (linPoly ν) ≠ 0 := c₁.linPoly_ne hi₁ (by rw [hν]; exact one_ne_zero)
  have hI₁ := quadIdeal_le_ker c₁.hC v ν hν1 hq₁
  have hvan : ∀ c, Φ₁ (linPoly c) = 0 → ∀ s, lc c (v s) = 0 := by
    intro c h0 s
    by_cases hs : v s = 0
    · rw [hs, map_zero]
    · exact c₁.lin_zero h0 (hS₁ s hs)
  have hlin : ∀ c, φ (linPoly c) = 0 → ∃ q : QuadraticForm Ω (Fin (n + 1) → Ω),
      (∀ s, q (v s) = 0) ∧ ∀ x, lc c x = QuadraticMap.polar q (v i) x := by
    intro c h0
    rw [hφdef, deh_linPoly c₁.hC', div_eq_zero_iff, or_iff_left hν1] at h0
    refine ⟨QuadraticMap.linMulLin (lc c) (lc ν), fun s => ?_, fun x => ?_⟩
    · rw [QuadraticMap.linMulLin_apply, hvan c h0 s, zero_mul]
    · rw [polar_linMulLin, hvan c h0 i, hν]; ring
  have hnc : ∃ c, ∀ a, φ (linPoly c) ≠ ι₁ a := by
    by_contra hcon
    push_neg at hcon
    have key : ∀ c, ∀ j, lc c (v (![σ₁, σ₂] j)) = (Classical.choose (hcon c)) *
        lc ν (v (![σ₁, σ₂] j)) := by
      intro c j
      have h := Classical.choose_spec (hcon c)
      set a := Classical.choose (hcon c)
      rw [hφdef, deh_linPoly c₁.hC', div_eq_iff hν1] at h
      have h0 : Φ₁ (linPoly (c - a • ν)) = 0 := by
        rw [sub_eq_add_neg, linPoly_add, ← neg_smul, linPoly_smul, map_add, map_mul,
          c₁.hC', h, map_neg]
        ring
      have hj : v (![σ₁, σ₂] j) ≠ 0 := by
        have := hli.ne_zero j
        have e : ![v σ₁, v σ₂] j = v (![σ₁, σ₂] j) := by fin_cases j <;> rfl
        rwa [e] at this
      have := hvan _ h0 (![σ₁, σ₂] j)
      rw [lc_sub_left, lc_smul_left] at this
      exact sub_eq_zero.mp this
    have hw : lc ν (v σ₂) • v σ₁ + (-lc ν (v σ₁)) • v σ₂ = 0 := by
      funext m
      have h1 := key (Pi.single m 1) 0
      have h2' := key (Pi.single m 1) 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lc_single_left] at h1 h2'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1, h2']
      ring
    obtain ⟨hz2, hz1⟩ := LinearIndependent.pair_iff.mp hli _ _ hw
    have hz1' : lc ν (v σ₁) = 0 := neg_eq_zero.mp hz1
    have hv1 : v σ₁ = 0 := by
      funext m
      have h1 := key (Pi.single m 1) 0
      simp only [Matrix.cons_val_zero, lc_single_left, hz1', mul_zero] at h1
      exact h1
    exact hli.ne_zero 0 (by simpa using hv1)
  obtain ⟨t, htm, hcot, ht⟩ :=
    exists_cotangent' ι₁ h2 v i ν hν htang φ (fun c => deh_C ν c) hI₁ hlin hnc
  exact ⟨hI₁, t, htm, hcot, ht⟩

/-- One half of Tool T. -/
theorem ker_deh_le (h2 : (2 : Ω) ≠ 0) {v : E → Fin (n + 1) → Ω}
    {k₁ K₁ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁] {ε₁ : Ω →+* k₁}
    {Φ₁ : MvPolynomial (Fin (n + 1)) Ω →+* K₁} {G₁ : Divisor k₁ K₁} {P₁ : E → Place k₁ K₁}
    {S₁ : Set E}
    {k₂ K₂ : Type*} [Field k₂] [Field K₂] [Algebra k₂ K₂] {ε₂ : Ω →+* k₂}
    {Φ₂ : MvPolynomial (Fin (n + 1)) Ω →+* K₂} {G₂ : Divisor k₂ K₂} {P₂ : E → Place k₂ K₂}
    {S₂ : Set E}
    (c₁ : IsCurve ε₁ Φ₁ G₁ P₁ S₁ v) (c₂ : IsCurve ε₂ Φ₂ G₂ P₂ S₂ v)
    (hS₁ : ∀ σ, v σ ≠ 0 → σ ∈ S₁)
    (hq₁ : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ₁ (quadPoly q) = 0)
    (hq₂ : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ₂ (quadPoly q) = 0)
    {i : E} (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂) {ν : Fin (n + 1) → Ω} (hν : lc ν (v i) = 1)
    (htang : finrank Ω (tang Ω v i) ≤ 2) {σ₁ σ₂ : E} (hli : LinearIndependent Ω ![v σ₁, v σ₂]) :
    RingHom.ker (deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν) ≤
      RingHom.ker (deh ((algebraMap k₂ K₂).comp ε₂) Φ₂ ν) := by
  set ι₁ := (algebraMap k₁ K₁).comp ε₁
  set φ := deh ι₁ Φ₁ ν with hφdef
  set ψ := deh ((algebraMap k₂ K₂).comp ε₂) Φ₂ ν with hψdef
  have hν2 : Φ₂ (linPoly ν) ≠ 0 := c₂.linPoly_ne hi₂ (by rw [hν]; exact one_ne_zero)
  have hI₂ := quadIdeal_le_ker c₂.hC v ν hν2 hq₂
  obtain ⟨hI₁, t, htm, hcot, ht⟩ := c₁.exists_cot h2 hS₁ hq₁ hi₁ hν htang hli
  have hφ : ∀ s, s ∉ RingHom.ker (eval (v i)) → φ s ≠ 0 := by
    intro s hs
    exact (c₁.deh_near hi₁ hν s).ne_zero (triv_algebraMap (P₁ i) ε₁) hs
  have hψ : ∀ s, s ∉ RingHom.ker (eval (v i)) → ψ s ≠ 0 := by
    intro s hs
    exact (c₂.deh_near hi₂ hν s).ne_zero (triv_algebraMap (P₂ i) ε₂) hs
  haveI : (RingHom.ker (eval (v i))).IsPrime := RingHom.ker_isPrime _
  exact ker_eq_ker (RingHom.ker (eval (v i))) (quadIdeal v ν) t htm hcot φ ψ hI₁ hI₂ hφ hψ ht

/-- **Tool T**: equal dehomogenized kernels. -/
theorem ker_deh_eq (h2 : (2 : Ω) ≠ 0) {v : E → Fin (n + 1) → Ω}
    {k₁ K₁ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁] {ε₁ : Ω →+* k₁}
    {Φ₁ : MvPolynomial (Fin (n + 1)) Ω →+* K₁} {G₁ : Divisor k₁ K₁} {P₁ : E → Place k₁ K₁}
    {S₁ : Set E}
    {k₂ K₂ : Type*} [Field k₂] [Field K₂] [Algebra k₂ K₂] {ε₂ : Ω →+* k₂}
    {Φ₂ : MvPolynomial (Fin (n + 1)) Ω →+* K₂} {G₂ : Divisor k₂ K₂} {P₂ : E → Place k₂ K₂}
    {S₂ : Set E}
    (c₁ : IsCurve ε₁ Φ₁ G₁ P₁ S₁ v) (c₂ : IsCurve ε₂ Φ₂ G₂ P₂ S₂ v)
    (hS₁ : ∀ σ, v σ ≠ 0 → σ ∈ S₁) (hS₂ : ∀ σ, v σ ≠ 0 → σ ∈ S₂)
    (hq₁ : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ₁ (quadPoly q) = 0)
    (hq₂ : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ₂ (quadPoly q) = 0)
    {i : E} (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂) {ν : Fin (n + 1) → Ω} (hν : lc ν (v i) = 1)
    (htang : finrank Ω (tang Ω v i) ≤ 2) {σ₁ σ₂ : E} (hli : LinearIndependent Ω ![v σ₁, v σ₂]) :
    RingHom.ker (deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν) =
      RingHom.ker (deh ((algebraMap k₂ K₂).comp ε₂) Φ₂ ν) :=
  le_antisymm (ker_deh_le h2 c₁ c₂ hS₁ hq₁ hq₂ hi₁ hi₂ hν htang hli)
    (ker_deh_le h2 c₂ c₁ hS₂ hq₂ hq₁ hi₂ hi₁ hν htang hli)

end ToolT

section Iso

/-- Equal kernels give a map of the generated fields. -/
theorem exists_hom_of_ker_eq {A K₁ K₂ : Type*} [CommRing A] [Field K₁] [Field K₂]
    (φ₁ : A →+* K₁) (φ₂ : A →+* K₂) (hker : RingHom.ker φ₁ = RingHom.ker φ₂)
    (hgen : ∀ y : K₁, ∃ f g, φ₁ g ≠ 0 ∧ y = φ₁ f / φ₁ g) :
    ∃ e : K₁ →+* K₂, ∀ a, e (φ₁ a) = φ₂ a := by
  choose f g hg hy using hgen
  have hg2 : ∀ b, φ₁ b ≠ 0 → φ₂ b ≠ 0 := fun b hb h0 =>
    hb (by rw [← RingHom.mem_ker, hker, RingHom.mem_ker]; exact h0)
  have W : ∀ a b a' b', φ₁ b ≠ 0 → φ₁ b' ≠ 0 → φ₁ a / φ₁ b = φ₁ a' / φ₁ b' →
      φ₂ a / φ₂ b = φ₂ a' / φ₂ b' := by
    intro a b a' b' hb hb' h
    rw [div_eq_div_iff hb hb', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker, hker, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero] at h
    rw [div_eq_div_iff (hg2 b hb) (hg2 b' hb'), h]
  let e0 : K₁ → K₂ := fun y => φ₂ (f y) / φ₂ (g y)
  have he0 : ∀ a b, φ₁ b ≠ 0 → e0 (φ₁ a / φ₁ b) = φ₂ a / φ₂ b := by
    intro a b hb
    exact W _ _ _ _ (hg _) hb (hy _).symm
  have hrep : ∀ y, y = φ₁ (f y) / φ₁ (g y) := hy
  refine ⟨{ toFun := e0, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun a => ?_⟩
  · have := he0 1 1 (by rw [map_one]; exact one_ne_zero)
    rwa [map_one, div_one, map_one, div_one] at this
  · intro y y'
    have h := he0 (f y * f y') (g y * g y') (by rw [map_mul]; exact mul_ne_zero (hg y) (hg y'))
    rw [map_mul, map_mul, mul_div_mul_comm, ← hrep y, ← hrep y'] at h
    show e0 (y * y') = φ₂ (f y) / φ₂ (g y) * (φ₂ (f y') / φ₂ (g y'))
    rw [h, map_mul, map_mul, mul_div_mul_comm]
  · have := he0 0 1 (by rw [map_one]; exact one_ne_zero)
    rwa [map_zero, zero_div, map_zero, zero_div] at this
  · intro y y'
    have h := he0 (f y * g y' + f y' * g y) (g y * g y')
      (by rw [map_mul]; exact mul_ne_zero (hg y) (hg y'))
    have e1 : φ₁ (f y * g y' + f y' * g y) / φ₁ (g y * g y') =
        φ₁ (f y) / φ₁ (g y) + φ₁ (f y') / φ₁ (g y') := by
      rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hg y) (hg y')]
      ring
    rw [e1, ← hrep y, ← hrep y'] at h
    show e0 (y + y') = φ₂ (f y) / φ₂ (g y) + φ₂ (f y') / φ₂ (g y')
    rw [h, map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hg2 _ (hg y)) (hg2 _ (hg y'))]
    ring
  · have := he0 a 1 (by rw [map_one]; exact one_ne_zero)
    rwa [map_one, div_one, map_one, div_one] at this

end Iso

section Pull

/-- Pull a place back along a ring isomorphism. -/
noncomputable def pullPlace {k₁ K₁ k₂ K₂ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁]
    [Field k₂] [Field K₂] [Algebra k₂ K₂] (e : K₁ ≃+* K₂) (Q : Place k₂ K₂)
    (htriv : ∀ c : k₁, c ≠ 0 → Q.valuation (e (algebraMap k₁ K₁ c)) = 1) : Place k₁ K₁ where
  valuation := Q.valuation.comap e.toRingHom
  valuation_surjective := fun x => by
    obtain ⟨y, hy⟩ := Q.valuation_surjective x
    exact ⟨e.symm y, by simp [hy]⟩
  isTrivialOn := ⟨fun c hc => by simpa using htriv c hc⟩

theorem pullPlace_valuation {k₁ K₁ k₂ K₂ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁]
    [Field k₂] [Field K₂] [Algebra k₂ K₂] (e : K₁ ≃+* K₂) (Q : Place k₂ K₂)
    (htriv : ∀ c : k₁, c ≠ 0 → Q.valuation (e (algebraMap k₁ K₁ c)) = 1) (x : K₁) :
    (pullPlace e Q htriv).valuation x = Q.valuation (e x) := rfl

end Pull

section Subst

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K]

/-- The linear substitution `X_m ↦ ℓ_{pr e_m}`. -/
noncomputable def substL (pr : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) :
    MvPolynomial (Fin (n + 1)) Ω →+* MvPolynomial (Fin (n + 1)) Ω :=
  eval₂Hom C (fun m => linPoly (pr (Pi.single m 1)))

theorem substL_C (pr : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) (c : Ω) : substL pr (C c) = C c := by
  simp [substL]

theorem substL_X (pr : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) (m : Fin (n + 1)) :
    substL pr (X m) = linPoly (pr (Pi.single m 1)) := by
  simp [substL]

theorem map_linPoly_mem {ε : Ω →+* k'} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}
    {G : Divisor k' K} (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c))
    (hmem : ∀ m, Φ (X m) ∈ riemannRochSpace G) (c : Fin (n + 1) → Ω) :
    Φ (linPoly c) ∈ riemannRochSpace G := by
  rw [map_linPoly (ι := (algebraMap k' K).comp ε) hC]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [RingHom.comp_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hmem m)

/-- A projection of a curve. -/
theorem IsCurve.subst {ε : Ω →+* k'} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}
    {G : Divisor k' K} {P : E → Place k' K} {S : Set E} {v : E → Fin (n + 1) → Ω}
    (hc : IsCurve ε Φ G P S v) (pr π : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω)
    (hpr : ∀ c x, lc (pr c) x = lc c (π x)) {S' : Set E} (hS' : S' ⊆ S)
    (hne : ∀ σ ∈ S', π (v σ) ≠ 0) :
    IsCurve ε (Φ.comp (substL pr)) G P S' (fun σ => π (v σ)) where
  hC c := by rw [RingHom.comp_apply, substL_C, hc.hC]
  mem m := by
    rw [RingHom.comp_apply, substL_X]
    exact map_linPoly_mem hc.hC hc.mem _
  ne := hne
  near σ hσ := by
    obtain ⟨h, hh⟩ := hc.near_lin (hS' hσ)
    refine ⟨h, fun m => ?_⟩
    rw [RingHom.comp_apply, substL_X]
    have := hh (pr (Pi.single m 1))
    rwa [hpr, lc_single_left] at this

end Subst

end Castelnuovo.PtsC
