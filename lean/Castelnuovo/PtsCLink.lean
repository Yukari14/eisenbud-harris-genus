import Castelnuovo.PtsCCurve

/-!
# Theorem `pts`, case (C): links between the abstract curves and the points `x_σ`

* polynomial identities for `quadPoly` and the linear substitutions `substL`;
* `IsCurve.bezout_proj`: Bézout for pulled back quadrics, with double points at the vertices;
* generation of function fields by a ring map (`Subfield.closure`);
* `tang_map_retract`: the tangent space is unchanged under a linear embedding with a retraction;
* linear general position of the projected points.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial
open scoped Classical

section Poly

variable {Ω : Type*} [Field Ω] {n : ℕ}

theorem eval_substL (pr : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) (x : Fin (n + 1) → Ω)
    (f : MvPolynomial (Fin (n + 1)) Ω) :
    eval x (substL pr f) = eval (fun m => lc (pr (Pi.single m 1)) x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [substL_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, substL_X, eval_linPoly]

theorem quadPoly_add (q q' : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    quadPoly (q + q') = quadPoly q + quadPoly q' := by
  simp only [quadPoly, bq, QuadraticMap.coeFn_add, QuadraticMap.polar_add, Pi.add_apply, add_div, map_add, add_mul,
    Finset.sum_add_distrib]

variable [Infinite Ω]

theorem quadPoly_linMulLin (h2 : (2 : Ω) ≠ 0) (c c' : Fin (n + 1) → Ω) :
    quadPoly (QuadraticMap.linMulLin (lc c) (lc c')) = linPoly c * linPoly c' := by
  apply MvPolynomial.funext
  intro x
  rw [eval_quadPoly h2, QuadraticMap.linMulLin_apply, map_mul, eval_linPoly, eval_linPoly]

theorem substL_quadPoly (h2 : (2 : Ω) ≠ 0) (pr : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω)
    (π : (Fin (n + 1) → Ω) →ₗ[Ω] Fin (n + 1) → Ω) (hpr : ∀ c x, lc (pr c) x = lc c (π x))
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    substL pr (quadPoly q) = quadPoly (q.comp π) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_substL, eval_quadPoly h2, eval_quadPoly h2, QuadraticMap.comp_apply]
  congr 1
  funext m
  rw [hpr, lc_single_left]

theorem substL_linPoly (pr : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω)
    (π : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) (hpr : ∀ c x, lc (pr c) x = lc c (π x))
    (c : Fin (n + 1) → Ω) : substL pr (linPoly c) = linPoly (pr c) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_substL, eval_linPoly, eval_linPoly, hpr]
  congr 1
  funext m
  rw [hpr, lc_single_left]

end Poly

section Gen

theorem closure_eq_top_of_ratio {A K : Type*} [CommRing A] [Field K] (φ : A →+* K)
    (h : ∀ y, ∃ f g, φ g ≠ 0 ∧ y = φ f / φ g) : Subfield.closure (Set.range φ) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨f, g, -, rfl⟩ := h y
  exact div_mem (Subfield.subset_closure ⟨f, rfl⟩) (Subfield.subset_closure ⟨g, rfl⟩)

theorem ratio_of_closure_eq_top {A K : Type*} [CommRing A] [Field K] (φ : A →+* K)
    (h : Subfield.closure (Set.range φ) = ⊤) (y : K) : ∃ f g, φ g ≠ 0 ∧ y = φ f / φ g := by
  have hy : y ∈ Subfield.closure (Set.range φ) := by rw [h]; exact Subfield.mem_top y
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hy
  have hS : Subring.closure (Set.range φ) = φ.range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  rw [hS] at ha hb
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  by_cases hg : φ g = 0
  · exact ⟨0, 1, by simp, by simp [hg]⟩
  · exact ⟨f, g, hg, rfl⟩

theorem range_le_closure {σ Ω K : Type*} [Field Ω] [Field K] (φ ψ : MvPolynomial σ Ω →+* K)
    (hC : ∀ c, φ (C c) ∈ Subfield.closure (Set.range ψ))
    (hX : ∀ m, φ (X m) ∈ Subfield.closure (Set.range ψ)) :
    Set.range φ ⊆ Subfield.closure (Set.range ψ) := by
  rintro _ ⟨f, rfl⟩
  induction f using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p m hp => rw [map_mul]; exact mul_mem hp (hX m)

theorem closure_eq_top_of_le {σ Ω K : Type*} [Field Ω] [Field K] (φ ψ : MvPolynomial σ Ω →+* K)
    (hφ : Subfield.closure (Set.range φ) = ⊤)
    (hC : ∀ c, φ (C c) ∈ Subfield.closure (Set.range ψ))
    (hX : ∀ m, φ (X m) ∈ Subfield.closure (Set.range ψ)) :
    Subfield.closure (Set.range ψ) = ⊤ := by
  rw [eq_top_iff, ← hφ, Subfield.closure_le]
  exact range_le_closure φ ψ hC hX

end Gen

section Bez

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K]

theorem ord_ge_of_val_le {Q : Place k' K} {f : K} (hf : f ≠ 0) {j : ℤ}
    (h : Q.valuation f ≤ WithZero.exp (-j)) : j ≤ Q.ord f := by
  have e := (Q.ord_eq_iff_valuation_eq_exp_neg hf).mp rfl
  rw [e, WithZero.exp_le_exp] at h
  omega

theorem val_eval₂_quadPoly_le {Q : Place k' K} {ι : Ω →+* K} (hι : Triv Q ι)
    (z : Fin (n + 1) → K) (hz : ∀ m, Q.valuation (z m) ≤ WithZero.exp (-1))
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    Q.valuation (eval₂Hom ι z (quadPoly q)) ≤ WithZero.exp (-2) := by
  simp only [quadPoly, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  apply Valuation.map_sum_le
  intro a _
  apply Valuation.map_sum_le
  intro b _
  rw [Valuation.map_mul, Valuation.map_mul]
  calc _ ≤ 1 * WithZero.exp (-1) * WithZero.exp (-1) :=
        mul_le_mul' (mul_le_mul' (hι.le_one _) (hz a)) (hz b)
    _ = WithZero.exp (-2) := by rw [one_mul, ← WithZero.exp_add]; norm_num

theorem near_lin_of {ε : Ω →+* k'} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}
    (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c)) {Q : Place k' K} {h : K}
    {z : Fin (n + 1) → Ω} (hh : ∀ m, Near Q ((algebraMap k' K).comp ε) (h * Φ (X m)) (z m))
    (c : Fin (n + 1) → Ω) :
    Near Q ((algebraMap k' K).comp ε) (h * Φ (linPoly c)) (lc c z) := by
  have hι := triv_algebraMap Q ε
  rw [map_linPoly (ι := (algebraMap k' K).comp ε) hC, Finset.mul_sum, lc_apply]
  refine Near.sum _ fun m _ => ?_
  rw [mul_left_comm]
  exact (near_const (c m)).mul hι (hh m)

variable {ε : Ω →+* k'} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K} {G : Divisor k' K}
  {P : E → Place k' K} {S : Set E} {v : E → Fin (n + 1) → Ω}

/-- The order of the scaling at a point of the curve is bounded by `G`. -/
theorem IsCurve.ord_scale_le (hc : IsCurve ε Φ G P S v) {σ : E} (hσ : σ ∈ S) {h : K}
    (hh : ∀ m, Near (P σ) ((algebraMap k' K).comp ε) (h * Φ (X m)) (v σ m)) :
    h ≠ 0 ∧ (P σ).ord h ≤ G.coeff (P σ) := by
  have hι := triv_algebraMap (P σ) ε
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp (hc.ne σ hσ)
  have h0 : h * Φ (X m₀) ≠ 0 := (hh m₀).ne_zero hι hm₀
  have hh0 : h ≠ 0 := left_ne_zero_of_mul h0
  have hX0 : Φ (X m₀) ≠ 0 := right_ne_zero_of_mul h0
  have hord0 : (P σ).ord (h * Φ (X m₀)) = 0 := ord_eq_zero_of_near hι (hh m₀) hm₀
  rw [Place.ord_mul _ hh0 hX0] at hord0
  have hXG := (mem_riemannRochSpace_iff_neg_le_ord hX0).mp (hc.mem m₀) (P σ)
  exact ⟨hh0, by omega⟩

/-- **Bézout for pulled back quadrics**, with double points where the projection vanishes. -/
theorem IsCurve.bezout_proj (hK : IsFunctionField k' K) (hdeg : ∀ Q : Place k' K, Q.degree = 1)
    (hc : IsCurve ε Φ G P S v) (h2 : (2 : Ω) ≠ 0)
    (pr π : (Fin (n + 1) → Ω) → Fin (n + 1) → Ω) (hpr : ∀ c x, lc (pr c) x = lc c (π x))
    (T₁ T₂ : Finset E) (hT₁ : ∀ σ ∈ T₁, σ ∈ S) (hT₂ : ∀ σ ∈ T₂, σ ∈ S) (hdisj : Disjoint T₁ T₂)
    (hinj : Set.InjOn P ↑(T₁ ∪ T₂))
    (hT : 2 * Divisor.degree G < (T₁.card : ℤ) + 2 * T₂.card)
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) (hq₁ : ∀ σ ∈ T₁, q (π (v σ)) = 0)
    (hq₂ : ∀ σ ∈ T₂, π (v σ) = 0) :
    Φ (substL pr (quadPoly q)) = 0 := by
  set ι := (algebraMap k' K).comp ε with hιdef
  set Ψ := Φ.comp (substL pr) with hΨ
  have hΨC : ∀ c, Ψ (C c) = ι c := fun c => by
    rw [hΨ, RingHom.comp_apply, substL_C, hc.hC]; rfl
  have hΨX : ∀ m, Ψ (X m) = Φ (linPoly (pr (Pi.single m 1))) := fun m => by
    rw [hΨ, RingHom.comp_apply, substL_X]
  show Ψ (quadPoly q) = 0
  set f := Ψ (quadPoly q) with hf
  have hfL : f ∈ riemannRochSpace (G + G) := by
    rw [hf, map_quadPoly hΨC]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    rw [mul_assoc, hιdef, RingHom.comp_apply, ← Algebra.smul_def, hΨX, hΨX]
    exact Submodule.smul_mem _ _ (mul_mem_riemannRochSpace_add
      (map_linPoly_mem hc.hC hc.mem _) (map_linPoly_mem hc.hC hc.mem _))
  have hT1 : ∀ σ ∈ T₁, P σ ∉ T₂.image P := by
    intro σ hσ hσ2
    obtain ⟨τ, hτ, hPτ⟩ := Finset.mem_image.mp hσ2
    have := hinj (Finset.mem_union_right _ hτ) (Finset.mem_union_left _ hσ) hPτ
    subst this
    exact Finset.disjoint_left.mp hdisj hσ hτ
  let mult : Place k' K → ℕ := fun Q => if Q ∈ T₂.image P then 2 else 1
  refine bezout hK hdeg hfL ((T₁ ∪ T₂).image P) mult ?_ ?_
  · intro Q hQ hf0
    obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hQ
    have hσ : σ ∈ S := (Finset.mem_union.mp hσT).elim (hT₁ σ) (hT₂ σ)
    obtain ⟨h, hh⟩ := hc.near σ hσ
    have hι := triv_algebraMap (P σ) ε
    obtain ⟨hh0, hordh⟩ := hc.ord_scale_le hσ hh
    have hΨh : ∀ m, Near (P σ) ι (h * Ψ (X m)) (π (v σ) m) := by
      intro m
      have := near_lin_of hc.hC hh (pr (Pi.single m 1))
      rwa [hpr, lc_single_left, ← hΨX] at this
    have key : (P σ).valuation (h ^ 2 * f) ≤ WithZero.exp (-(mult (P σ) : ℤ)) := by
      rw [hf, ← eval₂_quadPoly hΨC h q]
      by_cases hσ2 : σ ∈ T₂
      · have hm : mult (P σ) = 2 := if_pos (Finset.mem_image_of_mem P hσ2)
        rw [hm]
        apply val_eval₂_quadPoly_le hι
        intro m
        have := hΨh m
        rw [hq₂ σ hσ2] at this
        exact EnlargeSym.le_exp_neg_one_of_lt_one (this.val_lt_one)
      · have hσ1 : σ ∈ T₁ := (Finset.mem_union.mp hσT).resolve_right hσ2
        have hm : mult (P σ) = 1 := if_neg (hT1 σ hσ1)
        rw [hm]
        have hn := near_eval₂ hι (fun m => h * Ψ (X m)) (π (v σ)) hΨh (quadPoly q)
        rw [eval_quadPoly h2, hq₁ σ hσ1] at hn
        exact EnlargeSym.le_exp_neg_one_of_lt_one hn.val_lt_one
    have hge := ord_ge_of_val_le (mul_ne_zero (pow_ne_zero 2 hh0) hf0) key
    rw [Place.ord_mul _ (pow_ne_zero 2 hh0) hf0, Place.ord_pow] at hge
    rw [WeilDivisor.coeff_add]
    push_cast at hge ⊢
    omega
  · rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab), Finset.sum_union hdisj]
    have e1 : ∑ x ∈ T₁, (mult (P x) : ℤ) = T₁.card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      dsimp only [mult]; rw [if_neg (hT1 σ hσ)]
    have e2 : ∑ x ∈ T₂, (mult (P x) : ℤ) = 2 * T₂.card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      dsimp only [mult]; rw [if_pos (Finset.mem_image_of_mem P hσ)]; norm_num
    rw [e1, e2, map_add]
    omega

end Bez

section Retract

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem exists_dual_ne {W : Type*} [AddCommGroup W] [Module K W] {x : W} (hx : x ≠ 0) :
    ∃ f : Module.Dual K W, f x ≠ 0 := by
  by_contra h
  push_neg at h
  exact hx ((Module.forall_dual_apply_eq_zero_iff K x).mp h)

theorem polar_comp (q : QuadraticForm K V) (f : V' →ₗ[K] V) (x y : V') :
    QuadraticMap.polar (q.comp f) x y = QuadraticMap.polar q (f x) (f y) := by
  simp [QuadraticMap.polar, QuadraticMap.comp_apply, map_add]

/-- The tangent space of a linearly embedded point set with a retraction. -/
theorem tang_map_retract {ι : Type*} (f : V' →ₗ[K] V) (g : V →ₗ[K] V') (hgf : ∀ x, g (f x) = x)
    (Q : ι → V') (i : ι) (hQi : Q i ≠ 0) :
    tang K (fun s => f (Q s)) i = (tang K Q i).map f := by
  ext τ
  constructor
  · intro hτ
    have hτf : f (g τ) = τ := by
      by_contra hne
      have hδ : τ - f (g τ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      obtain ⟨β, hβ⟩ := exists_dual_ne (K := K) hδ
      obtain ⟨γ, hγ⟩ := exists_dual_ne (K := K) hQi
      let α : Module.Dual K V := β ∘ₗ (LinearMap.id - f ∘ₗ g)
      have hαf : ∀ x, α (f x) = 0 := fun x => by
        simp [α, hgf]
      have hατ : α τ = β (τ - f (g τ)) := by simp [α]
      have := hτ (QuadraticMap.linMulLin α (γ ∘ₗ g)) (fun s => by
        rw [QuadraticMap.linMulLin_apply, hαf, zero_mul])
      rw [polar_linMulLin, hαf, hατ] at this
      simp only [LinearMap.coe_comp, Function.comp_apply, hgf, zero_mul, zero_add] at this
      exact mul_ne_zero hβ hγ this
    refine ⟨g τ, fun q' hq' => ?_, hτf⟩
    have := hτ (q'.comp g) (fun s => by rw [QuadraticMap.comp_apply, hgf]; exact hq' s)
    rwa [polar_comp, hgf] at this
  · rintro ⟨τ', hτ', rfl⟩ q hq
    have := hτ' (q.comp f) (fun s => by rw [QuadraticMap.comp_apply]; exact hq s)
    rwa [polar_comp] at this

theorem finrank_tang_retract [FiniteDimensional K V'] {ι : Type*} (f : V' →ₗ[K] V)
    (g : V →ₗ[K] V') (hgf : ∀ x, g (f x) = x) (Q : ι → V') (i : ι) (hQi : Q i ≠ 0) :
    finrank K (tang K (fun s => f (Q s)) i) = finrank K (tang K Q i) := by
  have hinj : Function.Injective f := fun a b hab => by
    have := congrArg g hab; rwa [hgf, hgf] at this
  rw [tang_map_retract f g hgf Q i hQi]
  exact (Submodule.equivMapOfInjective f hinj _).finrank_eq.symm

end Retract

end Castelnuovo.PtsC
