import Castelnuovo.PtsCRest1

/-!
# Theorem `pts`, case (C): representatives of curves in other function fields

* generation by dehomogenizations does not depend on the normalizing form;
* a ring map `A` *represents* `Φ` through `e : K₂ ≃+* K₁` if `A(ℓ_c) = h · e(Φ(ℓ_c))`;
  then `deh A = e ∘ deh Φ`, quadrics correspond, and places through points correspond;
* `IsCurve.uniq`: the place of a curve through a point with the cotangent condition is unique,
  and the cotangent generator is a uniformizer there.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Enlarge
open scoped Classical

section Gen

variable {Ω : Type*} [Field Ω] {n : ℕ} {K : Type*} [Field K] {ι : Ω →+* K}
  {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}

theorem deh_closure_le (hC : ∀ c, Φ (C c) = ι c) (ν : Fin (n + 1) → Ω) {ν' : Fin (n + 1) → Ω}
    (hν' : Φ (linPoly ν') ≠ 0) :
    Subfield.closure (Set.range (deh ι Φ ν)) ≤ Subfield.closure (Set.range (deh ι Φ ν')) := by
  rw [Subfield.closure_le]
  apply range_le_closure
  · intro c
    rw [deh_C, ← deh_C (ι := ι) (Φ := Φ) ν' c]
    exact Subfield.subset_closure ⟨_, rfl⟩
  · intro m
    rw [deh_X]
    by_cases hν : Φ (linPoly ν) = 0
    · rw [hν, div_zero]; exact zero_mem _
    have e : Φ (X m) / Φ (linPoly ν) = deh ι Φ ν' (X m) / deh ι Φ ν' (linPoly ν) := by
      rw [deh_X, deh_linPoly hC]; field_simp
    rw [e]
    exact div_mem (Subfield.subset_closure ⟨_, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)

theorem gen_of_gen (hC : ∀ c, Φ (C c) = ι c) {ν ν' : Fin (n + 1) → Ω}
    (hν' : Φ (linPoly ν') ≠ 0) (h : Subfield.closure (Set.range (deh ι Φ ν)) = ⊤) :
    Subfield.closure (Set.range (deh ι Φ ν')) = ⊤ :=
  eq_top_iff.mpr (h ▸ deh_closure_le hC ν hν')

/-- Two ring maps from a field agreeing on a generating set agree. -/
theorem ringHom_eq_of_closure {K₁ K₂ : Type*} [Field K₁] [Field K₂] {s : Set K₁}
    (hs : Subfield.closure s = ⊤) (f g : K₁ →+* K₂) (hfg : ∀ x ∈ s, f x = g x) : f = g := by
  ext x
  have hx : x ∈ Subfield.closure s := hs ▸ Subfield.mem_top x
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hfg x hx
  | one => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | inv x _ hx => simp [hx]
  | mul x y _ _ hx hy => simp [hx, hy]

end Gen

section Rep

variable {Ω : Type*} [Field Ω] {n : ℕ}
variable {k₁ K₁ k₂ K₂ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁] [Field k₂] [Field K₂]
  [Algebra k₂ K₂] {ε₁ : Ω →+* k₁} {ε₂ : Ω →+* k₂}
  {A : MvPolynomial (Fin (n + 1)) Ω →+* K₁} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K₂}
  {e : K₂ ≃+* K₁} {h : K₁}

theorem rep_X (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c))) (m : Fin (n + 1)) :
    A (X m) = h * e (Φ (X m)) := by
  have := hrep (Pi.single m 1); rwa [linPoly_single] at this

theorem deh_rep (hA : ∀ c, A (C c) = algebraMap k₁ K₁ (ε₁ c))
    (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c))
    (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c))) (hh : h ≠ 0) (ν : Fin (n + 1) → Ω) :
    deh ((algebraMap k₁ K₁).comp ε₁) A ν =
      e.toRingHom.comp (deh ((algebraMap k₂ K₂).comp ε₂) Φ ν) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, deh_C, deh_C, RingHom.comp_apply, RingHom.comp_apply]
    exact (he c).symm
  · intro m
    rw [RingHom.comp_apply, deh_X, deh_X, rep_X hrep, hrep ν, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_div₀, mul_div_mul_left _ _ hh]

theorem quad_rep (hA : ∀ c, A (C c) = algebraMap k₁ K₁ (ε₁ c))
    (hΦ : ∀ c, Φ (C c) = algebraMap k₂ K₂ (ε₂ c))
    (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c))
    (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c)))
    (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    A (quadPoly q) = h ^ 2 * e (Φ (quadPoly q)) := by
  rw [map_quadPoly (ι := (algebraMap k₁ K₁).comp ε₁) hA,
    map_quadPoly (ι := (algebraMap k₂ K₂).comp ε₂) hΦ]
  simp only [map_sum, map_mul, Finset.mul_sum, rep_X hrep, RingHom.comp_apply, he]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable (hε₁ : Function.Surjective ε₁) (hε₂ : Function.Surjective ε₂)

include hε₁ in
theorem nearPt_rep_symm (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c))
    (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c))) (hh : h ≠ 0)
    {Q₂ : Place k₂ K₂} {v : Fin (n + 1) → Ω}
    (hQ : NearPt Q₂ ((algebraMap k₂ K₂).comp ε₂) Φ v) :
    NearPt (pullQ hε₁ e.symm (he_symm e he) Q₂) ((algebraMap k₁ K₁).comp ε₁) A v := by
  obtain ⟨g, hg⟩ := hQ
  refine ⟨e g / h, fun m => ?_⟩
  rw [near_pullQ, rep_X hrep]
  have : e.symm (e g / h * (h * e (Φ (X m)))) = g * Φ (X m) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hh, ← map_mul,
      RingEquiv.symm_apply_apply]
  rw [this]
  exact hg m

include hε₂ in
theorem nearPt_rep (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c))
    (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c)))
    {Q₁ : Place k₁ K₁} {v : Fin (n + 1) → Ω}
    (hQ : NearPt Q₁ ((algebraMap k₁ K₁).comp ε₁) A v) :
    NearPt (pullQ hε₂ e he Q₁) ((algebraMap k₂ K₂).comp ε₂) Φ v := by
  obtain ⟨g, hg⟩ := hQ
  refine ⟨e.symm (g * h), fun m => ?_⟩
  rw [near_pullQ, map_mul, RingEquiv.apply_symm_apply, mul_assoc, ← rep_X hrep]
  exact hg m

include hε₁ hε₂ in
theorem pullQ_pullQ (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c))
    (Q₁ : Place k₁ K₁) :
    pullQ hε₁ e.symm (he_symm e he) (pullQ hε₂ e he Q₁) = Q₁ := by
  apply Place.ext
  ext x
  rw [pullQ_valuation, pullQ_valuation, RingEquiv.apply_symm_apply]

include hε₁ hε₂ in
/-- Uniqueness of places through a point transports along a representative. -/
theorem uniq_rep (he : ∀ c, e (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c))
    (hrep : ∀ c, A (linPoly c) = h * e (Φ (linPoly c)))
    {v : Fin (n + 1) → Ω} {P₂ : Place k₂ K₂}
    (huniq : ∀ Q, NearPt Q ((algebraMap k₂ K₂).comp ε₂) Φ v → Q = P₂)
    {Q₁ : Place k₁ K₁} (hQ : NearPt Q₁ ((algebraMap k₁ K₁).comp ε₁) A v) :
    Q₁ = pullQ hε₁ e.symm (he_symm e he) P₂ := by
  rw [← huniq _ (nearPt_rep hε₂ he hrep hQ), pullQ_pullQ hε₁ hε₂ he]

end Rep

section Uniq

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K] {ε : Ω →+* k'}
  {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K} {G : Divisor k' K} {P : E → Place k' K} {S : Set E}
  {v : E → Fin (n + 1) → Ω}

theorem exists_norm {x : Fin (n + 1) → Ω} (hx : x ≠ 0) : ∃ ν : Fin (n + 1) → Ω, lc ν x = 1 := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hx
  refine ⟨(x m)⁻¹ • Pi.single m 1, ?_⟩
  rw [lc_smul_left, lc_single_left]
  exact inv_mul_cancel₀ hm

/-- **The place of a curve through a point with the cotangent condition is unique.** -/
theorem IsCurve.uniq (h2 : (2 : Ω) ≠ 0) (hc : IsCurve ε Φ G P S v)
    (hS : ∀ σ, v σ ≠ 0 → σ ∈ S)
    (hq : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → Φ (quadPoly q) = 0)
    {i : E} (hi : i ∈ S) (htang : finrank Ω (tang Ω v i) ≤ 2) {σ₁ σ₂ : E}
    (hli : LinearIndependent Ω ![v σ₁, v σ₂]) {ν₀ : Fin (n + 1) → Ω}
    (hν₀ : Φ (linPoly ν₀) ≠ 0)
    (hgen : Subfield.closure (Set.range (deh ((algebraMap k' K).comp ε) Φ ν₀)) = ⊤) :
    ∃ (ν : Fin (n + 1) → Ω) (t : MvPolynomial (Fin (n + 1)) Ω), lc ν (v i) = 1 ∧
      eval (v i) t = 0 ∧ ∀ Q : Place k' K, NearPt Q ((algebraMap k' K).comp ε) Φ (v i) →
        Q = P i ∧ Q.ord (deh ((algebraMap k' K).comp ε) Φ ν t) = 1 := by
  obtain ⟨ν, hν⟩ := exists_norm (hc.ne i hi)
  have hν0 : Φ (linPoly ν) ≠ 0 := hc.linPoly_ne hi (by rw [hν]; exact one_ne_zero)
  have hgen' := gen_of_gen hc.hC' hν0 hgen
  obtain ⟨hI, t, htm, hcot, ht⟩ := hc.exists_cot h2 hS hq hi hν htang hli
  refine ⟨ν, t, hν, htm, fun Q hQ => ?_⟩
  have hPi : NearPt (P i) ((algebraMap k' K).comp ε) Φ (v i) := hc.near i hi
  obtain ⟨h1, h2'⟩ := unique_place hc.hC hν hI htm hcot ht hgen' hQ hPi
  exact ⟨h1, h2'⟩

end Uniq

section Ord2

variable {k₀ Ω K : Type*} [Field k₀] [Field Ω] [Field K] [Algebra k₀ K]
  {Q : Place k₀ K} {ι : Ω →+* K}

theorem val_sub_eval₂_le (hι : Triv Q ι) {θ : WithZero (Multiplicative ℤ)} (hθ : θ ≤ 1)
    {σ : Type*} (Z : σ → K) (x : σ → Ω) (h : ∀ i, Q.valuation (Z i - ι (x i)) ≤ θ)
    (f : MvPolynomial σ Ω) :
    Q.valuation (eval₂Hom ι Z f - ι (eval x f)) ≤ θ := by
  have hZ : ∀ i, Q.valuation (Z i) ≤ 1 := by
    intro i
    have e : Z i = (Z i - ι (x i)) + ι (x i) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le ((h i).trans hθ) (hι.le_one _))
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval₂Hom ι Z (p + q) - ι (eval x (p + q)) =
        (eval₂Hom ι Z p - ι (eval x p)) + (eval₂Hom ι Z q - ι (eval x q)) := by
      simp only [map_add]; ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    have e : eval₂Hom ι Z (p * X i) - ι (eval x (p * X i)) =
        (eval₂Hom ι Z p - ι (eval x p)) * Z i + ι (eval x p) * (Z i - ι (x i)) := by
      simp only [map_mul, eval₂Hom_X', eval_X]; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ θ * 1 := mul_le_mul' hp (hZ i)
        _ = θ := mul_one θ
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * θ := mul_le_mul' (hι.le_one _) (h i)
        _ = θ := one_mul θ

end Ord2

end Castelnuovo.PtsC
