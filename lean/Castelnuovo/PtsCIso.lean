import Castelnuovo.PtsCLink

/-!
# Theorem `pts`, case (C): isomorphisms of curves and transport of places

* `NearPt`: a place where the scaled coordinates of `Φ` have the value `v`;
* `unique_place`: at a point with the cotangent condition, at most one place lies over the point;
* `exists_equiv_deh`: Tool T plus generation gives an isomorphism of function fields;
* transport of places, orders and values along ring isomorphisms.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Enlarge
open scoped Classical

section NearPt

variable {Ω : Type*} [Field Ω] {n : ℕ}
variable {k' K : Type*} [Field k'] [Field K] [Algebra k' K]

/-- `Φ` passes through `v` at `Q` (after scaling). -/
def NearPt (Q : Place k' K) (ι : Ω →+* K) (Φ : MvPolynomial (Fin (n + 1)) Ω →+* K)
    (v : Fin (n + 1) → Ω) : Prop :=
  ∃ h : K, ∀ m, Near Q ι (h * Φ (X m)) (v m)

variable {ε : Ω →+* k'} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}

theorem NearPt.deh_near {Q : Place k' K} {v : Fin (n + 1) → Ω}
    (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c))
    (hQ : NearPt Q ((algebraMap k' K).comp ε) Φ v) {ν : Fin (n + 1) → Ω} (hν : lc ν v = 1)
    (f : MvPolynomial (Fin (n + 1)) Ω) :
    Near Q ((algebraMap k' K).comp ε) (deh ((algebraMap k' K).comp ε) Φ ν f) (eval v f) := by
  obtain ⟨h, hh⟩ := hQ
  have hι := triv_algebraMap Q ε
  have hl := near_lin_of hC hh
  have hν' := hl ν
  rw [hν] at hν'
  have hh0 : h * Φ (linPoly ν) ≠ 0 := hν'.ne_zero hι one_ne_zero
  have h0 : h ≠ 0 := left_ne_zero_of_mul hh0
  apply near_eval₂ hι
  intro m
  have := (hl (Pi.single m 1)).div hι hν' one_ne_zero
  rw [lc_single_left, div_one, linPoly_single, mul_div_mul_left _ _ h0] at this
  exact this

theorem NearPt.lin {Q : Place k' K} {v : Fin (n + 1) → Ω}
    (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c))
    (hQ : NearPt Q ((algebraMap k' K).comp ε) Φ v) :
    ∃ h : K, ∀ c, Near Q ((algebraMap k' K).comp ε) (h * Φ (linPoly c)) (lc c v) := by
  obtain ⟨h, hh⟩ := hQ
  exact ⟨h, near_lin_of hC hh⟩

/-- **Unibranch**: two places over a point with the cotangent condition coincide, and the
cotangent generator is a uniformizer. -/
theorem unique_place (hC : ∀ c, Φ (C c) = algebraMap k' K (ε c)) {v : Fin (n + 1) → Ω}
    {ν : Fin (n + 1) → Ω} (hν : lc ν v = 1) {I : Ideal (MvPolynomial (Fin (n + 1)) Ω)}
    (hI : I ≤ RingHom.ker (deh ((algebraMap k' K).comp ε) Φ ν)) {t : MvPolynomial (Fin (n + 1)) Ω}
    (htm : eval v t = 0)
    (hcot : RingHom.ker (eval v) ≤ Ideal.span {t} ⊔ RingHom.ker (eval v) ^ 2 ⊔ I)
    (ht : deh ((algebraMap k' K).comp ε) Φ ν t ≠ 0)
    (hgen : Subfield.closure (Set.range (deh ((algebraMap k' K).comp ε) Φ ν)) = ⊤)
    {Q Q' : Place k' K} (hQ : NearPt Q ((algebraMap k' K).comp ε) Φ v)
    (hQ' : NearPt Q' ((algebraMap k' K).comp ε) Φ v) :
    Q = Q' ∧ Q.ord (deh ((algebraMap k' K).comp ε) Φ ν t) = 1 := by
  have hcot' : RingHom.ker (eval v) ≤ Ideal.span {t} ⊔ RingHom.ker (eval v) ^ 2 ⊔
      RingHom.ker (deh ((algebraMap k' K).comp ε) Φ ν) :=
    hcot.trans (sup_le_sup_left hI _)
  exact unibranch (deh ((algebraMap k' K).comp ε) Φ ν) (eval v) t htm hcot' ht
    (ratio_of_closure_eq_top _ hgen) (triv_algebraMap Q ε) (triv_algebraMap Q' ε)
    (hQ.deh_near hC hν) (hQ'.deh_near hC hν)

end NearPt

section Equiv

variable {Ω : Type*} [Field Ω] {n : ℕ} {E : Type*}

/-- **Tool T plus generation gives an isomorphism.** -/
theorem exists_equiv_deh (h2 : (2 : Ω) ≠ 0) {v : E → Fin (n + 1) → Ω}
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
    (htang : finrank Ω (tang Ω v i) ≤ 2) {σ₁ σ₂ : E} (hli : LinearIndependent Ω ![v σ₁, v σ₂])
    (hg₁ : Subfield.closure (Set.range (deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν)) = ⊤)
    (hg₂ : Subfield.closure (Set.range (deh ((algebraMap k₂ K₂).comp ε₂) Φ₂ ν)) = ⊤) :
    ∃ e : K₁ ≃+* K₂, ∀ f, e (deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν f) =
      deh ((algebraMap k₂ K₂).comp ε₂) Φ₂ ν f := by
  have hker := ker_deh_eq h2 c₁ c₂ hS₁ hS₂ hq₁ hq₂ hi₁ hi₂ hν htang hli
  obtain ⟨e, he⟩ := exists_hom_of_ker_eq _ _ hker (ratio_of_closure_eq_top _ hg₁)
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨f, g, hg, rfl⟩ := ratio_of_closure_eq_top _ hg₂ y
    refine ⟨deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν f / deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν g, ?_⟩
    rw [map_div₀, he, he]
  exact ⟨RingEquiv.ofBijective e ⟨e.injective, hsurj⟩, he⟩

end Equiv

section Transport

variable {Ω : Type*} [Field Ω]
variable {k₁ K₁ k₂ K₂ : Type*} [Field k₁] [Field K₁] [Algebra k₁ K₁] [Field k₂] [Field K₂]
  [Algebra k₂ K₂] {ε₁ : Ω →+* k₁} {ε₂ : Ω →+* k₂} (hε₁ : Function.Surjective ε₁)
  (hε₂ : Function.Surjective ε₂) (e : K₁ ≃+* K₂)
  (he : ∀ c, e (algebraMap k₁ K₁ (ε₁ c)) = algebraMap k₂ K₂ (ε₂ c))

include hε₁ he in
theorem triv_pull (Q : Place k₂ K₂) :
    ∀ c : k₁, c ≠ 0 → Q.valuation (e (algebraMap k₁ K₁ c)) = 1 := by
  intro c hc
  obtain ⟨c', rfl⟩ := hε₁ c
  rw [he]
  exact val_const_eq_one Q ((map_ne_zero ε₂).mpr (fun h => hc (by rw [h, map_zero])))

/-- The place of `K₁` corresponding to a place of `K₂`. -/
noncomputable def pullQ (Q : Place k₂ K₂) : Place k₁ K₁ := pullPlace e Q (triv_pull hε₁ e he Q)

theorem pullQ_valuation (Q : Place k₂ K₂) (x : K₁) :
    (pullQ hε₁ e he Q).valuation x = Q.valuation (e x) := rfl

theorem pullQ_ord (Q : Place k₂ K₂) (x : K₁) : (pullQ hε₁ e he Q).ord x = Q.ord (e x) := by
  simp only [Place.ord_def, pullQ_valuation]

theorem near_pullQ (Q : Place k₂ K₂) (f : K₁) (c : Ω) :
    Near (pullQ hε₁ e he Q) ((algebraMap k₁ K₁).comp ε₁) f c ↔
      Near Q ((algebraMap k₂ K₂).comp ε₂) (e f) c := by
  unfold Near
  rw [pullQ_valuation, map_sub, RingHom.comp_apply, he]
  rfl

include he in
theorem he_symm : ∀ c, e.symm (algebraMap k₂ K₂ (ε₂ c)) = algebraMap k₁ K₁ (ε₁ c) := by
  intro c
  rw [← he c, RingEquiv.symm_apply_apply]

include hε₂ in
/-- Every place of `K₁` comes from a place of `K₂`. -/
theorem exists_pullQ (Q₁ : Place k₁ K₁) : ∃ Q₂ : Place k₂ K₂, pullQ hε₁ e he Q₂ = Q₁ := by
  refine ⟨pullQ hε₂ e.symm (he_symm e he) Q₁, ?_⟩
  apply Place.ext
  ext x
  rw [pullQ_valuation, pullQ_valuation, RingEquiv.symm_apply_apply]

theorem pullQ_injective : Function.Injective (pullQ hε₁ e he) := by
  intro Q Q' h
  apply Place.ext
  ext y
  have := congrArg (fun P : Place k₁ K₁ => P.valuation (e.symm y)) h
  simpa [pullQ_valuation] using this

end Transport

end Castelnuovo.PtsC
