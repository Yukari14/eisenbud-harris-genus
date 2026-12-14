import Castelnuovo.PtsCLocal
import Castelnuovo.EnlargeFits

/-!
# Theorem `pts`, case (C): local algebra of curves at points of embedding dimension one

Generic tools for the restoration of coordinates (`eh_large_ranges.tex`, §6). Constants enter
through an explicit ring map `ι : Ω → K` (so that twisting by automorphisms of `Ω` is free).

* `Near Q ι f c`: the function `f` has value `c` at the place `Q`; closed under ring operations.
* `unibranch`: at a point whose cotangent space is spanned by `t` modulo `ker φ`, there is at
  most one place through the point, and `φ t` is a uniformizer there.
-/

namespace Castelnuovo.PtsC

open Castelnuovo.Enlarge TauCeti

section Near

variable {k₀ Ω K : Type*} [Field k₀] [Field Ω] [Field K] [Algebra k₀ K]
variable (Q : Place k₀ K) (ι : Ω →+* K)

/-- `f` has value `c` at `Q`. -/
def Near (f : K) (c : Ω) : Prop := Q.valuation (f - ι c) < 1

/-- The constants `ι Ω` are units at `Q`. -/
def Triv : Prop := ∀ c : Ω, c ≠ 0 → Q.valuation (ι c) = 1

variable {Q ι}

theorem Triv.le_one (hι : Triv Q ι) (c : Ω) : Q.valuation (ι c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, Valuation.map_zero]; exact zero_le'
  · rw [hι c hc]

theorem triv_algebraMap {k' : Type*} [Field k'] [Algebra k' K] (Q : Place k' K) (e : Ω →+* k') :
    Triv Q ((algebraMap k' K).comp e) := fun c hc =>
  val_const_eq_one Q ((map_ne_zero e).mpr hc)

variable (hι : Triv Q ι)
include hι

theorem Near.le_one {f : K} {c : Ω} (h : Near Q ι f c) : Q.valuation f ≤ 1 := by
  have e : f = (f - ι c) + ι c := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le h.le (hι.le_one c))

theorem Near.val_eq_one {f : K} {c : Ω} (h : Near Q ι f c) (hc : c ≠ 0) : Q.valuation f = 1 := by
  have e : f = (f - ι c) + ι c := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hι c hc]; exact h), hι c hc]

omit hι in
theorem Near.val_lt_one {f : K} (h : Near Q ι f 0) : Q.valuation f < 1 := by
  simpa [Near] using h

omit hι in
theorem near_const (c : Ω) : Near Q ι (ι c) c := by
  simp [Near]

omit hι in
theorem Near.add {f g : K} {c d : Ω} (hf : Near Q ι f c) (hg : Near Q ι g d) :
    Near Q ι (f + g) (c + d) := by
  have e : f + g - ι (c + d) = (f - ι c) + (g - ι d) := by rw [map_add]; ring
  unfold Near; rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hf hg)

omit hι in
theorem Near.neg {f : K} {c : Ω} (hf : Near Q ι f c) : Near Q ι (-f) (-c) := by
  have e : -f - ι (-c) = -(f - ι c) := by rw [map_neg]; ring
  unfold Near; rw [e, Valuation.map_neg]; exact hf

omit hι in
theorem Near.sub {f g : K} {c d : Ω} (hf : Near Q ι f c) (hg : Near Q ι g d) :
    Near Q ι (f - g) (c - d) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Near.mul {f g : K} {c d : Ω} (hf : Near Q ι f c) (hg : Near Q ι g d) :
    Near Q ι (f * g) (c * d) := by
  have e : f * g - ι (c * d) = (f - ι c) * g + ι c * (g - ι d) := by
    rw [map_mul]; ring
  unfold Near; rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    calc Q.valuation (f - ι c) * Q.valuation g
        ≤ Q.valuation (f - ι c) * 1 := mul_le_mul' le_rfl (hg.le_one hι)
      _ < 1 := by rw [mul_one]; exact hf
  · rw [Valuation.map_mul]
    calc Q.valuation (ι c) * Q.valuation (g - ι d)
        ≤ 1 * Q.valuation (g - ι d) := mul_le_mul' (hι.le_one c) le_rfl
      _ < 1 := by rw [one_mul]; exact hg

theorem Near.inv {f : K} {c : Ω} (hf : Near Q ι f c) (hc : c ≠ 0) : Near Q ι f⁻¹ c⁻¹ := by
  have hf1 := hf.val_eq_one hι hc
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf1
  have hιc : ι c ≠ 0 := (map_ne_zero ι).mpr hc
  have e : f⁻¹ - ι c⁻¹ = -(f - ι c) * (f⁻¹ * (ι c)⁻¹) := by
    rw [map_inv₀]; field_simp; ring
  unfold Near; rw [e]
  simp only [Valuation.map_mul, Valuation.map_neg, map_inv₀, hf1, hι c hc, inv_one, mul_one]
  exact hf

theorem Near.div {f g : K} {c d : Ω} (hf : Near Q ι f c) (hg : Near Q ι g d) (hd : d ≠ 0) :
    Near Q ι (f / g) (c / d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact hf.mul hι (hg.inv hι hd)

theorem Near.unique {f : K} {c d : Ω} (hc : Near Q ι f c) (hd : Near Q ι f d) : c = d := by
  by_contra hne
  have e : ι (c - d) = (f - ι d) - (f - ι c) := by rw [map_sub]; ring
  have h1 : Q.valuation (ι (c - d)) < 1 := by
    rw [e]; exact (Valuation.map_sub _ _ _).trans_lt (max_lt hd hc)
  rw [hι _ (sub_ne_zero.mpr hne)] at h1
  exact lt_irrefl _ h1

theorem near_eval₂ {σ : Type*} (Z : σ → K) (x : σ → Ω) (h : ∀ i, Near Q ι (Z i) (x i))
    (f : MvPolynomial σ Ω) :
    Near Q ι (MvPolynomial.eval₂Hom ι Z f) (MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using near_const (Q := Q) (ι := ι) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul hι (h i)

theorem Near.ne_zero {f : K} {c : Ω} (h : Near Q ι f c) (hc : c ≠ 0) : f ≠ 0 := by
  rintro rfl; have := h.val_eq_one hι hc; simp at this

theorem Near.eq_zero {f : K} {c : Ω} (h : Near Q ι f c) (hf : f = 0) : c = 0 := by
  by_contra hc; exact h.ne_zero hι hc hf

end Near

section Unibranch

variable {k₀ Ω K : Type*} [Field k₀] [Field Ω] [Field K] [Algebra k₀ K] {ι : Ω →+* K}
variable {A : Type*} [CommRing A] [IsNoetherianRing A]

theorem ord_eq_zero_of_near {Q : Place k₀ K} (hι : Triv Q ι) {f : K} {c : Ω}
    (h : Near Q ι f c) (hc : c ≠ 0) : Q.ord f = 0 := by
  have h1 := h.val_eq_one hι hc
  have hf : f ≠ 0 := by rintro rfl; simp at h1
  rw [Place.ord_eq_iff_valuation_eq_exp_neg Q hf, neg_zero, WithZero.exp_zero]
  exact h1

theorem ord_pos_of_near {Q : Place k₀ K} {f : K} (h : Near Q ι f 0) (hf : f ≠ 0) :
    0 < Q.ord f :=
  (Q.valuation_lt_one_iff_ord_pos hf).mp h.val_lt_one

/-- **Decomposition at a point of embedding dimension one**: every `φ x ≠ 0` is `φ t ^ j`
times a unit at the point. -/
theorem exists_decomp (φ : A →+* K) (ev : A →+* Ω) (t : A) (htm : ev t = 0)
    (hcot : RingHom.ker ev ≤ Ideal.span {t} ⊔ RingHom.ker ev ^ 2 ⊔ RingHom.ker φ)
    (ht : φ t ≠ 0) (Q : Place k₀ K) (hι : Triv Q ι) (hQ : ∀ x, Near Q ι (φ x) (ev x)) :
    ∀ x, φ x ≠ 0 → ∃ (j : ℕ) (c s : A), ev c ≠ 0 ∧ ev s ≠ 0 ∧ φ x * φ s = φ t ^ j * φ c := by
  obtain ⟨r, hr1, hr⟩ := exists_unit_mul_le (RingHom.ker ev) (RingHom.ker φ) t hcot
  have hevr : ev r = 1 := by
    have := RingHom.mem_ker.mp hr1
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have hφr : φ r ≠ 0 := by
    intro h0
    have := hQ r
    rw [h0, hevr] at this
    have h2 := this.val_eq_one hι one_ne_zero
    simp at h2
  have hordt : 0 < Q.ord (φ t) := ord_pos_of_near (by rw [← htm]; exact hQ t) ht
  have hord0 : ∀ x, φ x ≠ 0 → 0 ≤ Q.ord (φ x) := fun x hx =>
    (Q.mem_integers_iff_ord_nonneg).mp ((Q.mem_integers_iff).mpr ((hQ x).le_one hι))
  have key : ∀ n : ℕ, ∀ x, φ x ≠ 0 → (Q.ord (φ x)).toNat = n →
      ∃ (j : ℕ) (c s : A), ev c ≠ 0 ∧ ev s ≠ 0 ∧ φ x * φ s = φ t ^ j * φ c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn
      by_cases hevx : ev x = 0
      · have hxm : x ∈ RingHom.ker ev := hevx
        have h1 := hr x hxm
        rw [Submodule.mem_sup] at h1
        obtain ⟨a, ha, i, hi, hai⟩ := h1
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        have hrel : φ r * φ x = φ y * φ t := by
          have := congrArg φ hai
          rw [map_add, map_mul, map_mul, RingHom.mem_ker.mp hi, add_zero] at this
          exact this.symm
        have hy : φ y ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hrel
          exact mul_ne_zero hφr hx hrel
        have hordr : Q.ord (φ r) = 0 := ord_eq_zero_of_near hι (by rw [← hevr] at *; exact hQ r)
          one_ne_zero
        have hordy : Q.ord (φ y) = Q.ord (φ x) - Q.ord (φ t) := by
          have := congrArg Q.ord hrel
          rw [Place.ord_mul Q hφr hx, Place.ord_mul Q hy ht, hordr] at this
          omega
        have hy0 := hord0 y hy
        have hx0 := hord0 x hx
        obtain ⟨j, c, s, hc, hs, he⟩ := ih (Q.ord (φ y)).toNat (by omega) y hy rfl
        refine ⟨j + 1, c, r * s, hc, by rw [map_mul, hevr, one_mul]; exact hs, ?_⟩
        calc φ x * φ (r * s) = (φ r * φ x) * φ s := by rw [map_mul]; ring
          _ = (φ y * φ s) * φ t := by rw [hrel]; ring
          _ = φ t ^ (j + 1) * φ c := by rw [he]; ring
      · exact ⟨0, x, 1, hevx, by simp, by simp⟩
  exact fun x hx => key _ x hx rfl

/-- In the decomposition, the order at any place through the point is `j · ord t`. -/
theorem ord_eq_of_decomp {φ : A →+* K} {ev : A →+* Ω} {t : A} {Q : Place k₀ K} (hι : Triv Q ι)
    (hQ : ∀ x, Near Q ι (φ x) (ev x)) (ht : φ t ≠ 0) {x : A} (hx : φ x ≠ 0) {j : ℕ} {c s : A}
    (hc : ev c ≠ 0) (hs : ev s ≠ 0) (he : φ x * φ s = φ t ^ j * φ c) :
    Q.ord (φ x) = j * Q.ord (φ t) := by
  have hφs : φ s ≠ 0 := by
    intro h0; have := (hQ s).val_eq_one hι hs; rw [h0] at this; simp at this
  have hφc : φ c ≠ 0 := by
    intro h0; have := (hQ c).val_eq_one hι hc; rw [h0] at this; simp at this
  have := congrArg Q.ord he
  rw [Place.ord_mul Q hx hφs, Place.ord_mul Q (pow_ne_zero _ ht) hφc, Place.ord_pow,
    ord_eq_zero_of_near hι (hQ s) hs, ord_eq_zero_of_near hι (hQ c) hc] at this
  linarith

/-- **Unibranch.** At a point of embedding dimension one (modulo `ker φ`) there is at most one
place, and `φ t` is a uniformizer there. -/
theorem unibranch (φ : A →+* K) (ev : A →+* Ω) (t : A) (htm : ev t = 0)
    (hcot : RingHom.ker ev ≤ Ideal.span {t} ⊔ RingHom.ker ev ^ 2 ⊔ RingHom.ker φ)
    (ht : φ t ≠ 0) (hgen : ∀ y : K, ∃ x₁ x₂, φ x₂ ≠ 0 ∧ y = φ x₁ / φ x₂)
    {Q Q' : Place k₀ K} (hι : Triv Q ι) (hι' : Triv Q' ι) (hQ : ∀ x, Near Q ι (φ x) (ev x)) (hQ' : ∀ x, Near Q' ι (φ x) (ev x)) :
    Q = Q' ∧ Q.ord (φ t) = 1 := by
  have hdec := exists_decomp φ ev t htm hcot ht Q hι hQ
  -- `ord y = (j₁ - j₂) ord t` at both places
  have hform : ∀ y : K, y ≠ 0 → ∃ n : ℤ, Q.ord y = n * Q.ord (φ t) ∧
      Q'.ord y = n * Q'.ord (φ t) := by
    intro y hy
    obtain ⟨x₁, x₂, hx₂, rfl⟩ := hgen y
    have hx₁ : φ x₁ ≠ 0 := by
      intro h0; rw [h0, zero_div] at hy; exact hy rfl
    obtain ⟨j₁, c₁, s₁, hc₁, hs₁, he₁⟩ := hdec x₁ hx₁
    obtain ⟨j₂, c₂, s₂, hc₂, hs₂, he₂⟩ := hdec x₂ hx₂
    refine ⟨(j₁ : ℤ) - j₂, ?_, ?_⟩
    · rw [Place.ord_div Q hx₁ hx₂, ord_eq_of_decomp hι hQ ht hx₁ hc₁ hs₁ he₁,
        ord_eq_of_decomp hι hQ ht hx₂ hc₂ hs₂ he₂]; ring
    · rw [Place.ord_div Q' hx₁ hx₂, ord_eq_of_decomp hι' hQ' ht hx₁ hc₁ hs₁ he₁,
        ord_eq_of_decomp hι' hQ' ht hx₂ hc₂ hs₂ he₂]; ring
  have hunif : ∀ P : Place k₀ K, (∀ y : K, y ≠ 0 → ∃ n : ℤ, P.ord y = n * P.ord (φ t)) →
      (∀ x, Near P ι (φ x) (ev x)) → P.ord (φ t) = 1 := by
    intro P hP hPn
    obtain ⟨y, hy, hy1⟩ := P.exists_ne_zero_ord_eq 1
    obtain ⟨n, hn⟩ := hP y hy
    have hpos : 0 < P.ord (φ t) := ord_pos_of_near (by rw [← htm]; exact hPn t) ht
    rw [hy1] at hn
    have h1 : P.ord (φ t) ∣ 1 := ⟨n, by rw [hn]; ring⟩
    have := Int.eq_one_of_dvd_one hpos.le h1
    exact this
  have h1 := hunif Q (fun y hy => (hform y hy).imp fun n h => h.1) hQ
  have h2 := hunif Q' (fun y hy => (hform y hy).imp fun n h => h.2) hQ'
  refine ⟨?_, h1⟩
  apply Place.ext
  ext y
  by_cases hy : y = 0
  · rw [hy, Valuation.map_zero, Valuation.map_zero]
  obtain ⟨n, hn, hn'⟩ := hform y hy
  rw [Q.valuation_eq_exp_neg_ord hy, Q'.valuation_eq_exp_neg_ord hy, hn, hn', h1, h2]

end Unibranch

end Castelnuovo.PtsC
