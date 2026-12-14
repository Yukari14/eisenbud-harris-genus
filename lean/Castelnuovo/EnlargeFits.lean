import Castelnuovo.TerminalLemma
import Castelnuovo.ProjDim

/-!
# Lemma `enlarge`, part 1: sections with prescribed values and a defect

Source: `linear_ranges.tex`, Section 4, proof of Lemma `enlarge`.

Marked places `P_0, …, P_{d−1}` of degree one carry the labels. A label vector is
`t : Fin d → k`. The line bundle is `𝒪(G)` with `G` disjoint from the marked places, so a
section of `G` is a function `f ∈ L(G)`, regular at every `P_i`.

`Fits D R f t` says that `f` represents `t` as a section of `D` with defect at most `R`:
`f ∈ L(D + R)`, and at each marked place `ord_{P_i}(f − t_i) ≥ 1 − R(P_i)`. For `R(P_i) = 0`
this is "regular with value `t_i`"; in general it is the paper's "evaluations equal to those of
`t` multiplied by the canonical section of `R`".
-/

namespace Castelnuovo.Enlarge

open Module TauCeti WithZero AlgebraicGeometry
open scoped Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {d : ℕ} (P : Fin d → Place k F)

/-! ### Marked divisors -/

/-- The divisor `Σ_{i ∈ s} P_i`. -/
noncomputable def marked (s : Finset (Fin d)) : Divisor k F :=
  ∑ i ∈ s, WeilDivisor.ofPoint (P i)

theorem coeff_ofPoint_ite (Q R : Place k F) :
    (WeilDivisor.ofPoint Q).coeff R = if Q = R then 1 else 0 := by
  split_ifs with h
  · rw [h, WeilDivisor.coeff_ofPoint_self]
  · exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h)

theorem coeff_marked (s : Finset (Fin d)) (Q : Place k F) :
    (marked P s).coeff Q = ((s.filter fun i => P i = Q).card : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [marked, WeilDivisor.coeff_zero]
  | insert a s ha ih =>
    have e : marked P (insert a s) = WeilDivisor.ofPoint (P a) + marked P s := by
      simp only [marked, Finset.sum_insert ha]
    rw [e, WeilDivisor.coeff_add, ih, coeff_ofPoint_ite, Finset.filter_insert]
    split_ifs with hq
    · rw [Finset.card_insert_of_notMem (by simp [ha])]; push_cast; ring
    · ring

theorem marked_nonneg (s : Finset (Fin d)) : (0 : Divisor k F) ≤ marked P s := by
  rw [WeilDivisor.le_iff]
  intro Q
  rw [WeilDivisor.coeff_zero, coeff_marked]
  exact Nat.cast_nonneg _

theorem coeff_marked_le_one (hP : Function.Injective P) (s : Finset (Fin d)) (Q : Place k F) :
    (marked P s).coeff Q ≤ 1 := by
  classical
  rw [coeff_marked]
  have : (s.filter fun i => P i = Q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact hP (ha.2.trans hb.2.symm)
  exact_mod_cast this

theorem coeff_marked_of_mem (hP : Function.Injective P) {s : Finset (Fin d)} {i : Fin d}
    (hi : i ∈ s) : (marked P s).coeff (P i) = 1 := by
  classical
  rw [coeff_marked]
  have : s.filter (fun j => P j = P i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hP h.2, fun h => by subst h; exact ⟨hi, rfl⟩⟩
  rw [this, Finset.card_singleton]; rfl

theorem coeff_marked_of_forall_ne {s : Finset (Fin d)} {Q : Place k F}
    (h : ∀ i ∈ s, P i ≠ Q) : (marked P s).coeff Q = 0 := by
  classical
  rw [coeff_marked]
  have : s.filter (fun j => P j = Q) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact h j
  rw [this, Finset.card_empty]; rfl

theorem degree_marked (hdeg : ∀ Q : Place k F, Q.degree = 1) (s : Finset (Fin d)) :
    Divisor.degree (marked P s) = s.card := by
  unfold marked
  rw [map_sum]
  simp only [Divisor.degree_ofPoint, hdeg]
  simp

/-! ### Valuations of constants -/

theorem val_const_le_one (Q : Place k F) (c : k) : Q.valuation (algebraMap k F c) ≤ 1 :=
  (Q.mem_integers_iff).mp (Q.algebraMap_mem_integers c)

theorem val_const_eq_one (Q : Place k F) {c : k} (hc : c ≠ 0) :
    Q.valuation (algebraMap k F c) = 1 := by
  have h0 : algebraMap k F c ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap k F).injective]
  rw [Q.valuation_eq_exp_neg_ord h0, Q.ord_algebraMap, neg_zero, exp_zero]

/-! ### The predicate -/

/-- `f` represents the label vector `t` as a section of `D` with defect at most `R`. -/
def Fits (D R : Divisor k F) (f : F) (t : Fin d → k) : Prop :=
  f ∈ riemannRochSpace (D + R) ∧
    ∀ i, (P i).valuation (f - algebraMap k F (t i)) ≤ exp (R.coeff (P i) - 1)

variable {P}

theorem Fits.add {D R : Divisor k F} {f g : F} {t s : Fin d → k} (hf : Fits P D R f t)
    (hg : Fits P D R g s) : Fits P D R (f + g) (t + s) := by
  refine ⟨Submodule.add_mem _ hf.1 hg.1, fun i => ?_⟩
  have : f + g - algebraMap k F ((t + s) i) =
      (f - algebraMap k F (t i)) + (g - algebraMap k F (s i)) := by
    simp only [Pi.add_apply, map_add]; ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hf.2 i) (hg.2 i))

theorem Fits.smul {D R : Divisor k F} {f : F} {t : Fin d → k} (hf : Fits P D R f t) (c : k) :
    Fits P D R (c • f) (c • t) := by
  refine ⟨Submodule.smul_mem _ c hf.1, fun i => ?_⟩
  have : c • f - algebraMap k F ((c • t) i) = algebraMap k F c * (f - algebraMap k F (t i)) := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]; ring
  rw [this, Valuation.map_mul]
  calc _ ≤ 1 * (P i).valuation (f - algebraMap k F (t i)) :=
        mul_le_mul_left (val_const_le_one _ c) _
    _ ≤ _ := by rw [one_mul]; exact hf.2 i

theorem fits_zero (D R : Divisor k F) : Fits P D R 0 0 := by
  refine ⟨Submodule.zero_mem _, fun i => ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero]
  exact zero_le

theorem Fits.neg {D R : Divisor k F} {f : F} {t : Fin d → k} (hf : Fits P D R f t) :
    Fits P D R (-f) (-t) := by
  have := hf.smul (-1)
  simpa using this

theorem Fits.sub {D R : Divisor k F} {f g : F} {t s : Fin d → k} (hf : Fits P D R f t)
    (hg : Fits P D R g s) : Fits P D R (f - g) (t - s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hf.add hg.neg

theorem Fits.mono {D R R' : Divisor k F} {f : F} {t : Fin d → k} (hf : Fits P D R f t)
    (h : R ≤ R') : Fits P D R' f t := by
  refine ⟨riemannRochSpace_mono (add_le_add_right h D) hf.1, fun i => (hf.2 i).trans ?_⟩
  rw [exp_le_exp]
  have := WeilDivisor.coeff_le_coeff h (P i)
  omega

theorem Fits.inf {D R R' : Divisor k F} {f : F} {t : Fin d → k} (hf : Fits P D R f t)
    (hf' : Fits P D R' f t) : Fits P D (R ⊓ R') f t := by
  refine ⟨?_, fun i => ?_⟩
  · rw [mem_riemannRochSpace_iff]
    intro Q
    have h1 := (mem_riemannRochSpace_iff.mp hf.1) Q
    have h2 := (mem_riemannRochSpace_iff.mp hf'.1) Q
    rw [WeilDivisor.coeff_add, coeff_inf]
    rw [WeilDivisor.coeff_add] at h1 h2
    rcases le_total (R.coeff Q) (R'.coeff Q) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rw [coeff_inf]
    rcases le_total (R.coeff (P i)) (R'.coeff (P i)) with h | h
    · rw [min_eq_left h]; exact hf.2 i
    · rw [min_eq_right h]; exact hf'.2 i

/-- Two representatives of the same vector differ by a function vanishing on the marks. -/
theorem Fits.sub_mem (hP : Function.Injective P) {D R : Divisor k F} {f g : F} {t : Fin d → k}
    (hD : ∀ i, D.coeff (P i) = 0) (hf : Fits P D R f t) (hg : Fits P D R g t) :
    f - g ∈ riemannRochSpace (D + R - marked P Finset.univ) := by
  rw [mem_riemannRochSpace_iff]
  intro Q
  rw [WeilDivisor.coeff_sub]
  by_cases hQ : ∃ i, P i = Q
  · obtain ⟨i, rfl⟩ := hQ
    rw [coeff_marked_of_mem P hP (Finset.mem_univ i), WeilDivisor.coeff_add, hD i, zero_add]
    have : f - g = (f - algebraMap k F (t i)) - (g - algebraMap k F (t i)) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le (hf.2 i) (hg.2 i))
  · push Not at hQ
    rw [coeff_marked_of_forall_ne P (fun i _ => hQ i), sub_zero]
    exact (mem_riemannRochSpace_iff.mp (Submodule.sub_mem _ hf.1 hg.1)) Q

theorem riemannRochSpace_eq_bot_of_degree_neg (hF : IsFunctionField k F) {D : Divisor k F}
    (h : Divisor.degree D < 0) : riemannRochSpace D = ⊥ := by
  haveI := finiteDimensional_riemannRochSpace hF D
  have h0 := Divisor.dim_eq_zero_of_degree_neg hF h
  rw [Divisor.dim_def] at h0
  exact Submodule.finrank_eq_zero.mp h0

/-- **Uniqueness.** Representatives of the same vector with bounds `R, R'` coincide when
`deg D + deg(R ⊔ R') < d`. -/
theorem Fits.eq (hF : IsFunctionField k F) (hdeg : ∀ Q : Place k F, Q.degree = 1)
    (hP : Function.Injective P) {D R R' : Divisor k F} {f g : F} {t : Fin d → k}
    (hD : ∀ i, D.coeff (P i) = 0) (hf : Fits P D R f t) (hg : Fits P D R' g t)
    (hdd : Divisor.degree D + Divisor.degree (R ⊔ R') < d) : f = g := by
  have h := Fits.sub_mem hP hD (hf.mono le_sup_left) (hg.mono le_sup_right)
  rw [riemannRochSpace_eq_bot_of_degree_neg hF (by
    rw [map_sub, map_add, degree_marked P hdeg, Finset.card_univ, Fintype.card_fin]; omega)] at h
  exact sub_eq_zero.mp ((Submodule.mem_bot k).mp h)

/-- **Products.** -/
theorem Fits.mul {D D' R R' : Divisor k F} {f g : F} {t s : Fin d → k}
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (hf : Fits P D R f t) (hg : Fits P D' R' g s) :
    Fits P (D + D') (R + R') (f * g) (t * s) := by
  refine ⟨?_, fun i => ?_⟩
  · have := mul_mem_riemannRochSpace_add hf.1 hg.1
    have e : D + R + (D' + R') = D + D' + (R + R') := by abel
    rwa [e] at this
  · have h0 : 0 ≤ R.coeff (P i) := by simpa using WeilDivisor.coeff_le_coeff hR (P i)
    have h0' : 0 ≤ R'.coeff (P i) := by simpa using WeilDivisor.coeff_le_coeff hR' (P i)
    set a := f - algebraMap k F (t i)
    set b := g - algebraMap k F (s i)
    have e : f * g - algebraMap k F ((t * s) i) =
        a * b + algebraMap k F (t i) * b + algebraMap k F (s i) * a := by
      simp only [a, b, Pi.mul_apply, map_mul]; ring
    rw [e, WeilDivisor.coeff_add]
    have ha := hf.2 i
    have hb := hg.2 i
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_mul]
      calc (P i).valuation a * (P i).valuation b
          ≤ exp (R.coeff (P i) - 1) * exp (R'.coeff (P i) - 1) := mul_le_mul' ha hb
        _ ≤ _ := by rw [← exp_add, exp_le_exp]; omega
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * (P i).valuation b := mul_le_mul_left (val_const_le_one _ _) _
        _ ≤ _ := by rw [one_mul]; exact hb.trans (by rw [exp_le_exp]; omega)
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * (P i).valuation a := mul_le_mul_left (val_const_le_one _ _) _
        _ ≤ _ := by rw [one_mul]; exact ha.trans (by rw [exp_le_exp]; omega)

/-! ### Dividing by a section -/

/-- The zero divisor of `w` as a section of `G`. -/
noncomputable def zeroDiv (hF : IsFunctionField k F) (G : Divisor k F) {w : F} (hw : w ≠ 0) :
    Divisor k F :=
  G + Divisor.principal hF (Units.mk0 w hw)

theorem coeff_zeroDiv (hF : IsFunctionField k F) (G : Divisor k F) {w : F} (hw : w ≠ 0)
    (Q : Place k F) : (zeroDiv hF G hw).coeff Q = G.coeff Q + Q.ord w := by
  rw [zeroDiv, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]

theorem zeroDiv_nonneg (hF : IsFunctionField k F) {G : Divisor k F} {w : F} (hw : w ≠ 0)
    (hwG : w ∈ riemannRochSpace G) : 0 ≤ zeroDiv hF G hw := by
  rw [WeilDivisor.le_iff]
  intro Q
  rw [WeilDivisor.coeff_zero, coeff_zeroDiv]
  have := (mem_riemannRochSpace_iff_neg_le_ord hw).mp hwG Q
  omega

theorem degree_zeroDiv (hF : IsFunctionField k F) (G : Divisor k F) {w : F} (hw : w ≠ 0) :
    Divisor.degree (zeroDiv hF G hw) = Divisor.degree G := by
  rw [zeroDiv, map_add, Divisor.degree_principal, add_zero]

/-- **Division.** If `v` represents `u t` in `2G` with defect `R`, and `w` represents `u` in `G`
without defect, then `v / w` represents `t` with defect `R + (w)_0`. -/
theorem Fits.div (hF : IsFunctionField k F) {G R : Divisor k F} (hR : 0 ≤ R)
    (hGP : ∀ i, G.coeff (P i) = 0) {v w : F} {u t : Fin d → k} (hw : w ≠ 0)
    (hwf : Fits P G 0 w u) (hv : Fits P (G + G) R v (u * t)) :
    Fits P G (R + zeroDiv hF G hw) (v / w) t := by
  have hvw : ∀ (Q : Place k F) (x : F), Q.valuation (x / w) = Q.valuation x * exp (Q.ord w) := by
    intro Q x
    rw [map_div₀, Q.valuation_eq_exp_neg_ord hw, div_eq_mul_inv, exp_neg, inv_inv]
  refine ⟨?_, fun i => ?_⟩
  · rw [mem_riemannRochSpace_iff]
    intro Q
    rw [hvw Q v]
    have h1 := (mem_riemannRochSpace_iff.mp hv.1) Q
    calc Q.valuation v * exp (Q.ord w) ≤ exp ((G + G + R).coeff Q) * exp (Q.ord w) :=
          mul_le_mul_left h1 _
      _ = _ := by
          rw [← exp_add]; congr 1
          simp only [WeilDivisor.coeff_add, coeff_zeroDiv]; ring
  · have h0 : 0 ≤ R.coeff (P i) := by simpa using WeilDivisor.coeff_le_coeff hR (P i)
    have e : v / w - algebraMap k F (t i) =
        ((v - algebraMap k F ((u * t) i)) - algebraMap k F (t i) * (w - algebraMap k F (u i))) / w := by
      field_simp
      simp only [Pi.mul_apply, map_mul]; ring
    rw [e, hvw]
    have hnum : (P i).valuation ((v - algebraMap k F ((u * t) i)) -
        algebraMap k F (t i) * (w - algebraMap k F (u i))) ≤ exp (R.coeff (P i) - 1) := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · exact hv.2 i
      · rw [Valuation.map_mul]
        calc _ ≤ 1 * (P i).valuation (w - algebraMap k F (u i)) :=
              mul_le_mul_left (val_const_le_one _ _) _
          _ ≤ _ := by
              rw [one_mul]
              refine (hwf.2 i).trans ?_
              rw [WeilDivisor.coeff_zero, exp_le_exp]; omega
    calc _ ≤ exp (R.coeff (P i) - 1) * exp ((P i).ord w) := mul_le_mul_left hnum _
      _ = _ := by
          rw [← exp_add]; congr 1
          rw [WeilDivisor.coeff_add, coeff_zeroDiv, hGP i]; ring

/-- A function representing a vector with a nonzero entry is nonzero. -/
theorem Fits.ne_zero {D R : Divisor k F} {f : F} {t : Fin d → k} (hf : Fits P D R f t)
    {i : Fin d} (hR : R.coeff (P i) ≤ 0) (hti : t i ≠ 0) : f ≠ 0 := by
  rintro rfl
  have h := hf.2 i
  rw [zero_sub, Valuation.map_neg, val_const_eq_one _ hti] at h
  have : exp (R.coeff (P i) - 1) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← exp_zero, exp_lt_exp]; omega
  exact absurd (h.trans_lt this) (lt_irrefl _)

/-- A zero entry of `u` is a zero of the representative `w` (defect zero at that mark). -/
theorem Fits.one_le_ord {D R : Divisor k F} {f : F} {t : Fin d → k} (hf : Fits P D R f t)
    (hf0 : f ≠ 0) {i : Fin d} (hR : R.coeff (P i) ≤ 0) (hti : t i = 0) : 1 ≤ (P i).ord f := by
  have h := hf.2 i
  rw [hti, map_zero, sub_zero, (P i).valuation_eq_exp_neg_ord hf0, exp_le_exp] at h
  omega

end Castelnuovo.Enlarge
