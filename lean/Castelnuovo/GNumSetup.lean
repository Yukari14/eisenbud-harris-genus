import Castelnuovo.LargeNumerics

/-!
# Genus paper, §1: the genus bounds, the weights, Castelnuovo's bound, completion

Source: `secA_setup.tex` of the genus manuscript (§1 of the manuscript on the
Eisenbud–Harris conjecture for the geometric genus).

We reuse `piOf r β d = π_β(d, r+1)` (`β < r`), `piLastOf r d = π_r(d, r+1) = G(d, r+1)` and
`piAt` from the earlier numerical files, and first check that they agree with the formulas
`(eq:setup-pi)`, `(eq:setup-pir)` of the manuscript.

* `piOf_formula`, `piLastOf_formula`: `(eq:setup-pi)`, `(eq:setup-pir)`.
* `setup_weights_a`, `setup_weights_b`: Lemma `lem:setup-weights`.
* `pi0_eq_castB`: `(eq:setup-pi0)` (the β = 0 bound is Castelnuovo's sum).
* `cast_iter`, `castbound`: the iteration of `(eq:setup-cast)` and `(eq:setup-castbound)`.
* `complete_a`, `complete_b_i`, `complete_b_ii`, `complete_b_iii`, `complete_b`:
  Proposition `prop:setup-complete`, numerical parts (a), (b)(i)–(iii).
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

open Finset

/-! ### The formulas -/

/-- `(eq:setup-pi)`: for `0 ≤ β < r` and `d − 1 = m(r+β) + ε`, `0 ≤ ε < r + β`,
`π_β(d,r+1) = C(m,2)(r+β) + m(ε+β) + max(0, ⌊(β−r+1+ε)/2⌋)`. -/
theorem piOf_formula {r β d m ε : ℤ} (hβ : 0 ≤ β) (hr : β < r) (hε0 : 0 ≤ ε) (hε : ε < r + β)
    (hd : d - 1 = m * (r + β) + ε) :
    piOf r β d = m * (m - 1) / 2 * (r + β) + m * (ε + β) + max 0 ((β - r + 1 + ε) / 2) := by
  have hE : 0 < r + β := by omega
  obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := d - 1) hE).2 ⟨by linarith, hε0, hε⟩
  unfold piOf piFormula
  rw [h1, h2]
  ring

/-- `(eq:setup-pir)`: for `d − 1 = 2rm + ε`, `0 ≤ ε < 2r`,
`G(d,r+1) = C(m,2)·2r + m(ε+r+1) − 1 + ⌊(ε+2)/2⌋ + 2·[ε = 2r−1]`. -/
theorem piLastOf_formula {r d m ε : ℤ} (hr : 1 ≤ r) (hε0 : 0 ≤ ε) (hε : ε < 2 * r)
    (hd : d - 1 = 2 * r * m + ε) :
    piLastOf r d = m * (m - 1) / 2 * (2 * r) + m * (ε + r + 1) - 1 + (ε + 2) / 2 +
      2 * (if ε = 2 * r - 1 then 1 else 0) := by
  have hE : 0 < 2 * r := by omega
  obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := d - 1) hE).2 ⟨by linarith, hε0, hε⟩
  unfold piLastOf piLastFormula
  rw [h1, h2]
  ring_nf

/-! ### Lemma `lem:setup-weights` -/

/-- The weight `w^β_i = max(0, d − iE + β − 1, β + ⌊(d − iE)/2⌋)`, `E = r + β`. -/
def wB (r β d : ℤ) (i : ℕ) : ℤ :=
  max 0 (max (d - (i : ℤ) * (r + β) + β - 1) (β + (d - (i : ℤ) * (r + β)) / 2))

/-- The weight `w^r_i = max(0, r − z_i, r + 1 − ⌈z_i/2⌉) − [i = 1] − [z_i even, 2 ≤ z_i ≤ 2r−2]`,
`z_i = 2ri − d`. -/
def wR (r d : ℤ) (i : ℕ) : ℤ :=
  max 0 (max (r - (2 * r * i - d)) (r + 1 - (2 * r * i - d + 1) / 2)) -
    (if i = 1 then 1 else 0) -
    (if (2 * r * i - d) % 2 = 0 ∧ 2 ≤ 2 * r * i - d ∧ 2 * r * i - d ≤ 2 * r - 2 then 1 else 0)

theorem wB_eq (r β d : ℤ) (i : ℕ) : wB r β d i = wTerm β ((i : ℤ) * (r + β) - d) := by
  unfold wB wTerm; omega

theorem wR_eq (r d : ℤ) (i : ℕ) : wR r d i = wLast r d i := by
  unfold wR wLast wTerm
  congr 2
  omega

theorem wB_nonneg (r β d : ℤ) (i : ℕ) : 0 ≤ wB r β d i := le_max_left _ _

/-- **Lemma `lem:setup-weights`(a).** `π_β(d,r+1) = Σ_{i≥1} w^β_i` (the sum up to any `J ≥ d`). -/
theorem setup_weights_a {r β d : ℤ} (hβ : 0 ≤ β) (hr : β < r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : d ≤ J) : piOf r β d = ∑ i ∈ Icc 1 J, wB r β d i := by
  rw [piOf_eq_sum hβ hr hd J hJ, sum_Icc_one_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wB_eq]; push_cast; ring_nf

/-- **Lemma `lem:setup-weights`(b), positivity.** For `d ≥ 2r + 1`, `w^r_i ≥ 0`. -/
theorem wR_nonneg {r d : ℤ} (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d) (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ wR r d i := by
  rcases eq_or_lt_of_le hi with h | h
  · subst h; unfold wR; push_cast; split_ifs <;> omega
  · unfold wR
    rw [if_neg (by omega)]
    generalize 2 * r * (i : ℤ) - d = z
    split_ifs <;> omega

/-- **Lemma `lem:setup-weights`(b).** For `d ≥ 2r + 1`, `G(d,r+1) = Σ_{i≥1} w^r_i`. -/
theorem setup_weights_b {r d : ℤ} (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d) (J : ℕ) (hJ : d + 1 ≤ J) :
    piLastOf r d = ∑ i ∈ Icc 1 J, wR r d i := by
  rw [piLastOf_eq_sum hr hd J hJ]
  exact Finset.sum_congr rfl fun i _ => (wR_eq r d i).symm

theorem wR_one {r d : ℤ} (hr : 0 ≤ r) (hd : 2 * r + 1 ≤ d) : wR r d 1 = d - r - 1 := by
  rw [wR_eq, LargeNum.wLast_one hr hd]; ring

/-! ### `(eq:setup-pi0)`: Castelnuovo's bound as a sum -/

/-- `(eq:setup-pi0)`: `π_0(e, n) = Σ_{i≥1} (e − 1 − i(n−1))_+`, where `π_0(e,n)` is
`(eq:setup-pi)` with `β = 0` in `ℙ^n` (`r = n − 1`) and the sum is `LargeNum.castB n e`. -/
theorem pi0_eq_castB {n e : ℤ} (hn : 2 ≤ n) (he : 1 ≤ e) :
    piOf (n - 1) 0 e = LargeNum.castB n e := by
  rw [setup_weights_a le_rfl (by omega) he e.toNat (by omega)]
  unfold LargeNum.castB
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wB
  simp only [add_zero, zero_add]
  generalize (i : ℤ) * (n - 1) = x
  omega

/-! ### Iterating `(eq:setup-cast)`; `(eq:setup-castbound)` -/

/-- From `v_1 = d − r − 1` and `v_{i+1} ≤ (v_i − r)_+` we get `v_i ≤ (d − 1 − ir)_+`. -/
theorem cast_iter {r d : ℤ} (hr : 0 ≤ r) (v : ℕ → ℤ) (h1 : v 1 = d - r - 1)
    (hstep : ∀ i, 1 ≤ i → v (i + 1) ≤ max 0 (v i - r)) :
    ∀ i, 1 ≤ i → v i ≤ max 0 (d - 1 - (i : ℤ) * r) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp [h1]; omega
  | succ i hi ih =>
    have := hstep i hi
    push_cast
    have e : d - 1 - ((i : ℤ) + 1) * r = (d - 1 - (i : ℤ) * r) - r := by ring
    rw [e]
    omega

/-- The terms of Castelnuovo's sum vanish beyond `d`; the sum up to any `J ≥ d` is `π_0`. -/
theorem castSum_eq {r d : ℤ} (hr : 1 ≤ r) (hd : 1 ≤ d) (J : ℕ) (hJ : d ≤ J) :
    ∑ i ∈ Icc 1 J, max 0 (d - 1 - (i : ℤ) * r) = piOf r 0 d := by
  rw [show r = (r + 1) - 1 by ring, pi0_eq_castB (by omega) hd]
  unfold LargeNum.castB
  simp only [add_sub_cancel_right]
  symm
  apply Finset.sum_subset
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi hni
    simp only [Finset.mem_Icc, not_and, not_le] at hi hni
    have hi' : d < (i : ℤ) := by have := hni hi.1; omega
    have : (i : ℤ) ≤ (i : ℤ) * r := le_mul_of_one_le_right (by positivity) hr
    omega

/-- **`(eq:setup-castbound)`** (and `(eq:setup-castbound-a)`): if `g ≤ Σ_{i≥1} v_i` with
`v_1 = d − r − 1` and `v_{i+1} ≤ (v_i − r)_+`, then `g ≤ π_0(d, r+1)`. -/
theorem castbound {r d g : ℤ} (hr : 1 ≤ r) (hd : 1 ≤ d) (v : ℕ → ℤ) (h1 : v 1 = d - r - 1)
    (hstep : ∀ i, 1 ≤ i → v (i + 1) ≤ max 0 (v i - r)) (J : ℕ) (hJ : d ≤ J)
    (hg : g ≤ ∑ i ∈ Icc 1 J, v i) : g ≤ piOf r 0 d := by
  rw [← castSum_eq hr hd J hJ]
  refine hg.trans (Finset.sum_le_sum fun i hi => ?_)
  exact cast_iter (by omega) v h1 hstep i (Finset.mem_Icc.1 hi).1

/-! ### Proposition `prop:setup-complete` -/

/-- **`prop:setup-complete`(a), numerical part.** In `ℙ^{r+α+1}`,
`π_0(d, r+α+1) = C(m_α,2)(r+α) + m_α ε_α ≤ π_α(d, r+1)` (also for `α = r`). -/
theorem complete_a {r α d : ℤ} (hr : 1 ≤ r) (hα : 1 ≤ α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) :
    piOf (r + α) 0 d = (d - 1) / (r + α) * ((d - 1) / (r + α) - 1) / 2 * (r + α) +
        (d - 1) / (r + α) * ((d - 1) % (r + α)) ∧
      piOf (r + α) 0 d ≤ piAt r α d := by
  refine ⟨?_, LargeNum.completeC_full hr hα hαr hd⟩
  have hE : 0 < r + α := by omega
  have h0 := Int.emod_nonneg (d - 1) hE.ne'
  have h1 := Int.emod_lt_of_pos (d - 1) hE
  rw [piOf_formula (m := (d - 1) / (r + α)) (ε := (d - 1) % (r + α)) le_rfl (by omega) h0
    (by simpa using h1) (by have := Int.mul_ediv_add_emod (d - 1) (r + α); simp; linarith)]
  have : (0 - (r + α) + 1 + (d - 1) % (r + α)) / 2 ≤ 0 := by omega
  simp only [add_zero, max_eq_left this]

/-- **`prop:setup-complete`(b)(i).** `π'_{β'+1}(d,R+1) ≤ π'_{β'}(d,R+1)` for `β' ≤ R − 2`. -/
theorem complete_b_i {R β' d : ℤ} (hβ : 0 ≤ β') (hβR : β' ≤ R - 2) (hd : 2 * R ≤ d) :
    piOf R (β' + 1) d ≤ piOf R β' d :=
  piOf_succ_le hβ (by omega) (by omega)

/-- **`prop:setup-complete`(b)(ii)** (with the margin `b`):
`π'_{α−b}(d, r+b+1) + b ≤ π_α(d, r+1)`. -/
theorem complete_b_ii {r α b d : ℤ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hbα : b ≤ α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) : piOf (r + b) (α - b) d + b ≤ piAt r α d :=
  LargeNum.shift_any hr hb hbα hαr (by omega) (by omega)

theorem iii_term_lt {r α b d : ℤ} (hb : 1 ≤ b) (hbα : b < α) (hαr : α < r)
    (hd : 2 * r + 2 * α + 1 ≤ d) (j : ℕ) (hj : 1 ≤ j) :
    wLast (r + b) d j ≤ wTerm α ((j : ℤ) * (r + α) - d) := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    rw [LargeNum.wLast_one (by omega) (by omega), wTerm_neg (by omega) (by push_cast; omega)]
    push_cast; omega
  · have e : (j : ℤ) * (r + α) - d = (2 * (r + b) * j - d) - j * (r + 2 * b - α) := by ring
    have hj2 : (2 : ℤ) ≤ j := by exact_mod_cast h
    have hK : 2 * (r + 2 * b - α) ≤ (j : ℤ) * (r + 2 * b - α) :=
      mul_le_mul_of_nonneg_right hj2 (by omega)
    rw [e]
    have hj1 : j ≠ 1 := by omega
    unfold wLast wTerm
    simp only [hj1, if_false, sub_zero]
    generalize 2 * (r + b) * (j : ℤ) - d = z at hK ⊢
    generalize (j : ℤ) * (r + 2 * b - α) = K at hK ⊢
    split_ifs <;> omega

theorem iii_term_top {r b d : ℤ} (hb : 1 ≤ b) (hbr : b < r) (hd : 4 * r + 1 ≤ d) (j : ℕ)
    (hj : 1 ≤ j) : wLast (r + b) d j ≤ wLast r d j := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    rw [LargeNum.wLast_one (by omega) (by omega), LargeNum.wLast_one (by omega) (by omega)]
    omega
  · have e : 2 * (r + b) * (j : ℤ) - d = (2 * r * j - d) + 2 * (b * j) := by ring
    have hj2 : (2 : ℤ) ≤ j := by exact_mod_cast h
    have hK : 2 * b ≤ b * (j : ℤ) := by nlinarith
    have hj1 : j ≠ 1 := by omega
    unfold wLast wTerm
    simp only [hj1, if_false, sub_zero]
    rw [e]
    generalize 2 * r * (j : ℤ) - d = z at hK ⊢
    generalize b * (j : ℤ) = K at hK ⊢
    split_ifs <;> omega

/-- **`prop:setup-complete`(b)(iii).** `π'_R(d, R+1) ≤ π_α(d, r+1)` for `R = r + b`,
`1 ≤ b < α ≤ r`, `d ≥ 2r + 2α + 1`. -/
theorem complete_b_iii {r α b d : ℤ} (hr : 2 ≤ r) (hb : 1 ≤ b) (hbα : b < α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) : piLastOf (r + b) d ≤ piAt r α d := by
  rw [piLastOf_eq_sum (by omega) (by omega) (d.toNat + 1) (by omega)]
  unfold piAt
  split_ifs with h
  · subst h
    rw [piLastOf_eq_sum (by omega) (by omega) (d.toNat + 1) (by omega)]
    exact Finset.sum_le_sum fun j hj =>
      iii_term_top hb (by omega) (by omega) j (Finset.mem_Icc.1 hj).1
  · have hs := sum_Icc_one_eq (fun j : ℕ => wTerm α ((j : ℤ) * (r + α) - d)) (d.toNat + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hs
    rw [piOf_eq_sum (by omega) (lt_of_le_of_ne hαr h) (by omega) (d.toNat + 1) (by omega), ← hs]
    exact Finset.sum_le_sum fun j hj =>
        iii_term_lt hb hbα (lt_of_le_of_ne hαr h) hd j (Finset.mem_Icc.1 hj).1

/-- **`prop:setup-complete`(b), numerical conclusion.** With `R = r + b`, `α' = α − b`,
`1 ≤ b < α ≤ r` and `d ≥ 2r + 2α + 1 = 2R + 2α' + 1`, every bound `π'_{β'}(d, R+1)`,
`α' ≤ β' ≤ R`, is at most `π_α(d, r+1)`. Hence `(H_α)` for `C` gives `(H_{α'})` for `C'`. -/
theorem complete_b {r α b d : ℤ} (hr : 2 ≤ r) (hb : 1 ≤ b) (hbα : b < α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) :
    ∀ β', α - b ≤ β' → β' ≤ r + b → piAt (r + b) β' d ≤ piAt r α d := by
  intro β' h1 h2
  have hii := complete_b_ii (by omega) hb hbα.le hαr hd
  by_cases h3 : β' = r + b
  · subst h3
    simp only [piAt, if_pos rfl]
    exact complete_b_iii hr hb hbα hαr hd
  · -- `α − b ≤ β' ≤ R − 1`: decrease to `α − b` by (i)
    have key : ∀ k : ℕ, α - b + k ≤ r + b - 1 → piOf (r + b) (α - b + k) d ≤
        piOf (r + b) (α - b) d := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        push_cast at hk ⊢
        have := complete_b_i (R := r + b) (β' := α - b + k) (d := d) (by omega) (by omega)
          (by omega)
        rw [← add_assoc]
        exact this.trans (ih (by omega))
    have hk := key (β' - (α - b)).toNat (by omega)
    rw [show α - b + ((β' - (α - b)).toNat : ℤ) = β' by omega] at hk
    have e : piAt (r + b) β' d = piOf (r + b) β' d := if_neg h3
    rw [e]
    linarith

end Castelnuovo.GNum
