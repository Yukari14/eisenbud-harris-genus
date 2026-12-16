import Castelnuovo.GNumSetup

/-!
# Genus paper, §1: the first drop (Lemma `lem:setup-drop`)

Source: `secA_setup.tex` of the genus manuscript, Definition `def:setup-drop`,
Lemma `lem:setup-drop`.

The Hilbert function of the generic hyperplane section is an abstract sequence `h : ℕ → ℤ`.
The geometry supplies exactly the following numerical facts, which are our hypotheses:
* `h 1 = r + 1`, `h i ≤ d` (dimension of a space of functions on `d` points);
* Castelnuovo's inequality `(eq:setup-cast)`: `h (i+1) ≥ min(d, h i + r)` for `i ≥ 1`;
* `g ≤ Σ_{i≥1} (d − h i)` (`(eq:setup-genus)`; the terms vanish for `i ≥ d`, so we sum over
  `Icc 1 J` for any `J ≥ d + 1`);
* `(H_α)`: `d ≥ 2r + 2α + 1` and `g > π_β(d, r+1)` for `α ≤ β ≤ r`.
Only the one-step inequality `(eq:setup-cast)` is used, as in the manuscript.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

open Finset

/-- **Definition `def:setup-drop`.** `j` is the first drop for the index `α`: for `α < r` the
least `j ≥ 2` with `s_j < r + α`; for `α = r`, `j = 2` if `s_2 < 2r − 1`, otherwise the least
`j ≥ 3` with `s_j < 2r`. -/
def IsFirstDrop (r α : ℤ) (h : ℕ → ℤ) (j : ℕ) : Prop :=
  if α < r then
    2 ≤ j ∧ (∀ i, 2 ≤ i → i < j → r + α ≤ h i - h (i - 1)) ∧ h j - h (j - 1) < r + α
  else
    (j = 2 ∧ h 2 - h 1 < 2 * r - 1) ∨
      (3 ≤ j ∧ 2 * r - 1 ≤ h 2 - h 1 ∧ (∀ i, 3 ≤ i → i < j → 2 * r ≤ h i - h (i - 1)) ∧
        h j - h (j - 1) < 2 * r)

section

variable {r α d : ℤ} {h : ℕ → ℤ}

/-- Once `h_n = d`, all later values are `d` (by `(eq:setup-cast)`). -/
theorem full_after (hr : 0 ≤ r) (hcast : ∀ i, 1 ≤ i → min d (h i + r) ≤ h (i + 1))
    (hle : ∀ i, h i ≤ d) {n : ℕ} (hn : 1 ≤ n) (hfull : h n = d) : ∀ i, n ≤ i → h i = d := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hfull
  | succ i hi ih =>
    have := hcast i (by omega); have := hle (i + 1)
    rw [ih] at *; omega

/-- A termwise bound by the weights `w^α_i` contradicts `Σ v_i > π_α` (`α < r`). -/
theorem contra_lt (hα : 0 ≤ α) (hαr : α < r) (hd1 : 1 ≤ d) (J : ℕ) (hJ : d ≤ J)
    (hgen : piOf r α d < ∑ i ∈ Icc 1 J, (d - h i))
    (hw : ∀ i, 1 ≤ i → d - h i ≤ wB r α d i) : False := by
  rw [setup_weights_a hα hαr hd1 J hJ] at hgen
  have := Finset.sum_le_sum fun i (hi : i ∈ Icc 1 J) => hw i (Finset.mem_Icc.1 hi).1
  linarith

/-- A termwise bound by the weights `w^r_i` contradicts `Σ v_i > π_r`. -/
theorem contra_top (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d) (J : ℕ) (hJ : d + 1 ≤ J)
    (hgen : piLastOf r d < ∑ i ∈ Icc 1 J, (d - h i))
    (hw : ∀ i, 1 ≤ i → d - h i ≤ wR r d i) : False := by
  rw [setup_weights_b hr hd J hJ] at hgen
  have := Finset.sum_le_sum fun i (hi : i ∈ Icc 1 J) => hw i (Finset.mem_Icc.1 hi).1
  linarith

/-- **Lemma `lem:setup-drop`, the case `α < r`.** -/
theorem drop_lt (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α < r) (hd : 2 * r + 2 * α + 1 ≤ d)
    (h1 : h 1 = r + 1) (hcast : ∀ i, 1 ≤ i → min d (h i + r) ≤ h (i + 1))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d + 1 ≤ J)
    (hgen : piOf r α d < ∑ i ∈ Icc 1 J, (d - h i)) {j : ℕ} (hj : 2 ≤ j)
    (hbefore : ∀ i, 2 ≤ i → i < j → r + α ≤ h i - h (i - 1))
    (hdrop : h j - h (j - 1) < r + α) :
    r ≤ h j - h (j - 1) ∧ h j - h (j - 1) - r + 2 ≤ d - h j ∧
      (j : ℤ) * (h j - h (j - 1) + 1) + 1 ≤ d ∧ h j < d := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hdrop ⊢
  set s := h (k + 1) - h k with hs
  -- growth before the drop
  have grow : ∀ i, 1 ≤ i → i ≤ k → 1 + (i : ℤ) * (r + α) - α ≤ h i ∧
      r + 1 + ((i : ℤ) - 1) * (s + 1) ≤ h i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp [h1]; omega
    | succ i hi ih =>
      intro hik
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hb := hbefore (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hb
      push_cast
      constructor <;> nlinarith
  have hk := grow k (by omega) le_rfl
  have hw_before : ∀ i, 1 ≤ i → i ≤ k → d - h i ≤ wB r α d i := by
    intro i hi hik
    have := (grow i hi hik).1
    unfold wB
    generalize (i : ℤ) * (r + α) = K at this ⊢
    omega
  have hwB0 := wB_nonneg r α d
  -- `h_j < d`
  have hlt : h (k + 1) < d := by
    by_contra hcon
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ k + 1) (by have := hle (k+1); omega)
    refine contra_lt (by omega) hαr (by omega) J (by omega) hgen fun i hi => ?_
    rcases Nat.lt_or_ge k i with hki | hki
    · rw [hfull i hki]; simp [hwB0]
    · exact hw_before i hi hki
  have hstep := hcast k (by omega)
  have hrs : r ≤ s := by
    simp only [min_def] at hstep; split_ifs at hstep <;> omega
  -- `z ≥ η + 2`
  have hz : s - r + 2 ≤ d - h (k + 1) := by
    by_contra hcon
    have h2 : min d (h (k + 1) + r) ≤ h (k + 2) := hcast (k + 1) (by omega)
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ k + 2)
      (by have := hle (k + 2); simp only [min_def] at h2; split_ifs at h2 <;> omega)
    refine contra_lt (by omega) hαr (by omega) J (by omega) hgen fun i hi => ?_
    rcases Nat.lt_or_ge (k + 1) i with hki | hki
    · rw [hfull i hki]; simp [hwB0]
    rcases Nat.lt_or_ge i (k + 1) with hki' | hki'
    · exact hw_before i hi (by omega)
    have : i = k + 1 := by omega
    subst this
    have e : (((k + 1 : ℕ) : ℤ)) * (r + α) = (k : ℤ) * (r + α) + (r + α) := by push_cast; ring
    unfold wB; rw [e]
    have := hk.1
    generalize (k : ℤ) * (r + α) = K at this ⊢
    omega
  refine ⟨hrs, hz, ?_, hlt⟩
  have := hk.2
  push_cast
  nlinarith

/-- **Lemma `lem:setup-drop`, the case `α = r`** (`d ≥ 4r + 1`). Conclusions:
`r ≤ s`, `z ≥ η + 2`, `d ≥ j(s+1) + 1`, `h_j < d`, and if `s = 2r − 1` then `j ≥ 3`,
`h_{j−1} ≥ 3r`, `z ≥ r + 2`. -/
theorem drop_top (hr : 2 ≤ r) (hd : 4 * r + 1 ≤ d)
    (h1 : h 1 = r + 1) (hcast : ∀ i, 1 ≤ i → min d (h i + r) ≤ h (i + 1))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d + 1 ≤ J)
    (hgen : piLastOf r d < ∑ i ∈ Icc 1 J, (d - h i)) {j : ℕ} (hjd : IsFirstDrop r r h j) :
    2 ≤ j ∧ r ≤ h j - h (j - 1) ∧ h j - h (j - 1) ≤ 2 * r - 1 ∧
      h j - h (j - 1) - r + 2 ≤ d - h j ∧ (j : ℤ) * (h j - h (j - 1) + 1) + 1 ≤ d ∧ h j < d ∧
      (h j - h (j - 1) = 2 * r - 1 → 3 ≤ j ∧ 3 * r ≤ h (j - 1) ∧ r + 2 ≤ d - h j) := by
  unfold IsFirstDrop at hjd
  rw [ite_cond_eq_false _ _ (eq_false (lt_irrefl r))] at hjd
  rcases hjd with ⟨rfl, h2⟩ | ⟨hj3, h2, hbefore, hdrop⟩
  · -- `j = 2`
    have := hcast 1 le_rfl
    simp only [Nat.reduceAdd, Nat.reduceSub] at this h2 ⊢
    rw [h1] at this h2 ⊢
    have hh2 : h 2 < d := by omega
    refine ⟨le_rfl, ?_, by omega, ?_, ?_, hh2, ?_⟩ <;>
      (try simp only [min_def] at this; split_ifs at this) <;> push_cast <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hdrop ⊢
  set s := h (k + 1) - h k with hs
  -- growth: `h_i ≥ 2ri − r` for `2 ≤ i ≤ k`
  have grow : ∀ i, 2 ≤ i → i ≤ k → 2 * r * (i : ℤ) - r ≤ h i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; push_cast; omega
    | succ i hi ih =>
      intro hik
      have := ih (by omega)
      have hb := hbefore (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hb
      push_cast; nlinarith
  have hk := grow k (by omega) le_rfl
  have hwR0 : ∀ i, 1 ≤ i → 0 ≤ wR r d i := fun i hi => wR_nonneg (by omega) (by omega) i hi
  have hw_before : ∀ i, 1 ≤ i → i ≤ k → d - h i ≤ wR r d i := by
    intro i hi hik
    rcases eq_or_lt_of_le hi with h' | h'
    · subst h'; rw [wR_one (by omega) (by omega), h1]; omega
    · have := grow i (by omega) hik
      replace this : d - h i ≤ r - (2 * r * (i : ℤ) - d) := by linarith
      have hi1 : i ≠ 1 := by omega
      unfold wR; simp only [hi1, ite_false, sub_zero]
      generalize 2 * r * (i : ℤ) - d = z at this ⊢
      split_ifs <;> omega
  have hlt : h (k + 1) < d := by
    by_contra hcon
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ k + 1)
      (by have := hle (k + 1); omega)
    refine contra_top (by omega) (by omega) J hJ hgen fun i hi => ?_
    rcases Nat.lt_or_ge k i with hki | hki
    · rw [hfull i hki]; simpa using hwR0 i hi
    · exact hw_before i hi hki
  have hstep := hcast k (by omega)
  have hrs : r ≤ s := by
    simp only [min_def] at hstep; split_ifs at hstep <;> omega
  have ezj : 2 * r * (((k + 1 : ℕ) : ℤ)) - d = 2 * r * (k : ℤ) + 2 * r - d := by push_cast; ring
  -- `z ≥ η + 2`
  have hz : s - r + 2 ≤ d - h (k + 1) := by
    by_contra hcon
    have h2' : min d (h (k + 1) + r) ≤ h (k + 2) := hcast (k + 1) (by omega)
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ k + 2)
      (by have := hle (k + 2); simp only [min_def] at h2'; split_ifs at h2' <;> omega)
    refine contra_top (by omega) (by omega) J hJ hgen fun i hi => ?_
    rcases Nat.lt_or_ge (k + 1) i with hki | hki
    · rw [hfull i hki]; simpa using hwR0 i hi
    rcases Nat.lt_or_ge i (k + 1) with hki' | hki'
    · exact hw_before i hi (by omega)
    have : i = k + 1 := by omega
    subst this
    have hi1 : k + 1 ≠ 1 := by omega
    unfold wR; simp only [hi1, ite_false, sub_zero]
    rw [ezj]
    generalize 2 * r * (k : ℤ) = K at hk ⊢
    split_ifs <;> omega
  -- the case `s = 2r − 1`
  have htop : s = 2 * r - 1 → r + 2 ≤ d - h (k + 1) := by
    intro hs1
    by_contra hcon
    have hz1 : d - h (k + 1) = r + 1 := by omega
    have h2' : min d (h (k + 1) + r) ≤ h (k + 2) := hcast (k + 1) (by omega)
    have h3' : min d (h (k + 2) + r) ≤ h (k + 3) := hcast (k + 2) (by omega)
    have hv1 : d - 1 ≤ h (k + 2) := by simp only [min_def] at h2'; split_ifs at h2' <;> omega
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ k + 3)
      (by have := hle (k + 3); simp only [min_def] at h3'; split_ifs at h3' <;> omega)
    refine contra_top (by omega) (by omega) J hJ hgen fun i hi => ?_
    rcases Nat.lt_or_ge (k + 2) i with hki | hki
    · rw [hfull i hki]; simpa using hwR0 i hi
    rcases Nat.lt_or_ge i (k + 1) with hki' | hki'
    · exact hw_before i hi (by omega)
    rcases (by omega : i = k + 1 ∨ i = k + 2) with rfl | rfl
    · have hi1 : k + 1 ≠ 1 := by omega
      unfold wR; simp only [hi1, ite_false, sub_zero]
      rw [ezj]
      generalize 2 * r * (k : ℤ) = K at hk ⊢
      split_ifs <;> omega
    · have hi1 : k + 2 ≠ 1 := by omega
      have e2 : 2 * r * (((k + 2 : ℕ) : ℤ)) - d = 2 * r * (k : ℤ) + 4 * r - d := by
        push_cast; ring
      unfold wR; simp only [hi1, ite_false, sub_zero]
      rw [e2]
      generalize 2 * r * (k : ℤ) = K at hk ⊢
      split_ifs <;> omega
  refine ⟨by omega, hrs, by omega, hz, ?_, hlt, fun hs1 => ⟨by omega, ?_, htop hs1⟩⟩
  · push_cast
    rcases eq_or_lt_of_le (show s ≤ 2 * r - 1 by omega) with hs1 | hs1
    · have := htop hs1
      rw [hs1]; nlinarith
    · have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have hkk : ((k : ℤ) - 1) * (s + 1) ≤ ((k : ℤ) - 1) * (2 * r - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
  · have := grow k (by omega) le_rfl
    have : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith

/-- **Lemma `lem:setup-drop`** (all assertions). Let `C` satisfy `(H_α)` and let `j` be the first
drop, `s = s_j = r + η`, `z = v_j = d − h_j`. Then `r ≤ s ≤ r + α − 1`, `z ≥ η + 2`,
`d ≥ j(s+1) + 1`; (a) if `s = 2r − 2` then `d ≥ 4r + 1`; (b) if `s = 2r − 1` then `α = r`,
`j ≥ 3`, `h_{j−1} ≥ 3r`, `z ≥ r + 2`. In particular `h_j < d`, `s ≤ 2r − 1`, `s ≤ 2r − 2` if
`j = 2`, and `d ≥ 3s + 4` if `j ≥ 3`. -/
theorem setup_drop {g : ℤ} (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) (h1 : h 1 = r + 1)
    (hcast : ∀ i, 1 ≤ i → min d (h i + r) ≤ h (i + 1)) (hle : ∀ i, h i ≤ d) (J : ℕ)
    (hJ : d + 1 ≤ J) (hg : g ≤ ∑ i ∈ Icc 1 J, (d - h i))
    (hH : ∀ β, α ≤ β → β ≤ r → piAt r β d < g) {j : ℕ} (hjd : IsFirstDrop r α h j) :
    r ≤ h j - h (j - 1) ∧ h j - h (j - 1) ≤ r + α - 1 ∧
      (h j - h (j - 1) - r) + 2 ≤ d - h j ∧ (j : ℤ) * (h j - h (j - 1) + 1) + 1 ≤ d ∧
      (h j - h (j - 1) = 2 * r - 2 → 4 * r + 1 ≤ d) ∧
      (h j - h (j - 1) = 2 * r - 1 → α = r ∧ 3 ≤ j ∧ 3 * r ≤ h (j - 1) ∧ r + 2 ≤ d - h j) ∧
      h j < d ∧ h j - h (j - 1) ≤ 2 * r - 1 ∧ (j = 2 → h j - h (j - 1) ≤ 2 * r - 2) ∧
      (3 ≤ j → 3 * (h j - h (j - 1)) + 4 ≤ d) := by
  have hpr : piLastOf r d < g := by have := hH r hαr le_rfl; simpa [piAt] using this
  by_cases hlt : α < r
  · unfold IsFirstDrop at hjd
    rw [if_pos hlt] at hjd
    obtain ⟨hj, hbefore, hdrop⟩ := hjd
    have hpα : piOf r α d < g := by
      have := hH α le_rfl hαr; simpa [piAt, ne_of_lt hlt] using this
    obtain ⟨hrs, hz, hdj, hhj⟩ :=
      drop_lt hr hα hlt hd h1 hcast hle J hJ (hpα.trans_le hg) hj hbefore hdrop
    have hj' : (2 : ℤ) ≤ j := by exact_mod_cast hj
    have ha : h j - h (j - 1) = 2 * r - 2 → 4 * r + 1 ≤ d := by
      intro hs2
      rcases eq_or_lt_of_le hj with hj2 | hj3
      · subst hj2
        simp only [Nat.reduceSub] at hs2
        by_contra hcon
        have h2v : h 2 = 3 * r - 1 := by rw [h1] at hs2; omega
        have c2 : min d (h 2 + r) ≤ h 3 := hcast 2 (by omega)
        have c3 : min d (h 3 + r) ≤ h 4 := hcast 3 (by omega)
        have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ 4)
          (by have := hle 4; have := hle 3; simp only [min_def] at c2 c3
              split_ifs at c2 c3 <;> omega)
        refine contra_top (by omega) (by omega) J hJ (hpr.trans_le hg) fun i hi => ?_
        rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | hi4
        · rw [wR_one (by omega) (by omega), h1]; omega
        · unfold wR; push_cast; simp only [Nat.reduceEqDiff, ite_false, sub_zero]
          rw [h2v]; split_ifs <;> omega
        · have := hle 3
          unfold wR; push_cast; simp only [Nat.reduceEqDiff, ite_false, sub_zero]
          simp only [min_def] at c2; split_ifs at c2 <;> split_ifs <;> omega
        · rw [hfull i hi4]; simpa using wR_nonneg (by omega) (by omega) i hi
      · have hj3' : (3 : ℤ) ≤ j := by exact_mod_cast hj3
        nlinarith
    refine ⟨hrs, by omega, hz, hdj, ha, fun hs1 => by omega, hhj, by omega, fun _ => by omega,
      fun hj3 => ?_⟩
    have hj3' : (3 : ℤ) ≤ j := by exact_mod_cast hj3
    nlinarith
  · have hαr' : α = r := by omega
    subst hαr'
    have hd4 : 4 * α + 1 ≤ d := by omega
    have hj2 : 2 ≤ j := by
      unfold IsFirstDrop at hjd; rw [if_neg (lt_irrefl α)] at hjd; omega
    obtain ⟨-, hrs, hs2, hz, hdj, hhj, hb⟩ :=
      drop_top hr hd4 h1 hcast hle J hJ (hpr.trans_le hg) hjd
    refine ⟨hrs, by omega, hz, hdj, fun _ => hd4, fun hs1 => ⟨rfl, hb hs1⟩, hhj, hs2,
      fun hj => ?_, fun hj3 => ?_⟩
    · by_contra hcon
      have := (hb (by omega)).1; omega
    · have hj3' : (3 : ℤ) ≤ j := by exact_mod_cast hj3
      nlinarith

end

end Castelnuovo.GNum
