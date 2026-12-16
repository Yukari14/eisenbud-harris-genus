import Castelnuovo.GNumLowDeg

/-!
# Genus paper, §2–§3: numerical parts of the lifting corollaries and of the high drops

Sources: `secB_lift.tex` of the genus manuscript (Corollaries `cor:lift-aux`, `cor:lift-drop`)
and `secD_high.tex` (Lemmas `lem:high-weights`, `lem:high-block`, the end of
Propositions `prop:high-ordinary`, `prop:high-last`).

`π_0(e, r)`, Castelnuovo's bound in `ℙ^r`, is `piOf (r − 1) 0 e` (see `pi0_eq_castB`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

open Finset

/-- For `1 ≤ e ≤ 3r − 2` only the first two terms of `π_0(e, r)` can be positive:
`π_0(e, r) = (e − r)₊ + (e − 2r + 1)₊`. -/
theorem pi0_two_terms {r e : ℤ} (hr : 2 ≤ r) (he1 : 1 ≤ e) (he : e ≤ 3 * r - 2) :
    piOf (r - 1) 0 e = max 0 (e - r) + max 0 (e - 2 * r + 1) := by
  rw [← castSum_eq (r := r - 1) (by omega) he1 (e.toNat + 2) (by omega)]
  rw [sum_Icc_prefix _ (by omega : 2 ≤ e.toNat + 2) (fun i hi => ?_), sum_Icc_two]
  · push_cast; ring_nf
  · have : (3 : ℤ) * (r - 1) ≤ (i : ℤ) * (r - 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by omega)
    omega

/-- **Before `cor:lift-aux`.** `π_0(e, r) = e − r` for `r ≤ e ≤ 2r − 1` (and `= 0` for
`1 ≤ e ≤ r`), and `π_0(2r, r) = r + 1`. -/
theorem pi0_small {r e : ℤ} (hr : 2 ≤ r) (he1 : 1 ≤ e) (he : e ≤ 2 * r - 1) :
    piOf (r - 1) 0 e = max 0 (e - r) ∧ piOf (r - 1) 0 (2 * r) = r + 1 := by
  rw [pi0_two_terms hr he1 (by omega), pi0_two_terms hr (by omega) (by omega)]
  constructor <;> omega

/-- **Corollary `cor:lift-aux`, numerical part.** If `d ≥ 2r + 3` and either `j ≥ 3`,
`1 ≤ e ≤ 2r − 1`, or `j ≥ 4`, `e = 2r`, then `(eq:lift-auxhyp)` holds:
`4π_0(e, r) ≤ (j − 1)e` and `2π_0(e, r) < d`. -/
theorem cor_lift_aux {r e d : ℤ} {j : ℕ} (hr : 2 ≤ r) (hd : 2 * r + 3 ≤ d) (he1 : 1 ≤ e)
    (hcase : (3 ≤ j ∧ e ≤ 2 * r - 1) ∨ (4 ≤ j ∧ e = 2 * r)) :
    4 * piOf (r - 1) 0 e ≤ ((j : ℤ) - 1) * e ∧ 2 * piOf (r - 1) 0 e < d := by
  rcases hcase with ⟨hj, he⟩ | ⟨hj, rfl⟩
  · rw [(pi0_small hr he1 he).1]
    have : (3 : ℤ) ≤ j := by exact_mod_cast hj
    constructor
    · have : 2 * e ≤ ((j : ℤ) - 1) * e := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega
  · rw [(pi0_small hr (by omega : (1 : ℤ) ≤ 1) (by omega)).2]
    have : (4 : ℤ) ≤ j := by exact_mod_cast hj
    constructor
    · have : 3 * (2 * r) ≤ ((j : ℤ) - 1) * (2 * r) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega

/-- **Corollary `cor:lift-drop`(b), the degree conditions.** If `e ≤ s`: for `j ≥ 3`,
`s ≤ 2r − 1` and `d ≥ 3s + 4` give `d ≥ 3e + 2` (Theorem `thm:lift-twodet`); for `j = 2`,
`d ≥ 2s + 3` gives `d > 2e` (Theorem `thm:lift-quadric`(b)). Also `d ≥ j(s+1)+1 > js`. -/
theorem cor_lift_drop_num {d s e : ℤ} {j : ℕ} (hes : e ≤ s) (hdj : (j : ℤ) * (s + 1) + 1 ≤ d)
    (hs0 : 0 ≤ s) :
    (j : ℤ) * s < d ∧ (3 ≤ j → 3 * e + 2 ≤ d) ∧ (j = 2 → 2 * e < d) := by
  have hj0 : (0 : ℤ) ≤ j := by positivity
  refine ⟨by nlinarith, fun hj => ?_, fun hj => ?_⟩
  · have : (3 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith
  · subst hj; push_cast at hdj; omega

/-- **Lemma `lem:high-weights`, last assertion.** For `α = r` and `i ≥ 2`,
`w_i ≥ max(0, d − (2i − 1)r)`, with equality when `ζ_i = 2ri − d < 0`. -/
theorem high_weights_last {r d : ℤ} (hr : 1 ≤ r) {i : ℕ} (hi : 2 ≤ i) :
    max 0 (d - (2 * (i : ℤ) - 1) * r) ≤ wR r d i ∧
      (2 * r * (i : ℤ) - d < 0 → wR r d i = max 0 (d - (2 * (i : ℤ) - 1) * r)) := by
  refine ⟨by rw [wR_eq]; exact LargeNum.wLast_ge hr hi, fun hz => ?_⟩
  have hi1 : i ≠ 1 := by omega
  have e : d - (2 * (i : ℤ) - 1) * r = r - (2 * r * i - d) := by ring
  unfold wR
  simp only [hi1, ite_false, sub_zero, e]
  generalize 2 * r * (i : ℤ) - d = z at hz ⊢
  split_ifs <;> omega

section block

variable {r α d : ℤ} {h : ℕ → ℤ}

/-- **Lemma `lem:high-block`, `α < r`.** Assume `Σ v_i > π_α`, the product bound
`(eq:high-prod)`, and increments `s_i ≥ r + α` for `2 ≤ i < j`. Then `h_n ≤ n(r + α)` for
`1 ≤ n ≤ j`. -/
theorem high_block_lt (hα : 1 ≤ α) (hαr : α < r) (hd1 : 1 ≤ d) (h1 : h 1 = r + 1)
    (hprod : ∀ i l, 1 ≤ i → 1 ≤ l → min d (h i + h l - 1) ≤ h (i + l))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d ≤ J)
    (hgen : piOf r α d < ∑ i ∈ Icc 1 J, (d - h i)) {j : ℕ}
    (hbefore : ∀ i, 2 ≤ i → i < j → r + α ≤ h i - h (i - 1)) :
    ∀ n, 1 ≤ n → n ≤ j → h n ≤ (n : ℤ) * (r + α) := by
  intro n hn hnj
  by_contra hcon
  push Not at hcon
  -- growth before the drop: `h_l ≥ l(r+α) − α + 1` for `1 ≤ l < j`
  have grow : ∀ l, 1 ≤ l → l < j → (l : ℤ) * (r + α) - α + 1 ≤ h l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; simp [h1]
    | succ l hl ih =>
      intro hlj
      have := ih (by omega)
      have hb := hbefore (l + 1) (by omega) hlj
      simp only [Nat.add_sub_cancel] at hb
      push_cast; nlinarith
  -- by the product bound, `h_i ≥ min(d, i(r+α) − α + 1)` for all `i ≥ 1`
  have key : ∀ i : ℕ, 1 ≤ i → min d ((i : ℤ) * (r + α) - α + 1) ≤ h i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.lt_or_ge i n with hin | hin
      · exact (min_le_right _ _).trans (grow i hi (by omega))
      rcases eq_or_lt_of_le hin with rfl | hin'
      · exact (min_le_right _ _).trans (by linarith)
      · have hp := hprod n (i - n) hn (by omega)
        rw [Nat.add_sub_cancel' hin] at hp
        have hrec := ih (i - n) (by omega) (by omega)
        have e : ((i - n : ℕ) : ℤ) = (i : ℤ) - n := by push_cast [Nat.cast_sub hin]; ring
        rw [e] at hrec
        have e2 : (i : ℤ) * (r + α) = (n : ℤ) * (r + α) + ((i : ℤ) - n) * (r + α) := by ring
        rw [e2]
        have hA0 : 0 ≤ (n : ℤ) * (r + α) := mul_nonneg (by positivity) (by omega)
        generalize (n : ℤ) * (r + α) = A at hcon e2 hA0 ⊢
        generalize ((i : ℤ) - n) * (r + α) = B at hrec e2 ⊢
        simp only [min_def] at hp hrec ⊢
        split_ifs at hp hrec ⊢ <;> omega
  refine contra_lt (by omega) hαr hd1 J hJ hgen fun i hi => ?_
  have := key i hi
  unfold wB
  generalize (i : ℤ) * (r + α) = A at this ⊢
  simp only [min_def] at this
  split_ifs at this <;> omega

/-- **Lemma `lem:high-block`, `α = r`.** Assume `Σ v_i > π_r`, the product bound,
`h₂ ≥ 3r`, `h₃ ≥ 5r` (first drop at `j ≥ 4`). Then `h₄ ≤ 8r`. -/
theorem high_block_top (hr : 2 ≤ r) (hd : 2 * r + 1 ≤ d) (h1 : h 1 = r + 1)
    (hprod : ∀ i l, 1 ≤ i → 1 ≤ l → min d (h i + h l - 1) ≤ h (i + l))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d + 1 ≤ J)
    (hgen : piLastOf r d < ∑ i ∈ Icc 1 J, (d - h i)) (h2 : 3 * r ≤ h 2) (h3 : 5 * r ≤ h 3) :
    h 4 ≤ 8 * r := by
  by_contra hcon
  push Not at hcon
  -- `h_i ≥ min(d, (2i − 1)r)` for `i ≥ 2`
  have key : ∀ i : ℕ, 2 ≤ i → min d ((2 * (i : ℤ) - 1) * r) ≤ h i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i) with rfl | rfl | rfl | rfl | hi6
      · push_cast; exact (min_le_right _ _).trans (by linarith)
      · push_cast; exact (min_le_right _ _).trans (by linarith)
      · push_cast; exact (min_le_right _ _).trans (by linarith)
      · have hp := hprod 4 1 (by norm_num) le_rfl
        rw [h1] at hp
        push_cast
        simp only [min_def] at hp ⊢; split_ifs at hp ⊢ <;> linarith
      · have hp := hprod 4 (i - 4) (by norm_num) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at hp
        have hrec := ih (i - 4) (by omega) (by omega)
        have e : ((i - 4 : ℕ) : ℤ) = (i : ℤ) - 4 := by push_cast [Nat.cast_sub (by omega : 4 ≤ i)]; ring
        rw [e] at hrec
        have e2 : (2 * (i : ℤ) - 1) * r = 8 * r + (2 * ((i : ℤ) - 4) - 1) * r := by ring
        rw [e2]
        generalize (2 * ((i : ℤ) - 4) - 1) * r = B at hrec ⊢
        simp only [min_def] at hp hrec ⊢
        split_ifs at hp hrec ⊢ <;> omega
  refine contra_top (by omega) hd J hJ hgen fun i hi => ?_
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [wR_one (r := r) (d := d) (by omega) hd, h1]; omega
  · have hw := (high_weights_last (r := r) (d := d) (by omega) (i := i) hi2).1
    have := key i hi2
    generalize (2 * (i : ℤ) - 1) * r = A at this hw ⊢
    simp only [min_def] at this
    split_ifs at this <;> omega

end block

/-- **End of `prop:high-ordinary` (`j` odd).** If `2 ≤ a`, `a·e ≤ a(r + α) + α − 1`,
`1 ≤ α ≤ r − 1`, `r ≤ e` (`B ⊇ Γ` spans `ℙ^r`; the bound `π_0 ≤ max(e−r, 2e−3r+1)` of the
manuscript needs it, since `π_0(e,r) = 0` for `e < r`), `j ≥ 5` and `d ≥ j(r+1) + 1`, then
`e ≤ r + α + (α − 1)/2 ≤ (5r − 4)/2`, `π_0(e, r) ≤ max(e − r, 2e − 3r + 1) < e`,
`4π_0(e, r) < 4e ≤ (j − 1)e` and `2π_0(e, r) < 2e ≤ 5r − 4 < d`. -/
theorem high_ordinary_end {r α a e d : ℤ} {j : ℕ} (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α < r)
    (ha : 2 ≤ a) (he1 : r ≤ e) (hae : a * e ≤ a * (r + α) + α - 1) (hj : 5 ≤ j)
    (hd : (j : ℤ) * (r + 1) + 1 ≤ d) :
    2 * e ≤ 2 * (r + α) + (α - 1) ∧ 2 * e ≤ 5 * r - 4 ∧
      piOf (r - 1) 0 e ≤ max (e - r) (2 * e - 3 * r + 1) ∧ piOf (r - 1) 0 e < e ∧
      4 * piOf (r - 1) 0 e < ((j : ℤ) - 1) * e ∧ 2 * piOf (r - 1) 0 e < d := by
  have hj' : (5 : ℤ) ≤ j := by exact_mod_cast hj
  have h2e : 2 * e ≤ 2 * (r + α) + (α - 1) := by
    by_contra hcon
    have h1 : a * (2 * (r + α) + α) ≤ a * (2 * e) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : 0 ≤ (a - 2) * α := mul_nonneg (by omega) (by omega)
    nlinarith
  have he3 : e ≤ 3 * r - 2 := by omega
  rw [pi0_two_terms hr (by omega) he3]
  have h4e : 4 * e ≤ ((j : ℤ) - 1) * e := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hj5 : 5 * (r + 1) ≤ (j : ℤ) * (r + 1) := mul_le_mul_of_nonneg_right hj' (by omega)
  have hdd : 5 * r + 6 ≤ d := by omega
  have g1 : 2 * e ≤ 5 * r - 4 := by omega
  have g2 : max 0 (e - r) + max 0 (e - 2 * r + 1) ≤ max (e - r) (2 * e - 3 * r + 1) := by
    simp only [max_def]; split_ifs <;> omega
  have g3 : max 0 (e - r) + max 0 (e - 2 * r + 1) < e := by
    simp only [max_def]; split_ifs <;> omega
  refine ⟨h2e, g1, g2, g3, by linarith, by linarith⟩

/-- **End of `prop:high-last`.** For `r ≥ 4`, `1 ≤ e`, `2e ≤ 5r`, `d ≥ 6r + 1`, `j ≥ 5`:
`e ≤ 3r − 2`, `π_0(e, r) < e`, `2π_0(e, r) ≤ 2e − 2 < 5r < d` and `4π_0(e, r) < (j − 1)e`. -/
theorem high_last_end {r e d : ℤ} {j : ℕ} (hr : 4 ≤ r) (he1 : 1 ≤ e) (he : 2 * e ≤ 5 * r)
    (hd : 6 * r + 1 ≤ d) (hj : 5 ≤ j) :
    e ≤ 3 * r - 2 ∧ piOf (r - 1) 0 e < e ∧ 2 * piOf (r - 1) 0 e ≤ 2 * e - 2 ∧
      2 * e - 2 < 5 * r ∧ 5 * r < d ∧ 4 * piOf (r - 1) 0 e < ((j : ℤ) - 1) * e := by
  have hj' : (5 : ℤ) ≤ j := by exact_mod_cast hj
  have he3 : e ≤ 3 * r - 2 := by omega
  rw [pi0_two_terms (by omega) he1 he3]
  have h4e : 4 * e ≤ ((j : ℤ) - 1) * e := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have g3 : max 0 (e - r) + max 0 (e - 2 * r + 1) < e := by
    simp only [max_def]; split_ifs <;> omega
  refine ⟨he3, g3, by linarith, by omega, by omega, by linarith⟩

/-- Moving `A` from index `q` to index `p` in a termwise comparison. -/
theorem sum_shift_le (v w : ℕ → ℤ) {J p q : ℕ} (hp : p ∈ Icc 1 J) (hq : q ∈ Icc 1 J) (A : ℤ)
    (hf : ∀ i ∈ Icc 1 J, v i + (if i = p then A else 0) - (if i = q then A else 0) ≤ w i) :
    ∑ i ∈ Icc 1 J, v i ≤ ∑ i ∈ Icc 1 J, w i := by
  have := Finset.sum_le_sum hf
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos hp, if_pos hq] at this
  linarith

section ordinary

variable {r α d : ℤ} {h : ℕ → ℤ}

/-- **Proposition `prop:high-ordinary`, the count `(eq:high-ord-count)`.** Let `α < r`,
`Σ v_i > π_α`, the product bound `(eq:high-prod)`, a first drop at `j ≥ 4` (increments
`≥ r + α` before `j`, `r ≤ s_j < r + α`, `h_j < d`). With `a = ⌊j/2⌋`, `n = 2a`,
`R = h_a − 1`, `γ = h_n − 2h_a + 1`: `0 ≤ γ ≤ R − 3` and `d ≥ 2R + 2γ + 3`. -/
theorem high_ordinary (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α < r) (hd1 : 1 ≤ d)
    (h1 : h 1 = r + 1) (hprod : ∀ i l, 1 ≤ i → 1 ≤ l → min d (h i + h l - 1) ≤ h (i + l))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d ≤ J)
    (hgen : piOf r α d < ∑ i ∈ Icc 1 J, (d - h i)) {j : ℕ} (hj : 4 ≤ j)
    (hbefore : ∀ i, 2 ≤ i → i < j → r + α ≤ h i - h (i - 1))
    (hs : r ≤ h j - h (j - 1)) (hs' : h j - h (j - 1) < r + α) (hjd : h j < d) :
    0 ≤ h (2 * (j / 2)) - 2 * h (j / 2) + 1 ∧
      h (2 * (j / 2)) - 2 * h (j / 2) + 1 ≤ (h (j / 2) - 1) - 3 ∧
      2 * (h (j / 2) - 1) + 2 * (h (2 * (j / 2)) - 2 * h (j / 2) + 1) + 3 ≤ d := by
  have hblock := high_block_lt hα hαr hd1 h1 hprod hle J hJ hgen hbefore
  have grow : ∀ i, 1 ≤ i → i < j → (i : ℤ) * (r + α) - α + 1 ≤ h i := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; simp [h1]
    | succ l hl ih =>
      intro hlj
      have := ih (by omega)
      have hb := hbefore (l + 1) (by omega) hlj
      simp only [Nat.add_sub_cancel] at hb
      push_cast; nlinarith
  have hcast : ∀ i, 1 ≤ i → min d (h i + r) ≤ h (i + 1) := fun i hi => by
    have := hprod i 1 hi le_rfl; rwa [h1, show h i + (r + 1) - 1 = h i + r by ring] at this
  have hwB0 := wB_nonneg r α d
  have hJ' : (j : ℤ) + 1 ≤ J := by
    have := grow (j - 1) (by omega) (by omega)
    have e : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
    rw [e] at this
    have : ((j : ℤ) - 1) * 1 ≤ ((j : ℤ) - 1) * (r + α) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  -- the termwise bound before the drop
  have hw_before : ∀ i, 1 ≤ i → i < j → d - h i ≤ wB r α d i := by
    intro i hi hij
    have := grow i hi hij
    unfold wB
    generalize (i : ℤ) * (r + α) = K at this ⊢
    omega
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' j
  · -- `j = 2a`, `n = j`
    subst ha
    rw [show 2 * a / 2 = a by omega]
    have ha2 : 2 ≤ a := by omega
    have hga := grow a (by omega) (by omega)
    have hgk := grow (2 * a - 1) (by omega) (by omega)
    have hbk := hblock (2 * a - 1) (by omega) (by omega)
    have hpa := hprod a a (by omega) (by omega)
    rw [show a + a = 2 * a by ring] at hpa
    have ek : ((2 * a - 1 : ℕ) : ℤ) * (r + α) = 2 * ((a : ℤ) * (r + α)) - (r + α) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * a)]; ring
    rw [ek] at hgk hbk
    have hsj : h (2 * a) - h (2 * a - 1) = h (2 * a) - h (2 * a - 1) := rfl
    have hP : 2 * (r + α) ≤ (a : ℤ) * (r + α) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha2) (by omega)
    generalize hPdef : (a : ℤ) * (r + α) = P at hga hgk hbk hP
    have hγ0 : 2 * h a - 1 ≤ h (2 * a) := by
      simp only [min_def] at hpa; split_ifs at hpa <;> omega
    refine ⟨by omega, by omega, ?_⟩
    by_contra hcon
    set A := h (2 * a - 1) - (2 * P - (r + α) - α + 1) with hA
    -- `v_{j+1} ≤ A` and `v_{j+2} = 0`
    have c1 : min d (h (2 * a) + r) ≤ h (2 * a + 1) := hcast (2 * a) (by omega)
    have hv1 : d - h (2 * a + 1) ≤ A := by
      have := hle (2 * a + 1); simp only [min_def] at c1; split_ifs at c1 <;> omega
    have c2 : min d (h (2 * a + 1) + r) ≤ h (2 * a + 2) := hcast (2 * a + 1) (by omega)
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ 2 * a + 2)
      (by have := hle (2 * a + 2); simp only [min_def] at c2; split_ifs at c2 <;> omega)
    refine absurd (sum_shift_le (fun i => d - h i) (wB r α d)
      (J := J) (p := 2 * a - 1) (q := 2 * a + 1) (by simp only [Finset.mem_Icc]; omega)
      (by simp only [Finset.mem_Icc]; omega) A fun i hi => ?_) (not_le.2 ?_)
    · simp only [Finset.mem_Icc] at hi
      rcases Nat.lt_or_ge i (2 * a - 1) with hi1 | hi1
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hw_before i hi.1 (by omega); omega
      rcases (by omega : i = 2 * a - 1 ∨ i = 2 * a ∨ i = 2 * a + 1 ∨ 2 * a + 2 ≤ i) with
        rfl | rfl | rfl | hi2
      · rw [if_pos rfl, if_neg (by omega)]
        unfold wB; rw [ek, hPdef]; omega
      · rw [if_neg (by omega), if_neg (by omega)]
        unfold wB
        rw [show ((2 * a : ℕ) : ℤ) * (r + α) = 2 * P by push_cast; rw [← hPdef]; ring]
        omega
      · rw [if_neg (by omega), if_pos rfl]
        have := hwB0 (2 * a + 1); omega
      · rw [if_neg (by omega), if_neg (by omega), hfull i hi2]
        have := hwB0 i; omega
    · rwa [setup_weights_a (by omega) hαr hd1 J hJ] at hgen
  · -- `j = 2a + 1`, `n = j − 1`
    subst ha
    rw [show (2 * a + 1) / 2 = a by omega]
    have ha2 : 2 ≤ a := by omega
    simp only [Nat.add_sub_cancel] at hs hs'
    have hga := grow a (by omega) (by omega)
    have hgk := grow (2 * a) (by omega) (by omega)
    have hbk := hblock (2 * a) (by omega) (by omega)
    have hpa := hprod a a (by omega) (by omega)
    rw [show a + a = 2 * a by ring] at hpa
    have ek : ((2 * a : ℕ) : ℤ) * (r + α) = 2 * ((a : ℤ) * (r + α)) := by push_cast; ring
    rw [ek] at hgk hbk
    have hP : 2 * (r + α) ≤ (a : ℤ) * (r + α) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha2) (by omega)
    generalize hPdef : (a : ℤ) * (r + α) = P at hga hgk hbk hP
    have hγ0 : 2 * h a - 1 ≤ h (2 * a) := by
      simp only [min_def] at hpa; split_ifs at hpa <;> omega
    refine ⟨by omega, by omega, ?_⟩
    by_contra hcon
    set A := h (2 * a) - (2 * P - α + 1) with hA
    have c1 : min d (h (2 * a) + r) ≤ h (2 * a + 1) := hcast (2 * a) (by omega)
    have hv1 : d - h (2 * a + 1) ≤ A := by
      have := hle (2 * a + 1); simp only [min_def] at c1; split_ifs at c1 <;> omega
    have c2 : min d (h (2 * a + 1) + r) ≤ h (2 * a + 2) := hcast (2 * a + 1) (by omega)
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ 2 * a + 2)
      (by have := hle (2 * a + 2); simp only [min_def] at c2; split_ifs at c2 <;> omega)
    refine absurd (sum_shift_le (fun i => d - h i) (wB r α d)
      (J := J) (p := 2 * a) (q := 2 * a + 1) (by simp only [Finset.mem_Icc]; omega)
      (by simp only [Finset.mem_Icc]; omega) A fun i hi => ?_) (not_le.2 ?_)
    · simp only [Finset.mem_Icc] at hi
      rcases Nat.lt_or_ge i (2 * a) with hi1 | hi1
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hw_before i hi.1 (by omega); omega
      rcases (by omega : i = 2 * a ∨ i = 2 * a + 1 ∨ 2 * a + 2 ≤ i) with rfl | rfl | hi2
      · rw [if_pos rfl, if_neg (by omega)]
        unfold wB; rw [ek, hPdef]; omega
      · rw [if_neg (by omega), if_pos rfl]
        have := hwB0 (2 * a + 1); omega
      · rw [if_neg (by omega), if_neg (by omega), hfull i hi2]
        have := hwB0 i; omega
    · rwa [setup_weights_a (by omega) hαr hd1 J hJ] at hgen

end ordinary

/-- The weight `w^r_i` when `0 ≤ ζ_i = 2ri − d ≤ 2r`: with `c = 2r − ζ_i`,
`w^r_i ≥ ⌈c/2⌉`, `w^r_i = r + 1` if `ζ_i = 0`, and `w^r_i ≥ 1` if `ζ_i = 2r`. -/
theorem wR_mid {r d : ℤ} {i : ℕ} (hi : 2 ≤ i) (hr : 2 ≤ r) (h0 : 0 ≤ 2 * r * i - d)
    (h1 : 2 * r * i - d ≤ 2 * r) :
    (2 * r - (2 * r * i - d) + 1) / 2 ≤ wR r d i ∧ (2 * r * i - d = 0 → r + 1 ≤ wR r d i) ∧
      (2 * r * i - d = 2 * r → 1 ≤ wR r d i) := by
  have hi1 : i ≠ 1 := by omega
  unfold wR
  simp only [hi1, ite_false, sub_zero]
  generalize 2 * r * (i : ℤ) - d = z at h0 h1 ⊢
  refine ⟨?_, fun hz => ?_, fun hz => ?_⟩ <;> split_ifs <;> omega

theorem sum_Icc_six (f : ℕ → ℤ) :
    ∑ i ∈ Icc 1 6, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Finset.sum_Icc_succ_top (by norm_num), sum_Icc_five]

section last

variable {r d : ℤ} {h : ℕ → ℤ}

/-- **Proposition `prop:high-last`, the count `(eq:high-last-count)`.** Let `α = r ≥ 4`,
`Σ v_i > π_r`, the product bound `(eq:high-prod)`, a first drop at `j ≥ 4` (so `h₂ ≥ 3r`,
`h₃ ≥ 5r`, and `h₄ < d`), and Lemma `lem:high-rnc` for `A = W⁴` in numerical form
(`h₅ ≤ h₄ + r`, `h₅ ≤ d − 2` imply `h₂ = min(d, 2r+1)`). With `R = h₂ − 1`,
`γ' = h₄ − 2h₂ + 1`: either `Γ` is in the exceptional family `(eq:high-family)`, or
`0 ≤ γ' ≤ R − 2` and `d ≥ 2R + 2γ' + 3 + 2·[γ' = R − 2]`. -/
theorem high_last (hr : 4 ≤ r) (h1 : h 1 = r + 1)
    (hprod : ∀ i l, 1 ≤ i → 1 ≤ l → min d (h i + h l - 1) ≤ h (i + l))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d + 1 ≤ J)
    (hgen : piLastOf r d < ∑ i ∈ Icc 1 J, (d - h i)) (h2 : 3 * r ≤ h 2) (h3 : 5 * r ≤ h 3)
    (h4d : h 4 < d) (hrnc : h 5 ≤ h 4 + r → h 5 ≤ d - 2 → h 2 = min d (2 * r + 1)) :
    (∃ u, 1 ≤ u ∧ u ≤ r - 1 ∧ d = 6 * r + 2 * u ∧ h 2 = 3 * r ∧ h 3 = 5 * r ∧
        h 4 = 6 * r - 1 + u) ∨
      (0 ≤ h 4 - 2 * h 2 + 1 ∧ h 4 - 2 * h 2 + 1 ≤ (h 2 - 1) - 2 ∧
        2 * (h 2 - 1) + 2 * (h 4 - 2 * h 2 + 1) + 3 +
          2 * (if h 4 - 2 * h 2 + 1 = (h 2 - 1) - 2 then 1 else 0) ≤ d) := by
  have hcast : ∀ i, 1 ≤ i → min d (h i + r) ≤ h (i + 1) := fun i hi => by
    have := hprod i 1 hi le_rfl; rwa [h1, show h i + (r + 1) - 1 = h i + r by ring] at this
  have p22 : min d (h 2 + h 2 - 1) ≤ h 4 := hprod 2 2 (by norm_num) (by norm_num)
  have c3 : min d (h 3 + r) ≤ h 4 := hcast 3 (by norm_num)
  have hγ0 : 2 * h 2 - 1 ≤ h 4 := by simp only [min_def] at p22; split_ifs at p22 <;> omega
  have h43 : h 3 + r ≤ h 4 := by simp only [min_def] at c3; split_ifs at c3 <;> omega
  have hd : 2 * r + 1 ≤ d := by omega
  have hb := high_block_top (by omega) hd h1 hprod hle J hJ hgen h2 h3
  by_cases hcount : 2 * (h 2 - 1) + 2 * (h 4 - 2 * h 2 + 1) + 3 +
      2 * (if h 4 - 2 * h 2 + 1 = (h 2 - 1) - 2 then 1 else 0) ≤ d
  · exact Or.inr ⟨by omega, by omega, hcount⟩
  left
  have hR2 : h 4 - 2 * h 2 + 1 ≤ (h 2 - 1) - 2 := by omega
  -- the deficits beyond `4`
  have hv4 : d - h 4 ≤ 3 * r := by split_ifs at hcount <;> omega
  have c4 : d ≤ h 5 ∨ h 4 + r ≤ h 5 := min_le_iff.1 (hcast 4 (by norm_num))
  have c5 : d ≤ h 6 ∨ h 5 + r ≤ h 6 := min_le_iff.1 (hcast 5 (by norm_num))
  have c6 : d ≤ h 7 ∨ h 6 + r ≤ h 7 := min_le_iff.1 (hcast 6 (by norm_num))
  have p42 : d ≤ h 6 ∨ h 4 + h 2 - 1 ≤ h 6 := min_le_iff.1 (hprod 4 2 (by norm_num) (by norm_num))
  clear c3
  have hl5 := hle 5; have hl6 := hle 6; have hl7 := hle 7; have hl3 := hle 3
  have h5' : h 4 + r ≤ h 5 ∨ h 5 = d := by omega
  have h6' : h 5 + r ≤ h 6 ∨ h 6 = d := by omega
  have h7 : h 7 = d := by omega
  clear c4 c5 c6
  have hfull := full_after (by omega) hcast hle (by norm_num : 1 ≤ 7) h7
  rw [sum_Icc_prefix _ (by omega : 6 ≤ J) (fun i hi => by rw [hfull i (by omega)]; ring),
    sum_Icc_six, h1, setup_weights_b (by omega) hd J hJ] at hgen
  have hw6 : ∑ i ∈ Icc 1 6, wR r d i ≤ ∑ i ∈ Icc 1 J, wR r d i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
      fun i hi _ => wR_nonneg (by omega) hd i (Finset.mem_Icc.1 hi).1
  rw [sum_Icc_six, wR_one (by omega) hd] at hw6
  -- lower bounds for the weights
  have w2 := (high_weights_last (r := r) (d := d) (by omega) (i := 2) le_rfl).1
  have w3 := (high_weights_last (r := r) (d := d) (by omega) (i := 3) (by norm_num)).1
  have w4 := (high_weights_last (r := r) (d := d) (by omega) (i := 4) (by norm_num)).1
  have w5 := (high_weights_last (r := r) (d := d) (by omega) (i := 5) (by norm_num)).1
  have w6 := wR_nonneg (r := r) (d := d) (by omega) hd 6 (by norm_num)
  push_cast at w2 w3 w4 w5
  have w2' : d - 3 * r ≤ wR r d 2 := le_trans (le_max_right _ _) (by linarith)
  have w3' : d - 5 * r ≤ wR r d 3 := le_trans (le_max_right _ _) (by linarith)
  have w4' : d - 7 * r ≤ wR r d 4 := by have := le_trans (le_max_right _ _) w4; linarith
  have w5' : 0 ≤ wR r d 5 ∧ d - 9 * r ≤ wR r d 5 :=
    ⟨le_trans (le_max_left _ _) w5, by have := le_trans (le_max_right _ _) w5; linarith⟩
  clear w2 w3 w4 w5
  generalize wR r d 2 = W2 at w2' hw6
  generalize wR r d 3 = W3 at w3' hw6
  generalize hW6 : wR r d 6 = W6 at w6 hw6
  generalize ∑ i ∈ Icc 1 J, wR r d i = SW at hw6 hgen
  rcases eq_or_lt_of_le hR2 with hR | hR
  · -- `γ' = R − 2`: then `r = 4`, `h₂ = 12`, `h₄ = 32`, `d ≤ 44`
    exfalso
    rw [if_pos hR] at hcount
    have hr4 : r = 4 := by omega
    subst hr4
    rcases h5' with h5' | h5' <;> rcases h6' with h6' | h6' <;> omega
  rw [if_neg (by omega)] at hcount
  have hrnc2 : h 4 + r < h 5 ∨ d - 2 < h 5 ∨ h 2 ≤ 2 * r + 1 := by
    by_cases a : h 5 ≤ h 4 + r
    · by_cases b : h 5 ≤ d - 2
      · exact Or.inr (Or.inr (by rw [hrnc a b]; exact min_le_right _ _))
      · omega
    · omega
  rcases le_or_gt d (8 * r) with hd8 | hd8
  · -- (i) `d = 6r + c`, `1 ≤ c ≤ 2r`
    have H := wR_mid (r := r) (d := d) (i := 4) (by norm_num) (by omega) (by push_cast; omega)
      (by push_cast; omega)
    push_cast at H
    obtain ⟨m1, m2, -⟩ := H
    have m5 : d = 8 * r → 1 ≤ wR r d 5 := fun e =>
      (wR_mid (r := r) (d := d) (i := 5) (by norm_num) (by omega) (by push_cast; omega)
        (by push_cast; omega)).2.2 (by push_cast; omega)
    generalize wR r d 4 = W4 at w4' m1 m2 hw6
    generalize wR r d 5 = W5 at w5' m5 hw6
    refine ⟨(d - 6 * r) / 2, ?_⟩
    rcases h5' with h5' | h5' <;> rcases h6' with h6' | h6' <;> omega
  · -- (ii) `d = 8r + c`, `1 ≤ c ≤ 2r + 2`
    exfalso
    have p42' : h 6 = d := by omega
    rcases le_or_gt d (10 * r) with hd10 | hd10
    · have H := wR_mid (r := r) (d := d) (i := 5) (by norm_num) (by omega) (by push_cast; omega)
        (by push_cast; omega)
      push_cast at H
      obtain ⟨m1, -, m3⟩ := H
      generalize wR r d 4 = W4 at w4' hw6
      generalize wR r d 5 = W5 at w5' m1 m3 hw6
      rcases h5' with h5' | h5' <;> omega
    · generalize wR r d 4 = W4 at w4' hw6
      generalize wR r d 5 = W5 at w5' hw6
      rcases h5' with h5' | h5' <;> omega

end last

end Castelnuovo.GNum
