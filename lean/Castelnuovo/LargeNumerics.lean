import Castelnuovo.LastIndex
import Castelnuovo.LowPi
import Castelnuovo.UniformPosition
import Castelnuovo.Thresholds

/-!
# Numerical lemmas of `eh_large_ranges.tex`

Source: `paper/eh_large_ranges.tex`.

We work with an abstract shifted Hilbert function `f : ℕ → ℤ` (`f j = h_Γ(j) − 1`) satisfying
the inequalities `(genineq)`: `f 1 = r`, `f (i + j) ≥ min(N, f i + f j)`, `f j ≤ N`, where
`N = d − 1`. The genus is bounded by the sum of the defects `N − f j`.

* `wLast_one`, `wLast_ge`: Lemma `lem:weights`(c), `w^top_1 = d − 1 − r` and
  `w^top_j ≥ (d − (2j − 1) r)_+` for `j ≥ 2`.
* `twoBranches_sum`: the numerical core of Lemma `lem:twobranches` (second branch): if
  `f 2 ≥ 3r − 1`, `N ≥ 36r + 1` and `f 4 ≥ 8r + ⌊r/7⌋`, then the defects add up to at most
  `π_r`. Hence under `p_a > π_r` one has `f 4 < 8r + ⌊r/7⌋`.
* `excess_sum_b`, `excess_sum_c`, `excess_sum_d`: Lemma `lem:gammabound`, the three cases beyond
  the one already in `UniformPosition.lean` (`γ ≥ 2α`).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.LargeNum

open Finset

/-! ### The last-index weights -/

theorem wLast_one {r d : ℤ} (hr : 0 ≤ r) (hd : 2 * r + 1 ≤ d) : wLast r d 1 = d - 1 - r := by
  unfold wLast wTerm
  simp only [if_true, Nat.cast_one, mul_one]
  have h1 : ¬ ((2 * r - d) % 2 = 0 ∧ 2 ≤ 2 * r - d ∧ 2 * r - d ≤ 2 * r - 2) := by omega
  rw [if_neg h1]
  simp only [max_def]
  split_ifs <;> omega

theorem wLast_ge {r d : ℤ} (hr : 1 ≤ r) {j : ℕ} (hj : 2 ≤ j) :
    max 0 (d - (2 * (j : ℤ) - 1) * r) ≤ wLast r d j := by
  unfold wLast wTerm
  have hj1 : j ≠ 1 := by omega
  simp only [hj1, ite_false, sub_zero]
  have hj' : (2 : ℤ) ≤ j := by exact_mod_cast hj
  set t := 2 * r * (j : ℤ) - d with ht
  have hrel : d - (2 * (j : ℤ) - 1) * r = r - t := by rw [ht]; ring
  rw [hrel]
  simp only [max_def]
  split_ifs <;> omega

/-! ### Growth in steps of four -/

/-- From `x ≥ min(N, A)` and `y ≥ B ≥ 0`: `min(N, x + y) ≥ min(N, A + B)`. -/
theorem min_add_le {N A B x y : ℤ} (hB : 0 ≤ B) (hx : min N A ≤ x) (hy : B ≤ y) :
    min N (A + B) ≤ min N (x + y) := by
  simp only [min_def] at *
  split_ifs at * <;> omega

variable {f : ℕ → ℤ} {N r : ℤ}

/-- `f (4a + b) ≥ min(N, a·Q + F b)` where `Q ≤ f 4`, `F 0 = 0`, `min(N, F b) ≤ f b` for
`1 ≤ b ≤ 3`. -/
theorem lower_four (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j))
    {Q : ℤ} (hQ0 : 0 ≤ Q) (h4 : Q ≤ f 4) (F : ℕ → ℤ) (hF0 : F 0 = 0)
    (hF : ∀ b, 1 ≤ b → b < 4 → min N (F b) ≤ f b) :
    ∀ a b : ℕ, b < 4 → 1 ≤ 4 * a + b → min N (a * Q + F b) ≤ f (4 * a + b) := by
  intro a
  induction a with
  | zero =>
    intro b hb hb1
    simpa using hF b (by omega) hb
  | succ a ih =>
    intro b hb _
    rcases Nat.eq_zero_or_pos (4 * a + b) with h0 | hpos
    · have ha : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha hb0
      simp only [hF0, Nat.cast_one, one_mul, add_zero, Nat.cast_zero, zero_add, mul_zero]
      exact (min_le_right _ _).trans h4
    · have hstep := hsup (4 * a + b) 4 hpos (by norm_num)
      have heq : 4 * (a + 1) + b = 4 * a + b + 4 := by ring
      rw [heq]
      refine le_trans ?_ hstep
      have h := min_add_le (B := Q) hQ0 (ih b hb hpos) h4
      have e : ((a + 1 : ℕ) : ℤ) * Q + F b = (a * Q + F b) + Q := by push_cast; ring
      rw [e]
      exact h

/-! ### Regrouping a sum in blocks of four -/

theorem sum_blocks (h : ℕ → ℤ) (A : ℕ) :
    ∑ j ∈ Icc 1 (4 * A + 3), h j =
      h 1 + h 2 + h 3 + ∑ a ∈ Icc 1 A, (h (4 * a) + h (4 * a + 1) + h (4 * a + 2) + h (4 * a + 3)) := by
  induction A with
  | zero => simp [Finset.sum_Icc_succ_top]
  | succ A ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ A + 1 by omega)
      (fun a => h (4 * a) + h (4 * a + 1) + h (4 * a + 2) + h (4 * a + 3)), ← add_assoc, ← ih,
      sum_Icc_one_eq, sum_Icc_one_eq]
    have e : 4 * (A + 1) + 3 = 4 * A + 3 + 1 + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have e1 : 4 * (A + 1) = 4 * A + 3 + 1 := by ring
    have e2 : 4 * (A + 1) + 1 = 4 * A + 3 + 1 + 1 := by ring
    have e3 : 4 * (A + 1) + 2 = 4 * A + 3 + 1 + 1 + 1 := by ring
    rw [e3, e2, e1]
    ring

/-! ### Lemma `lem:twobranches`, second branch -/

/-- The lower bounds `F = (0, r, 3r − 1, 4r − 1)` for `f 0, …, f 3`. -/
def Fb (r : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => r
  | 2 => 3 * r - 1
  | _ => 4 * r - 1

/-- One block of four: the weights exceed the defects by `2 + 4v` if the last bracket is
nonnegative, and by a nonnegative amount in any case. -/
theorem block_aux {X v r D0 D1 D2 D3 w0 w1 w2 w3 : ℤ} (hv : 0 ≤ v) (hr : 1 ≤ r)
    (d0 : D0 ≤ max 0 X) (d1 : D1 ≤ max 0 (X - r)) (d2 : D2 ≤ max 0 (X - 3 * r + 1))
    (d3 : D3 ≤ max 0 (X - 4 * r + 1))
    (e0 : max 0 (X + v + r + 1) ≤ w0) (e1 : max 0 (X - r + v + 1) ≤ w1)
    (e2 : max 0 (X - 3 * r + 1 + v) ≤ w2) (e3 : max 0 (X - 4 * r + 1 + v - r) ≤ w3) :
    0 ≤ (w0 - D0) + (w1 - D1) + (w2 - D2) + (w3 - D3) ∧
      (0 ≤ X - 4 * r + 1 → 2 + 4 * v ≤ (w0 - D0) + (w1 - D1) + (w2 - D2) + (w3 - D3)) := by
  simp only [max_def] at *
  constructor
  · split_ifs at * <;> omega
  · intro hX
    split_ifs at * <;> omega

/-- **The quartic bound** (Lemma `lem:twobranches`). If `f 1 = r ≥ 4`, `f 2 ≥ 3r − 1`,
`N ≥ 36 r + 1` and `f 4 ≥ 8r + ⌊r/7⌋`, then the defects up to `4A + 3` (`A ≥ 3`) add up to at
most the corresponding last-index weights. -/
theorem twoBranches_sum (hr : 4 ≤ r) (hN : 36 * r + 1 ≤ N) (hf1 : f 1 = r)
    (hf2 : 3 * r - 1 ≤ f 2) (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j))
    (hle : ∀ j, f j ≤ N) (h4 : 8 * r + r / 7 ≤ f 4) (A : ℕ) (hA : 3 ≤ A) :
    ∑ j ∈ Icc 1 (4 * A + 3), (N - f j) ≤ ∑ j ∈ Icc 1 (4 * A + 3), wLast r (N + 1) j := by
  set u := r / 7 with hu
  have hu0 : 0 ≤ u := Int.ediv_nonneg (by omega) (by norm_num)
  have hu7 : 7 * u ≤ r := by omega
  have hu7' : r < 7 * u + 7 := by omega
  set Q := 8 * r + u with hQ
  have hf3 : min N (4 * r - 1) ≤ f 3 := by
    have h : min N (f 1 + f 2) ≤ f 3 := hsup 1 2 le_rfl (by norm_num)
    rw [hf1] at h
    simp only [min_def] at *
    split_ifs at * <;> omega
  have hF : ∀ b, 1 ≤ b → b < 4 → min N (Fb r b) ≤ f b := by
    intro b hb1 hb4
    interval_cases b
    · show min N r ≤ f 1
      rw [hf1]; exact min_le_right _ _
    · show min N (3 * r - 1) ≤ f 2
      exact (min_le_right _ _).trans hf2
    · exact hf3
  have hlow := lower_four hsup (by omega : (0 : ℤ) ≤ Q) h4 (Fb r) rfl hF
  have hD : ∀ a b : ℕ, 1 ≤ a → b < 4 → N - f (4 * a + b) ≤ max 0 (N - (a * Q + Fb r b)) := by
    intro a b ha hb
    have h := hlow a b hb (by omega)
    simp only [max_def, min_def] at *
    split_ifs at * <;> omega
  have hW : ∀ a b : ℕ, 1 ≤ a → b < 4 →
      max 0 (N - (a * Q + Fb r b) + (a * u + Fb r b - (2 * (b : ℤ) - 1) * r + 1)) ≤
        wLast r (N + 1) (4 * a + b) := by
    intro a b ha hb
    have h := wLast_ge (d := N + 1) (by omega : (1 : ℤ) ≤ r) (j := 4 * a + b) (by omega)
    have e : N - (a * Q + Fb r b) + (a * u + Fb r b - (2 * (b : ℤ) - 1) * r + 1) =
        N + 1 - (2 * ((4 * a + b : ℕ) : ℤ) - 1) * r := by
      simp only [hQ]; push_cast; ring
    rw [e]; exact h
  set g : ℕ → ℤ := fun j => wLast r (N + 1) j - (N - f j) with hg
  have hblock : ∀ a : ℕ, 1 ≤ a →
      0 ≤ g (4 * a) + g (4 * a + 1) + g (4 * a + 2) + g (4 * a + 3) ∧
      (0 ≤ N - a * Q - 4 * r + 1 →
        2 + 4 * (a * u) ≤ g (4 * a) + g (4 * a + 1) + g (4 * a + 2) + g (4 * a + 3)) := by
    intro a ha
    have hau : 0 ≤ (a : ℤ) * u := mul_nonneg (by positivity) hu0
    have d0 := hD a 0 ha (by norm_num); have d1 := hD a 1 ha (by norm_num)
    have d2 := hD a 2 ha (by norm_num); have d3 := hD a 3 ha (by norm_num)
    have w0 := hW a 0 ha (by norm_num); have w1 := hW a 1 ha (by norm_num)
    have w2 := hW a 2 ha (by norm_num); have w3 := hW a 3 ha (by norm_num)
    set X := N - a * Q with hX
    set v := (a : ℤ) * u with hv
    have r0 : N - (a * Q + Fb r 0) = X := by simp only [Fb, hX]; ring
    have r1 : N - (a * Q + Fb r 1) = X - r := by simp only [Fb, hX]; ring
    have r2 : N - (a * Q + Fb r 2) = X - 3 * r + 1 := by simp only [Fb, hX]; ring
    have r3 : N - (a * Q + Fb r 3) = X - 4 * r + 1 := by simp only [Fb, hX]; ring
    have s0 : N - (a * Q + Fb r 0) + (a * u + Fb r 0 - (2 * ((0 : ℕ) : ℤ) - 1) * r + 1) =
        X + v + r + 1 := by simp only [Fb, hX, hv]; push_cast; ring
    have s1 : N - (a * Q + Fb r 1) + (a * u + Fb r 1 - (2 * ((1 : ℕ) : ℤ) - 1) * r + 1) =
        X - r + v + 1 := by simp only [Fb, hX, hv]; push_cast; ring
    have s2 : N - (a * Q + Fb r 2) + (a * u + Fb r 2 - (2 * ((2 : ℕ) : ℤ) - 1) * r + 1) =
        X - 3 * r + 1 + v := by simp only [Fb, hX, hv]; push_cast; ring
    have s3 : N - (a * Q + Fb r 3) + (a * u + Fb r 3 - (2 * ((3 : ℕ) : ℤ) - 1) * r + 1) =
        X - 4 * r + 1 + v - r := by simp only [Fb, hX, hv]; push_cast; ring
    rw [r0] at d0; rw [r1] at d1; rw [r2] at d2; rw [r3] at d3
    rw [s0] at w0; rw [s1] at w1; rw [s2] at w2; rw [s3] at w3
    have hb := block_aux hau (by omega) d0 d1 d2 d3 w0 w1 w2 w3
    simp only [g, add_zero] at hb ⊢
    exact ⟨by linarith [hb.1], fun h => by linarith [hb.2 h]⟩
  have g1 : g 1 = 0 := by
    simp only [g, hf1, wLast_one (by omega : (0:ℤ) ≤ r) (by omega : 2 * r + 1 ≤ N + 1)]; ring
  have g2 : 0 ≤ g 2 := by
    have h := (le_max_right _ _).trans
      (wLast_ge (d := N + 1) (by omega : (1 : ℤ) ≤ r) (j := 2) le_rfl)
    simp only [g]; push_cast at h; linarith
  have g3 : -r ≤ g 3 := by
    have h := (le_max_right _ _).trans
      (wLast_ge (d := N + 1) (by omega : (1 : ℤ) ≤ r) (j := 3) (by norm_num))
    have hf3' : 4 * r - 1 ≤ f 3 := by rw [min_eq_right (by omega)] at hf3; exact hf3
    simp only [g]; push_cast at h; linarith
  have hsum : ∑ j ∈ Icc 1 (4 * A + 3), g j =
      g 1 + g 2 + g 3 + ∑ a ∈ Icc 1 A, (g (4 * a) + g (4 * a + 1) + g (4 * a + 2) + g (4 * a + 3)) :=
    sum_blocks g A
  have hsub : ∑ a ∈ Icc 1 3, (g (4 * a) + g (4 * a + 1) + g (4 * a + 2) + g (4 * a + 3)) ≤
      ∑ a ∈ Icc 1 A, (g (4 * a) + g (4 * a + 1) + g (4 * a + 2) + g (4 * a + 3)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha; simp only [Finset.mem_Icc] at *; omega
    · intro a ha _; exact (hblock a (Finset.mem_Icc.1 ha).1).1
  have hthree : 6 + 24 * u ≤
      ∑ a ∈ Icc 1 3, (g (4 * a) + g (4 * a + 1) + g (4 * a + 2) + g (4 * a + 3)) := by
    have e : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have b1 := (hblock 1 le_rfl).2 (by push_cast; omega)
    have b2 := (hblock 2 (by norm_num)).2 (by push_cast; omega)
    have b3 := (hblock 3 (by norm_num)).2 (by push_cast; omega)
    push_cast at b1 b2 b3
    linarith
  have hfinal : 0 ≤ ∑ j ∈ Icc 1 (4 * A + 3), g j := by
    rw [hsum]; omega
  have : ∑ j ∈ Icc 1 (4 * A + 3), g j =
      ∑ j ∈ Icc 1 (4 * A + 3), wLast r (N + 1) j - ∑ j ∈ Icc 1 (4 * A + 3), (N - f j) := by
    simp only [g]; rw [Finset.sum_sub_distrib]
  linarith

/-- **Lemma `lem:twobranches`, conclusion of the second branch.** If the genus `p` is bounded by
the defects and exceeds `π_r`, then `f 4 < 8r + ⌊r/7⌋`. -/
theorem quartic_lt (hr : 4 ≤ r) (hN : 36 * r + 1 ≤ N) (hf1 : f 1 = r)
    (hf2 : 3 * r - 1 ≤ f 2) (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j))
    (hle : ∀ j, f j ≤ N) (A : ℕ) (hA : 3 ≤ A) (hJ : N + 2 ≤ 4 * A + 3) {p : ℤ}
    (hp : p ≤ ∑ j ∈ Icc 1 (4 * A + 3), (N - f j)) (hpi : piLastOf r (N + 1) < p) :
    f 4 < 8 * r + r / 7 := by
  by_contra h
  push Not at h
  have hs := twoBranches_sum hr hN hf1 hf2 hsup hle h A hA
  rw [piLastOf_eq_sum (by omega) (by omega) (4 * A + 3) (by push_cast; omega)] at hpi
  linarith

/-! ### Lemma `lem:gammabound` -/

/-- Once `f j₀ ≥ N`, all later values equal `N`. -/
theorem ge_N_of_ge (hr : 0 ≤ r) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (h0 : N ≤ f j₀) : ∀ j, j₀ ≤ j → N ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h0
  | succ j hj ih =>
    have h := hsup j 1 (by omega) le_rfl
    rw [hf1] at h
    simp only [min_def] at h
    split_ifs at h <;> omega

/-- A sum comparison with the second and third terms grouped. -/
theorem sum_le_grouped (D w : ℕ → ℤ) {J : ℕ} (hJ : 3 ≤ J) (h1 : D 1 ≤ w 1)
    (h23 : D 2 + D 3 ≤ w 2 + w 3) (hrest : ∀ j, 4 ≤ j → D j ≤ w j) :
    ∑ j ∈ range J, D (j + 1) ≤ ∑ j ∈ range J, w (j + 1) := by
  rw [← Finset.sum_range_add_sum_Ico _ hJ, ← Finset.sum_range_add_sum_Ico _ hJ]
  have hI : ∑ j ∈ Ico 3 J, D (j + 1) ≤ ∑ j ∈ Ico 3 J, w (j + 1) :=
    Finset.sum_le_sum fun j hj => hrest (j + 1) (by simp only [Finset.mem_Ico] at hj; omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith

variable {α : ℤ}

/-- The weights `w_j = w(α, j(r + α) − d)` with `d = N + 1`. -/
def wA (r α N : ℤ) (j : ℕ) : ℤ := wTerm α ((j : ℤ) * (r + α) - (N + 1))

theorem wA_ge_lin (r α N : ℤ) (j : ℕ) : α - 1 - ((j : ℤ) * (r + α) - (N + 1)) ≤ wA r α N j :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem wA_nonneg (r α N : ℤ) (j : ℕ) : 0 ≤ wA r α N j := le_max_left _ _

theorem piOf_eq_sum_wA {r α N : ℤ} (hα : 0 ≤ α) (hαr : α < r) (hN : 0 ≤ N) (J : ℕ)
    (hJ : N + 1 ≤ J) : piOf r α (N + 1) = ∑ j ∈ range J, wA r α N (j + 1) := by
  rw [piOf_eq_sum hα hαr (by omega) J hJ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wA]; push_cast; ring_nf

/-- Defects beyond a full degree vanish. -/
theorem defect_le_wA_of_full (hr : 0 ≤ r) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (h0 : N ≤ f j₀) (j : ℕ) (hj : j₀ ≤ j) : N - f j ≤ wA r α N j := by
  have := ge_N_of_ge hr hf1 hsup hj₀ h0 j hj
  have := wA_nonneg r α N j
  omega

/-- **Lemma `lem:gammabound`, the case `d ≤ 3r + α + 1`:** excess `γ ≥ α` forces the defects
below `π_α`. -/
theorem excess_sum_b (hα : 0 ≤ α) (hαr : α < r) (hd : N ≤ 3 * r + α) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    (hf2 : 2 * r + α ≤ f 2) (J : ℕ) (hJ : N + 1 ≤ J) (hJ3 : 3 ≤ J) (hN : 0 ≤ N) :
    ∑ j ∈ range J, (N - f (j + 1)) ≤ piOf r α (N + 1) := by
  rw [piOf_eq_sum_wA hα hαr hN J hJ]
  have hf3 : N ≤ f 3 := by
    have h : min N (f 1 + f 2) ≤ f 3 := hsup 1 2 le_rfl (by norm_num)
    rw [hf1] at h; simp only [min_def] at h; split_ifs at h <;> omega
  apply sum_le_grouped (fun j => N - f j) (wA r α N) hJ3
  · have := wA_ge_lin r α N 1; simp only [hf1]; push_cast at this; linarith
  · have h2 := wA_ge_lin r α N 2; have h3 := wA_nonneg r α N 3
    have := hle 3; push_cast at h2; beta_reduce; linarith
  · intro j hj
    exact defect_le_wA_of_full (by omega) hf1 hsup hle (by norm_num : 1 ≤ 3) hf3 j (by omega)

/-- **Lemma `lem:gammabound`, the case `d ≤ 4r + 3α`:** `2γ ≥ 3α` forces the defects below
`π_α`. -/
theorem excess_sum_c (hα : 0 ≤ α) (hαr : α < r) (hd : N + 1 ≤ 4 * r + 3 * α) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    {γ : ℤ} (hf2 : 2 * r + γ ≤ f 2) (hγ : 3 * α ≤ 2 * γ) (J : ℕ) (hJ : N + 1 ≤ J) (hJ3 : 3 ≤ J)
    (hN : 0 ≤ N) : ∑ j ∈ range J, (N - f (j + 1)) ≤ piOf r α (N + 1) := by
  rw [piOf_eq_sum_wA hα hαr hN J hJ]
  have hf3 : min N (f 1 + f 2) ≤ f 3 := hsup 1 2 le_rfl (by norm_num)
  have hf4 : N ≤ f 4 := by
    have h : min N (f 2 + f 2) ≤ f 4 := hsup 2 2 (by norm_num) (by norm_num)
    simp only [min_def] at h; split_ifs at h <;> omega
  rw [hf1] at hf3
  apply sum_le_grouped (fun j => N - f j) (wA r α N) hJ3
  · have := wA_ge_lin r α N 1; simp only [hf1]; push_cast at this; linarith
  · have h2 := wA_ge_lin r α N 2; have h3 := wA_ge_lin r α N 3
    have h2' := wA_nonneg r α N 2; have h3' := wA_nonneg r α N 3
    have := hle 3
    push_cast at h2 h3; beta_reduce
    simp only [min_def] at hf3; split_ifs at hf3 <;> linarith
  · intro j hj
    exact defect_le_wA_of_full (by omega) hf1 hsup hle (by norm_num : 1 ≤ 4) hf4 j hj

/-- **Lemma `lem:gammabound`, the last case:** `γ ≥ α` and `d < 3r + 2γ − α + 2` force the
defects below `π_α`. -/
theorem excess_sum_d (hα : 0 ≤ α) (hαr : α < r) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    {γ : ℤ} (hf2 : 2 * r + γ ≤ f 2) (hγ : α ≤ γ) (hd : N + 1 < 3 * r + 2 * γ - α + 2) (J : ℕ)
    (hJ : N + 1 ≤ J) (hJ3 : 3 ≤ J) (hN : 0 ≤ N) :
    ∑ j ∈ range J, (N - f (j + 1)) ≤ piOf r α (N + 1) := by
  rw [piOf_eq_sum_wA hα hαr hN J hJ]
  have hf3 : min N (f 1 + f 2) ≤ f 3 := hsup 1 2 le_rfl (by norm_num)
  have hf4 : N ≤ f 4 := by
    have h : min N (f 2 + f 2) ≤ f 4 := hsup 2 2 (by norm_num) (by norm_num)
    simp only [min_def] at h; split_ifs at h <;> omega
  rw [hf1] at hf3
  apply sum_le_grouped (fun j => N - f j) (wA r α N) hJ3
  · have := wA_ge_lin r α N 1; simp only [hf1]; push_cast at this; linarith
  · have h2 := wA_ge_lin r α N 2; have h3' := wA_nonneg r α N 3
    have := hle 3
    push_cast at h2; beta_reduce
    simp only [min_def] at hf3; split_ifs at hf3 <;> linarith
  · intro j hj
    exact defect_le_wA_of_full (by omega) hf1 hsup hle (by norm_num : 1 ≤ 4) hf4 j hj

/-! ### Lemma `lem:firstdrop` (indices below the last) -/

/-- Growth before the first drop: `f i ≥ i(r + α) − α` and `f i ≥ r + (i − 1)(s + 1)`. -/
theorem growth_before {s : ℤ} (hf1 : f 1 = r) {j : ℕ}
    (hbefore : ∀ i, 2 ≤ i → i < j → r + α ≤ f i - f (i - 1)) (hs : s + 1 ≤ r + α) :
    ∀ i, 1 ≤ i → i < j → (i : ℤ) * (r + α) - α ≤ f i ∧ r + ((i : ℤ) - 1) * (s + 1) ≤ f i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; simp [hf1]
  | succ i hi ih =>
    intro hij
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hb := hbefore (i + 1) (by omega) hij
    simp only [Nat.add_sub_cancel] at hb
    push_cast
    constructor <;> nlinarith

/-- **First drop, `α < r`** (Lemma `lem:firstdrop`). Let `j ≥ 2` be the first index with
increment `s = f j − f (j − 1) < r + α`. If the defects exceed `π_α`, then `r ≤ s`,
`v_j = N − f j ≥ s − r + 2` and `d = N + 1 ≥ j (s + 1) + 1`. -/
theorem firstDrop_lt (hα : 1 ≤ α) (hαr : α < r) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    (hN : 0 ≤ N) {j : ℕ} (hj : 2 ≤ j)
    (hbefore : ∀ i, 2 ≤ i → i < j → r + α ≤ f i - f (i - 1))
    (hdrop : f j - f (j - 1) < r + α) (J : ℕ) (hJ : N + 1 ≤ J)
    (hgen : piOf r α (N + 1) < ∑ i ∈ range J, (N - f (i + 1))) :
    r ≤ f j - f (j - 1) ∧ f j - f (j - 1) - r + 2 ≤ N - f j ∧
      (j : ℤ) * (f j - f (j - 1) + 1) + 1 ≤ N + 1 := by
  set s := f j - f (j - 1) with hsdef
  have hgrow := growth_before (s := s) hf1 hbefore (by omega)
  have hj1 := hgrow (j - 1) (by omega) (by omega)
  have hjc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
  rw [hjc] at hj1
  have hstep : min N (f (j - 1) + f 1) ≤ f j := by
    have := hsup (j - 1) 1 (by omega) le_rfl
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  rw [hf1] at hstep
  -- a small deficit at `j` is impossible
  have key : ¬ (N - f j ≤ 0 ∨ N - f j ≤ s - r + 1) := by
    intro hsmall
    have hvr : N - f j ≤ r := by rcases hsmall with h | h <;> omega
    have hfj1 : N ≤ f (j + 1) := by
      have := hsup j 1 (by omega) le_rfl
      rw [hf1] at this
      simp only [min_def] at this; split_ifs at this <;> omega
    rw [piOf_eq_sum_wA (by omega) hαr hN J hJ] at hgen
    have hall : ∀ i ∈ range J, N - f (i + 1) ≤ wA r α N (i + 1) := by
      intro i _
      rcases lt_trichotomy (i + 1) j with h | h | h
      · obtain ⟨hlo, -⟩ := hgrow (i + 1) (by omega) h
        have := wA_ge_lin r α N (i + 1)
        linarith
      · rw [h]
        rcases hsmall with h0 | h1
        · exact h0.trans (wA_nonneg r α N j)
        have hw : wTerm α ((j : ℤ) * (r + α) - (N + 1)) ≥
            α - ((j : ℤ) * (r + α) - (N + 1) + 1) / 2 :=
          (le_max_right _ _).trans' (le_max_right _ _)
        show N - f j ≤ wTerm α ((j : ℤ) * (r + α) - (N + 1))
        have hlin : 2 * (N - f j) ≤ (N + 1) - (j : ℤ) * (r + α) + 2 * α := by
          nlinarith [hj1.1]
        omega
      · exact defect_le_wA_of_full (by omega) hf1 hsup hle (by omega : 1 ≤ j + 1) hfj1 (i + 1)
          (by omega)
    have := Finset.sum_le_sum hall
    linarith
  have hrs : r ≤ s := by
    by_contra hcon
    push Not at hcon
    apply key
    left
    simp only [min_def] at hstep; split_ifs at hstep <;> omega
  have hv : s - r + 2 ≤ N - f j := by
    by_contra hcon
    push Not at hcon
    exact key (Or.inr (by omega))
  refine ⟨hrs, hv, ?_⟩
  have h2 := hj1.2
  nlinarith

/-! ### Arithmetic of Theorem A -/

/-- Castelnuovo's number `B_r(e) = Σ_{i ≥ 1} (e − 1 − i(r − 1))₊`. -/
def castB (r e : ℤ) : ℤ := ∑ i ∈ Icc 1 e.toNat, max 0 (e - 1 - (i : ℤ) * (r - 1))

/-- For `e ≤ 3r − 2` only the first two terms of `B_r(e)` can be positive, and `B_r(e) ≤ e`. -/
theorem castB_le (hr : 2 ≤ r) {e : ℤ} (he0 : 0 ≤ e) (he : e ≤ 3 * r - 2) : castB r e ≤ e := by
  unfold castB
  have hterm : ∀ i ∈ Icc 1 e.toNat, max 0 (e - 1 - (i : ℤ) * (r - 1)) ≤
      if i = 1 then max 0 (e - r) else if i = 2 then max 0 (e + 1 - 2 * r) else 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi' : (1 : ℤ) ≤ i := by exact_mod_cast hi.1
    split_ifs with h1 h2
    · subst h1; push_cast; apply le_of_eq; congr 1; ring
    · subst h2; push_cast; apply le_of_eq; congr 1; ring
    · have h3 : (3 : ℤ) ≤ i := by omega
      have : (3 : ℤ) * (r - 1) ≤ (i : ℤ) * (r - 1) := by nlinarith
      exact max_le le_rfl (by omega)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have c1 : ((Icc 1 e.toNat).filter (fun i => i = 1)).card ≤ 1 := by
    apply Finset.card_le_one.mpr; intro a ha b hb; simp at ha hb; omega
  have c2 : (((Icc 1 e.toNat).filter (fun i => ¬ i = 1)).filter (fun i => i = 2)).card ≤ 1 := by
    apply Finset.card_le_one.mpr; intro a ha b hb; simp at ha hb; omega
  simp only [Finset.sum_const, nsmul_eq_mul]
  have m1 : 0 ≤ max 0 (e - r) := le_max_left _ _
  have m2 : 0 ≤ max 0 (e + 1 - 2 * r) := le_max_left _ _
  have k1 : (((Icc 1 e.toNat).filter (fun i => i = 1)).card : ℤ) * max 0 (e - r) ≤ max 0 (e - r) := by
    have : (((Icc 1 e.toNat).filter (fun i => i = 1)).card : ℤ) ≤ 1 := by exact_mod_cast c1
    nlinarith
  have k2 : ((((Icc 1 e.toNat).filter (fun i => ¬ i = 1)).filter (fun i => i = 2)).card : ℤ) *
      max 0 (e + 1 - 2 * r) ≤ max 0 (e + 1 - 2 * r) := by
    have : ((((Icc 1 e.toNat).filter (fun i => ¬ i = 1)).filter (fun i => i = 2)).card : ℤ) ≤ 1 := by
      exact_mod_cast c2
    nlinarith
  have : max 0 (e - r) + max 0 (e + 1 - 2 * r) ≤ e := by
    simp only [max_def]; split_ifs <;> omega
  linarith

/-- The residue criterion's degree conditions in the proof of Theorem A (`j ≥ 5`). -/
theorem thmA_Bcond (hr : 2 ≤ r) {e d : ℤ} {j : ℕ} (he0 : 0 ≤ e) (he : e ≤ 3 * r - 2)
    (hd : 36 * r + 2 ≤ d) (hj : 5 ≤ j) :
    4 * castB r e ≤ ((j : ℤ) - 1) * e ∧ 2 * castB r e < d := by
  have hB := castB_le hr he0 he
  have hj' : (5 : ℤ) ≤ j := by exact_mod_cast hj
  constructor <;> nlinarith

/-- The Veronese branch of Lemma `lem:twobranches`: with `u = ⌊r/7⌋`, `R ≥ 3r − 1` and
`2R ≤ f₄ < 8r + u`, the quadratic excess `γ' = f₄ − 2R` satisfies `γ' ≤ R − 2`,
`R + γ' ≤ 5r + u`, `d ≥ 7(R + γ') + 2`, and the resulting degree `(5r + u)/2` is at most
`3r − 2`. -/
theorem thmA_veronese (hr : 4 ≤ r) {R f4 d : ℤ} (hR : 3 * r - 1 ≤ R) (hf4 : 2 * R ≤ f4)
    (hf4' : f4 < 8 * r + r / 7) (hd : 36 * r + 2 ≤ d) :
    f4 - 2 * R ≤ R - 2 ∧ R + (f4 - 2 * R) ≤ 5 * r + r / 7 ∧
      7 * (R + (f4 - 2 * R)) + 2 ≤ d ∧ (5 * r + r / 7) / 2 ≤ 3 * r - 2 := by
  have hu : r / 7 * 7 ≤ r := Int.ediv_mul_le r (by norm_num)
  have hu0 : 0 ≤ r / 7 := Int.ediv_nonneg (by omega) (by norm_num)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The first branch of Lemma `lem:twobranches`: `2r ≤ R ≤ 3r − 2` gives `d ≥ 7(R − r) + 2` and
a curve of degree `R − r ≤ 2r − 2`. -/
theorem thmA_firstBranch (hr : 4 ≤ r) {R d : ℤ} (hR : 2 * r ≤ R) (hR' : R ≤ 3 * r - 2)
    (hd : 36 * r + 2 ≤ d) : 7 * (R - r) + 2 ≤ d ∧ R - r ≤ 2 * r - 2 := by
  omega

/-- The final step of Theorem A: `e ≤ s ≤ r + α − 1 ≤ 2r − 1` and `d ≥ 3e + 2`, and for
`e ≤ 3r − 2` also `4e < d`. -/
theorem thmA_final (hr : 0 ≤ r) {e s α d : ℤ} (hes : e ≤ s) (hs : s ≤ r + α - 1) (hα : α ≤ r)
    (hd : 36 * r + 2 ≤ d) : e ≤ 2 * r - 1 ∧ 3 * e + 2 ≤ d := by
  omega

/-! ### Arithmetic of Theorem B -/

/-- `B = ⌊B_*⌋` with `B_* = 2γ + (2γ + 1)² / m`, `m = d − 2r − 1 − γ`. -/
def bFloor (γ m : ℤ) : ℤ := 2 * γ + (2 * γ + 1) ^ 2 / m

theorem bFloor_spec {γ m : ℤ} (hm : 0 < m) :
    (bFloor γ m - 2 * γ) * m ≤ (2 * γ + 1) ^ 2 ∧ 0 ≤ bFloor γ m - 2 * γ := by
  unfold bFloor
  simp only [add_sub_cancel_left]
  exact ⟨Int.ediv_mul_le _ hm.ne', Int.ediv_nonneg (sq_nonneg _) hm.le⟩

/-- `B < 6γ` once `d ≥ 2r + 2γ + 3`, i.e. `m ≥ γ + 2`. -/
theorem bFloor_lt {γ m : ℤ} (hγ : 1 ≤ γ) (hm : γ + 2 ≤ m) : bFloor γ m ≤ 6 * γ - 1 := by
  obtain ⟨h1, h0⟩ := bFloor_spec (γ := γ) (by omega : 0 < m)
  by_contra h
  push Not at h
  have : 4 * γ ≤ bFloor γ m - 2 * γ := by omega
  nlinarith

/-- The simplified condition of part (C): `r ≥ 24γ + 3` and `d − r ≥ 81γ + 10` imply
`r ≥ 4B + 3` and `d − r ≥ 12B + 10 + ⌈3B/2⌉`. -/
theorem ptsC_simplified {r d γ : ℤ} (hγ : 1 ≤ γ) (hd : 2 * r + 2 * γ + 3 ≤ d)
    (hr : 24 * γ + 3 ≤ r) (hdr : 81 * γ + 10 ≤ d - r) :
    4 * bFloor γ (d - 2 * r - 1 - γ) + 3 ≤ r ∧
      12 * bFloor γ (d - 2 * r - 1 - γ) + 10 + (3 * bFloor γ (d - 2 * r - 1 - γ) + 1) / 2 ≤
        d - r := by
  have hB := bFloor_lt hγ (by omega : γ + 2 ≤ d - 2 * r - 1 - γ)
  have h0 := (bFloor_spec (γ := γ) (by omega : 0 < d - 2 * r - 1 - γ)).2
  constructor <;> omega

/-- **Range (i) of Theorem B.** With `r ≥ 81α` and the excess bounds of Lemma `lem:gammabound`,
the hypotheses of the point theorem hold. -/
theorem thmB_range_i {r α d γ : ℤ} (hα : 1 ≤ α) (hr : 81 * α ≤ r) (hd : 2 * r + 2 * α + 1 ≤ d)
    (hγ0 : 1 ≤ γ) (hγ : γ ≤ 2 * α - 1) (hsmall : d ≤ 3 * r + α + 1 → γ ≤ α - 1) :
    2 * r + 2 * γ + 3 ≤ d ∧ 24 * γ + 3 ≤ r ∧ 81 * γ + 10 ≤ d - r := by
  by_cases h : d ≤ 3 * r + α + 1
  · have := hsmall h; omega
  · omega

/-- `γ = 0` in range (i) and (ii): Castelnuovo's lemma needs `d ≥ 2r + 3`. -/
theorem thmB_gamma_zero {r α d : ℤ} (hα : 1 ≤ α) (hd : 2 * r + 2 * α + 1 ≤ d) : 2 * r + 3 ≤ d := by
  omega

/-- **Range (ii) of Theorem B, large `d`:** part (A) of the point theorem applies. -/
theorem thmB_range_ii_A {r α d γ : ℤ} (hα : 1 ≤ α) (hr : 22 * α ≤ r) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 2 * α - 1) (hd : 4 * r + 3 * α + 1 ≤ d) :
    4 * γ < r ∧ 4 * r + 1 + (3 * γ + 1) / 2 ≤ d ∧ 2 * r + 2 * γ + 3 ≤ d := by
  omega

/-- **Range (ii) of Theorem B, `γ < α`:** part (C) applies. -/
theorem thmB_range_ii_small {r α d γ : ℤ} (hα : 1 ≤ α) (hr : 22 * α ≤ r)
    (hd : 2 * r + 11 * α ≤ d) (hγ0 : 1 ≤ γ) (hγ : γ ≤ α - 1) :
    2 * r + 2 * γ + 3 ≤ d ∧ 4 * bFloor γ (d - 2 * r - 1 - γ) + 3 ≤ r ∧
      12 * bFloor γ (d - 2 * r - 1 - γ) + 10 + (3 * bFloor γ (d - 2 * r - 1 - γ) + 1) / 2 ≤
        d - r := by
  set m := d - 2 * r - 1 - γ with hm
  have hm10 : 10 * α ≤ m := by omega
  obtain ⟨h1, h0⟩ := bFloor_spec (γ := γ) (by omega : 0 < m)
  set q := bFloor γ m - 2 * γ with hq
  have hq5 : 5 * q ≤ 2 * α := by
    by_contra h
    push Not at h
    have hsq : (2 * γ + 1) ^ 2 ≤ (2 * α - 1) ^ 2 := by nlinarith
    nlinarith
  refine ⟨by omega, by omega, by omega⟩

/-- **Range (ii) of Theorem B, `α ≤ γ`, `2γ < 3α`:** part (C) applies. -/
theorem thmB_range_ii_large {r α d γ : ℤ} (hα : 1 ≤ α) (hr : 22 * α ≤ r)
    (hγα : α ≤ γ) (hγ : 2 * γ < 3 * α) (hd : 3 * r + 2 * γ - α + 2 ≤ d) :
    2 * r + 2 * γ + 3 ≤ d ∧ 4 * bFloor γ (d - 2 * r - 1 - γ) + 3 ≤ r ∧
      12 * bFloor γ (d - 2 * r - 1 - γ) + 10 + (3 * bFloor γ (d - 2 * r - 1 - γ) + 1) / 2 ≤
        d - r := by
  set m := d - 2 * r - 1 - γ with hm
  have hm' : 21 * α + γ + 1 ≤ m := by omega
  obtain ⟨h1, h0⟩ := bFloor_spec (γ := γ) (by omega : 0 < m)
  set q := bFloor γ m - 2 * γ with hq
  have hq27 : 27 * q ≤ 11 * α + 8 := by
    by_contra h
    push Not at h
    -- `27 (2γ+1)² < (11α + 9)(21α + γ + 1)` on `2α + 1 ≤ 2γ + 1 ≤ 3α`
    have hconv : 0 ≤ (2 * γ - 2 * α) * (3 * α - 1 - 2 * γ) := by
      apply mul_nonneg <;> omega
    have hlt : 27 * (2 * γ + 1) ^ 2 < (11 * α + 9) * (21 * α + γ + 1) := by nlinarith
    have : (11 * α + 9) * (21 * α + γ + 1) ≤ 27 * q * m := by
      have : (11 * α + 9) * (21 * α + γ + 1) ≤ (11 * α + 9) * m :=
        mul_le_mul_of_nonneg_left hm' (by omega)
      nlinarith
    nlinarith
  refine ⟨by omega, by omega, by omega⟩

/-- **The degree of `D` in Theorem B.** If `e = r + β` with `α ≤ β ≤ 2α − 1` and `r ≥ 22α`,
then `2β ≤ r`, and below `je < d` the bound `h_D(j) ≥ je + 1 − β` gives `N − f_j ≤ w(β, je − d)`. -/
theorem thmB_degree_term {r β d e fj : ℤ} {j : ℕ} (he : e = r + β)
    (hf : (j : ℤ) * e - β ≤ fj) :
    (d - 1) - fj ≤ wTerm β ((j : ℤ) * e - d) := by
  have : β - 1 - ((j : ℤ) * e - d) ≤ wTerm β ((j : ℤ) * e - d) :=
    (le_max_left _ _).trans (le_max_right _ _)
  linarith

theorem thmB_degree_two {r α β : ℤ} (hα : 0 ≤ α) (hr : 22 * α ≤ r) (hβ : β ≤ 2 * α - 1) : 2 * β ≤ r := by
  omega

/-! ### Arithmetic of Theorem C -/

/-- `π_r ≥ 2d − 4r − 1` for `d ≥ 4r + 1`, from the first two weights at the last index. -/
theorem piLastOf_ge_two_terms {r d : ℤ} (hr : 1 ≤ r) (hd : 4 * r + 1 ≤ d) :
    2 * d - 4 * r - 1 ≤ piLastOf r d := by
  rw [piLastOf_eq_sum hr (by omega) (d.toNat + 1) (by omega)]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Icc 1 (d.toNat + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    omega
  have hnn : ∀ i ∈ Icc 1 (d.toNat + 1), i ∉ ({1, 2} : Finset ℕ) → 0 ≤ wLast r d i := by
    intro i hi hni
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hni
    exact (le_max_left _ _).trans (wLast_ge hr (by omega))
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  rw [Finset.sum_pair (by norm_num), wLast_one (by omega) (by omega)] at h
  have h2 := (le_max_right _ _).trans (wLast_ge (d := d) hr (j := 2) le_rfl)
  push_cast at h2
  linarith

/-- The inequalities `(eq:bounds)` for `α < r`: with `d = 2r + 2α + u`, `p = g − d + r` and
`θ = 2α + u − 2`. At `u = 1` the last index is used. -/
theorem eqBounds_lt {r α u g : ℤ} (hα : 1 ≤ α) (hαr : α < r) (hu : 1 ≤ u)
    (hg : piOf r α (2 * r + 2 * α + u) < g)
    (hg1 : u = 1 → piLastOf r (2 * r + 2 * α + u) < g) :
    α + u - 1 ≤ g - (2 * r + 2 * α + u) + r ∧ α + 1 ≤ g - (2 * r + 2 * α + u) + r ∧
      2 * α + u - 2 ≤ 2 * (g - (2 * r + 2 * α + u) + r) - 2 ∧
      (2 * α + u - 2) - (g - (2 * r + 2 * α + u) + r) ≤ α - 1 := by
  have h2 := piOf_ge_two_terms (r := r) (β := α) (d := 2 * r + 2 * α + u) (by omega) hαr (by omega)
  by_cases hu1 : u = 1
  · subst hu1
    have hl := hg1 rfl
    rw [piLastOf_eval (m := 1) (ε := 2 * α) (by omega) (by ring) (by omega) (by omega),
      piLastFormula_one, if_neg (by omega)] at hl
    have : (2 + 2 * α) / 2 = 1 + α := by omega
    rw [this] at hl
    refine ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega⟩

/-- The inequalities `(eq:bounds)` for `α = r`, where `d = 4r + u`. -/
theorem eqBounds_top {r u g : ℤ} (hr : 1 ≤ r) (hu : 1 ≤ u) (hg : piLastOf r (4 * r + u) < g) :
    r + u - 1 ≤ g - (4 * r + u) + r ∧ r + 1 ≤ g - (4 * r + u) + r ∧
      2 * r + u - 2 ≤ 2 * (g - (4 * r + u) + r) - 2 ∧
      (2 * r + u - 2) - (g - (4 * r + u) + r) ≤ r - 1 := by
  have := piLastOf_ge_two_terms (d := 4 * r + u) hr (by omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- A sum of nonnegative terms that vanish from the third on. -/
theorem sum_le_first_two (g : ℕ → ℤ) (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, 3 ≤ i → g i = 0) :
    ∀ K : ℕ, ∑ i ∈ Icc 1 K, g i ≤ g 1 + g 2
  | 0 => by simp; linarith [hg0 1, hg0 2]
  | K + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := sum_le_first_two g hg0 hg K
    rcases Nat.lt_or_ge K 2 with h | h
    · interval_cases K
      · simp; linarith [hg0 2]
      · simp
    · rw [hg (K + 1) (by omega)]; simpa using ih

/-- Castelnuovo's sum for the residual image in `ℙ^p` of degree at most `2p + θ`. -/
theorem resid_sum_eq {p θ : ℤ} (hp : 2 ≤ p) (hθ : 0 ≤ θ) (K : ℕ) (hK : 2 ≤ K) :
    ∑ j ∈ Icc 1 K, max 0 (2 * p + θ - 1 - (j : ℤ) * (p - 1)) =
      p + 2 * θ + 1 + ∑ i ∈ Icc 1 (K - 2), max 0 (θ + 1 - (i : ℤ) * (p - 1)) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_Icc_succ_top (show 1 ≤ 2 by norm_num),
      Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (show ¬ 1 ≤ 0 by norm_num),
      Finset.sum_empty]
    push_cast
    rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    ring
  | succ K ih =>
    rw [show K + 1 + 2 = K + 2 + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih (by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ K + 1 by omega)]
    push_cast
    have : 2 * p + θ - 1 - ((K : ℤ) + 2 + 1) * (p - 1) = θ + 1 - ((K : ℤ) + 1) * (p - 1) := by ring
    rw [this]
    ring

/-- **Theorem C(ii), numerical contradiction.** If `g = n + p + θ + 1` is bounded by Castelnuovo's
sum for the residual image, the bounds `(eq:bounds)` contradict the ranges of Theorem C(ii). -/
theorem thmC_ii_contra {n p θ α u g : ℤ} (hα : 1 ≤ α) (hu : 1 ≤ u) (hθ : θ = 2 * α + u - 2)
    (hp1 : α + u - 1 ≤ p) (hp2 : α + 1 ≤ p) (hgdef : g = n + p + θ + 1)
    (hn : (u = 1 ∧ 3 * α ≤ n) ∨ (u = 2 ∧ 3 * α + 3 ≤ n) ∨ (3 ≤ u ∧ 3 * α + u ≤ n))
    (K : ℕ) (hK : 2 ≤ K)
    (hcast : g ≤ ∑ j ∈ Icc 1 K, max 0 (2 * p + θ - 1 - (j : ℤ) * (p - 1))) : False := by
  rw [resid_sum_eq (by omega) (by omega) K hK] at hcast
  have h3 : ∀ i : ℕ, 3 ≤ i → max 0 (θ + 1 - (i : ℤ) * (p - 1)) = 0 := by
    intro i hi
    have hi' : (3 : ℤ) ≤ i := by exact_mod_cast hi
    have : 3 * (p - 1) ≤ (i : ℤ) * (p - 1) := by nlinarith
    apply max_eq_left
    rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hu3, -⟩ <;> omega
  have hS := sum_le_first_two (fun i => max 0 (θ + 1 - (i : ℤ) * (p - 1)))
    (fun i => le_max_left _ _) h3 (K - 2)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at hS
  rcases hn with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨hu3, hn⟩
  · have : max 0 (θ + 1 - 2 * (p - 1)) = 0 := max_eq_left (by omega)
    rw [this] at hS
    have : max 0 (θ + 1 - (p - 1)) ≤ α := max_le (by omega) (by omega)
    omega
  · have : max 0 (θ + 1 - 2 * (p - 1)) ≤ 1 := max_le (by omega) (by omega)
    have : max 0 (θ + 1 - (p - 1)) ≤ α + 1 := max_le (by omega) (by omega)
    omega
  · have : max 0 (θ + 1 - 2 * (p - 1)) = 0 := max_eq_left (by omega)
    rw [this] at hS
    have : max 0 (θ + 1 - (p - 1)) ≤ α + 1 := max_le (by omega) (by omega)
    omega

/-- **Theorem C(i), first row:** `3r − α + 1 < d < 6(3r + α)/5` and `γ ≤ α − 1`. -/
theorem thmC_i_row1 {r α d γ : ℤ} (hα : 1 ≤ α) (hr : 17 * α ≤ r) (hd : 3 * r - α + 1 < d)
    (hγ0 : 1 ≤ γ) (hγ : γ ≤ α - 1) :
    2 * r + 2 * γ + 3 ≤ d ∧ 4 * bFloor γ (d - 2 * r - 1 - γ) + 3 ≤ r ∧
      12 * bFloor γ (d - 2 * r - 1 - γ) + 10 + (3 * bFloor γ (d - 2 * r - 1 - γ) + 1) / 2 ≤
        d - r := by
  set m := d - 2 * r - 1 - γ with hm
  have hm15 : 15 * α ≤ m := by omega
  obtain ⟨h1, h0⟩ := bFloor_spec (γ := γ) (by omega : 0 < m)
  set q := bFloor γ m - 2 * γ with hq
  have hq15 : 15 * q ≤ 4 * α := by
    by_contra h
    push Not at h
    have hsq : (2 * γ + 1) ^ 2 ≤ (2 * α - 1) ^ 2 := by nlinarith
    nlinarith
  refine ⟨by omega, by omega, by omega⟩

/-- **Theorem C(i), second row:** `6(3r + α)/5 ≤ d` and `2γ < 3α`; here `B ≤ 147α/44 − 1`
and `12B + 10 + ⌈3B/2⌉ ≤ 3969α/88 − 3 < 227α/5 ≤ d − r`. -/
theorem thmC_i_row2 {r α d γ : ℤ} (hα : 1 ≤ α) (hr : 17 * α ≤ r) (hd : 6 * (3 * r + α) ≤ 5 * d)
    (hγ0 : 1 ≤ γ) (hγ : 2 * γ < 3 * α) :
    2 * r + 2 * γ + 3 ≤ d ∧ 4 * bFloor γ (d - 2 * r - 1 - γ) + 3 ≤ r ∧
      12 * bFloor γ (d - 2 * r - 1 - γ) + 10 + (3 * bFloor γ (d - 2 * r - 1 - γ) + 1) / 2 ≤
        d - r := by
  set m := d - 2 * r - 1 - γ with hm
  have hm' : 132 * α ≤ 5 * m := by omega
  obtain ⟨h1, h0⟩ := bFloor_spec (γ := γ) (by omega : 0 < m)
  set q := bFloor γ m - 2 * γ with hq
  have hq44 : 44 * q ≤ 15 * α := by
    by_contra h
    push Not at h
    have hsq : (2 * γ + 1) ^ 2 ≤ (3 * α) ^ 2 := by nlinarith
    nlinarith
  refine ⟨by omega, by omega, by omega⟩

/-! ### Arithmetic of Theorem `thm:twice` -/

/-- Nonnegative terms vanishing beyond `J₀`: the sum is bounded by the sum up to `J₀`. -/
theorem sum_le_prefix (g : ℕ → ℤ) (hg0 : ∀ i, 0 ≤ g i) {J₀ : ℕ} (hg : ∀ i, J₀ < i → g i = 0) :
    ∀ K : ℕ, ∑ i ∈ Icc 1 K, g i ≤ ∑ i ∈ Icc 1 J₀, g i
  | 0 => by simp; exact Finset.sum_nonneg fun i _ => hg0 i
  | K + 1 => by
    rcases Nat.lt_or_ge J₀ (K + 1) with h | h
    · rw [Finset.sum_Icc_succ_top (by omega), hg (K + 1) h]
      simpa using sum_le_prefix g hg0 hg K
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
        (fun i _ _ => hg0 i)

/-- Six descending terms of slope `P` and offset `c ≤ 3`, plus the tail. -/
theorem sum_six {P c : ℤ} (hP : 1 ≤ P) (hc : 1 ≤ c) (hc3 : c ≤ 3) (K : ℕ) :
    ∑ j ∈ Icc 1 K, max 0 (6 * P + c - (j : ℤ) * P) ≤ 15 * P + 6 * c + (c - 1) + max 0 (c - 2) := by
  refine (sum_le_prefix (fun j => max 0 (6 * P + c - (j : ℤ) * P)) (fun _ => le_max_left _ _)
    (J₀ := 9) (fun i hi => ?_) K).trans ?_
  · have : (10 : ℤ) ≤ i := by exact_mod_cast hi
    exact max_eq_left (by nlinarith)
  rw [sum_Icc_one_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  have e : ∀ x : ℤ, 0 ≤ x → max 0 x = x := fun x hx => max_eq_right hx
  rw [e _ (by nlinarith), e _ (by nlinarith), e _ (by nlinarith), e _ (by nlinarith),
    e _ (by nlinarith), e _ (by nlinarith)]
  have t7 : max 0 (6 * P + c - 7 * P) ≤ c - 1 := max_le (by omega) (by nlinarith)
  have t8 : max 0 (6 * P + c - 8 * P) ≤ max 0 (c - 2) :=
    max_le (le_max_left _ _) ((by nlinarith : 6 * P + c - 8 * P ≤ c - 2).trans (le_max_right _ _))
  have t9 : max 0 (6 * P + c - 9 * P) ≤ 0 := max_le le_rfl (by nlinarith)
  linarith

/-- Three descending terms of slope `P` and offset `c ∈ {0, 1}`. -/
theorem sum_three {P c : ℤ} (hP : 1 ≤ P) (hc : 0 ≤ c) (hc1 : c ≤ 1) (K : ℕ) :
    ∑ j ∈ Icc 1 K, max 0 (3 * P + c - (j : ℤ) * P) ≤ 3 * P + 3 * c := by
  refine (sum_le_prefix (fun j => max 0 (3 * P + c - (j : ℤ) * P)) (fun _ => le_max_left _ _)
    (J₀ := 3) (fun i hi => ?_) K).trans ?_
  · have : (4 : ℤ) ≤ i := by exact_mod_cast hi
    exact max_eq_left (by nlinarith)
  rw [sum_Icc_one_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  have e : ∀ x : ℤ, 0 ≤ x → max 0 x = x := fun x hx => max_eq_right hx
  rw [e _ (by nlinarith), e _ (by nlinarith), e _ (by nlinarith)]
  nlinarith

/-- **The genus window `(eq:Twindow)`.** Put `T = d − 3r − α` and `δ = g − d`. -/
theorem twice_window (hα : 1 ≤ α) (hαr : α < r) (hN : 2 * r + 2 * α ≤ N)
    (hd6 : 5 * (N + 1) < 6 * (3 * r + α)) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    (hf2 : 2 * r + α ≤ f 2) {g : ℤ} (hg : piOf r α (N + 1) < g) (J : ℕ) (hJ3 : 3 ≤ J)
    (hgen : g ≤ ∑ j ∈ range J, (N - f (j + 1))) :
    3 ≤ N + 1 - 3 * r - α ∧ 5 * (N + 1 - 3 * r - α) < 3 * r + α ∧
      (N + 1 - 3 * r - α) - 1 + (N + 1 - 3 * r - α) / 2 ≤ g - (N + 1) ∧
      g - (N + 1) ≤ 2 * (N + 1 - 3 * r - α) - 3 := by
  set T := N + 1 - 3 * r - α with hT
  -- lower bound: three weights of `π_α`
  have hlow : (N - r) + (N - 2 * r - α) + max 0 (T / 2) ≤ piOf r α (N + 1) := by
    rw [piOf_eq_sum_wA (by omega) hαr (by omega) (N.toNat + 3) (by omega)]
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range (N.toNat + 3) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]; omega
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun j : ℕ => wA r α N (j + 1)) (fun i _ _ => wA_nonneg r α N (i + 1))
    rw [Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)] at h
    have w1 := wA_ge_lin r α N 1
    have w2 := wA_ge_lin r α N 2
    have w3 : max 0 (T / 2) ≤ wA r α N 3 := by
      unfold wA wTerm
      apply max_le (le_max_left _ _)
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      push_cast; omega
    push_cast at w1 w2 h
    linarith
  -- upper bound: the deficits vanish from the fourth on
  have hf3 : min N (f 1 + f 2) ≤ f 3 := hsup 1 2 le_rfl (by norm_num)
  have hf4 : N ≤ f 4 := by
    have h : min N (f 2 + f 2) ≤ f 4 := hsup 2 2 (by norm_num) (by norm_num)
    simp only [min_def] at h; split_ifs at h <;> omega
  have hup : ∑ j ∈ range J, (N - f (j + 1)) ≤ (N - r) + (N - 2 * r - α) + max 0 (N - 3 * r - α) := by
    rw [← Finset.sum_range_add_sum_Ico _ hJ3]
    have hI : ∑ j ∈ Ico 3 J, (N - f (j + 1)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have := ge_N_of_ge (by omega) hf1 hsup (by norm_num : 1 ≤ 4) hf4 (j + 1) (by omega)
      omega
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    rw [hf1] at hf3 ⊢
    have : N - f 3 ≤ max 0 (N - 3 * r - α) := by
      simp only [min_def] at hf3; split_ifs at hf3 <;> omega
    linarith
  have hT0 : 3 ≤ T := by
    by_contra h
    push Not at h
    have : max 0 (N - 3 * r - α) ≤ max 0 (T / 2) + 1 := by omega
    omega
  refine ⟨hT0, by omega, ?_, ?_⟩
  · have : max 0 (T / 2) = T / 2 := max_eq_right (by omega)
    omega
  · have : max 0 (N - 3 * r - α) = N - 3 * r - α := max_eq_right (by omega)
    omega

/-- **Excluding a birational residual map** in Theorem `thm:twice`: Castelnuovo's bound for a
residual image of degree `2δ − 2` in `ℙ^{p'}`, `p' − 1 = P ≥ max(1, δ − T)`, forces `d ≤ 6T`. -/
theorem twice_birational {T δ P d : ℤ} (hT : 3 ≤ T) (hδ0 : T - 1 + T / 2 ≤ δ) (hδ1 : δ ≤ 2 * T - 3)
    (hP : 1 ≤ P) (hPδ : δ - T ≤ P) (K : ℕ)
    (hcast : d + δ ≤ ∑ j ∈ Icc 1 K, max 0 (2 * δ - 3 - (j : ℤ) * P)) : d ≤ 6 * T := by
  rcases eq_or_lt_of_le hT with hT3 | hT4
  · -- `T = 3`, `δ = 3`
    have hδ : δ = 3 := by omega
    subst hδ
    have h3 : ∀ i : ℕ, 3 ≤ i → max 0 (2 * 3 - 3 - (i : ℤ) * P) = 0 := by
      intro i hi
      have : (3 : ℤ) ≤ i := by exact_mod_cast hi
      exact max_eq_left (by nlinarith)
    have hS := sum_le_first_two _ (fun _ => le_max_left _ _) h3 K
    have a1 : max 0 (2 * 3 - 3 - ((1 : ℕ) : ℤ) * P) ≤ 2 := max_le (by norm_num) (by push_cast; omega)
    have a2 : max 0 (2 * 3 - 3 - ((2 : ℕ) : ℤ) * P) ≤ 1 := max_le (by norm_num) (by push_cast; omega)
    omega
  · -- `T ≥ 4`: compare with `δ₀ = T − 1 + ⌊T/2⌋` and `P₀ = δ₀ − T`
    set k := T / 2 with hk
    set δ₀ := T - 1 + k with hδ₀
    set P₀ := δ₀ - T with hP₀
    have hP₀1 : 1 ≤ P₀ := by omega
    have hterm : ∀ j ∈ Icc 1 K, max 0 (2 * δ - 3 - (j : ℤ) * P) ≤
        max 0 (2 * δ₀ - 3 - (j : ℤ) * P₀) + (if j = 1 then δ - δ₀ else 0) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj.1
      have hjP : (j : ℤ) * (δ - T) ≤ (j : ℤ) * P := mul_le_mul_of_nonneg_left hPδ (by omega)
      split_ifs with h1
      · subst h1
        push_cast
        apply max_le (by have := le_max_left 0 (2 * δ₀ - 3 - 1 * P₀); omega)
        have := le_max_right 0 (2 * δ₀ - 3 - 1 * P₀)
        nlinarith
      · have hj2 : (2 : ℤ) ≤ j := by omega
        apply max_le (by have := le_max_left 0 (2 * δ₀ - 3 - (j : ℤ) * P₀); omega)
        have := le_max_right 0 (2 * δ₀ - 3 - (j : ℤ) * P₀)
        have : (2 - (j : ℤ)) * δ ≤ (2 - (j : ℤ)) * δ₀ :=
          mul_le_mul_of_nonpos_left (by omega) (by omega)
        nlinarith
    rcases Nat.eq_zero_or_pos K with hK0 | hK
    · subst hK0
      simp at hcast
      omega
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Icc 1 K) 1 (fun _ => δ - δ₀)] at hsum
    have hmem : 1 ∈ Icc 1 K := by simp; omega
    simp only [hmem, ↓reduceIte] at hsum
    -- the sum at `δ₀`
    rcases Int.emod_two_eq_zero_or_one T with hpar | hpar
    · have hA : 2 * δ₀ - 3 = 6 * P₀ + 1 := by omega
      have h6 := sum_six (c := 1) hP₀1 le_rfl (by norm_num) K
      simp only [← hA] at h6
      have : max (0 : ℤ) (1 - 2) = 0 := by norm_num
      omega
    · have hA : 2 * δ₀ - 3 = 6 * P₀ + 3 := by omega
      have h6 := sum_six (c := 3) hP₀1 (by norm_num) le_rfl K
      simp only [← hA] at h6
      have : max (0 : ℤ) (3 - 2) = 1 := by norm_num
      omega

/-- **The genus of the ruling for `m = 2`:** `b_Y ≤ 3⌊T/2⌋`. -/
theorem twice_ruling_two {T δ P b : ℤ} (hT : 3 ≤ T) (hδ0 : T - 1 + T / 2 ≤ δ)
    (hδ1 : δ ≤ 2 * T - 3) (hP : 1 ≤ P) (hPδ : δ - T ≤ P) (K : ℕ)
    (hcast : b ≤ ∑ j ∈ Icc 1 K, max 0 (δ - 2 - (j : ℤ) * P)) : b ≤ 3 * (T / 2) := by
  rcases eq_or_lt_of_le hT with hT3 | hT4
  · have hδ : δ = 3 := by omega
    subst hδ
    have : ∑ j ∈ Icc 1 K, max 0 (3 - 2 - (j : ℤ) * P) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have : (1 : ℤ) ≤ j := by exact_mod_cast hj.1
      exact max_eq_left (by nlinarith)
    omega
  · set k := T / 2 with hk
    set δ₀ := T - 1 + k with hδ₀
    set P₀ := δ₀ - T with hP₀
    have hP₀1 : 1 ≤ P₀ := by omega
    have hterm : ∀ j ∈ Icc 1 K, max 0 (δ - 2 - (j : ℤ) * P) ≤ max 0 (δ₀ - 2 - (j : ℤ) * P₀) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj.1
      have hjP : (j : ℤ) * (δ - T) ≤ (j : ℤ) * P := mul_le_mul_of_nonneg_left hPδ (by omega)
      apply max_le (le_max_left _ _)
      have := le_max_right 0 (δ₀ - 2 - (j : ℤ) * P₀)
      have : (1 - (j : ℤ)) * δ ≤ (1 - (j : ℤ)) * δ₀ :=
        mul_le_mul_of_nonpos_left (by omega) (by omega)
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rcases Int.emod_two_eq_zero_or_one T with hpar | hpar
    · have hA : δ₀ - 2 = 3 * P₀ + 0 := by omega
      have h3 := sum_three (c := 0) hP₀1 le_rfl (by norm_num) K
      simp only [← hA] at h3
      omega
    · have hA : δ₀ - 2 = 3 * P₀ + 1 := by omega
      have h3 := sum_three (c := 1) hP₀1 (by norm_num) le_rfl K
      simp only [← hA] at h3
      omega

/-- **`m = 2`:** `s ≤ 2b_Y − δ − 1 ≤ 3T/2`, hence `s < 2r` and `2s < d`. -/
theorem twice_s_two {r α d T δ b s : ℤ} (hα : 1 ≤ α) (hαr : α < r) (hT : T = d - 3 * r - α)
    (hT3 : 3 ≤ T) (h5 : 5 * T < 3 * r + α) (hδ0 : T - 1 + T / 2 ≤ δ) (hb : b ≤ 3 * (T / 2))
    (hs : s ≤ 2 * b - δ - 1) : s < 2 * r ∧ 2 * s < d := by
  omega

/-- **`m = 3`:** `(eq:ruled)` with `3 b_Y ≤ 2δ − 2 − 3p'` and `p' ≥ δ − T + 1` gives `3s < d`. -/
theorem twice_s_three {r α d T δ g b p' s : ℤ} (hα : 1 ≤ α) (hαr : α < r) (hT : T = d - 3 * r - α)
    (hT3 : 3 ≤ T) (h5 : 5 * T < 3 * r + α) (hδ : δ = g - d) (hδ0 : T - 1 + T / 2 ≤ δ)
    (hp' : δ - T + 1 ≤ p') (hb : 3 * b ≤ 2 * δ - 2 - 3 * p')
    (hruled : 3 * 2 * s ≤ 2 * d * 2 - 2 * (g - 1) + 2 * 3 * (b - 1)) : s < 2 * r ∧ 2 * s < d := by
  omega

/-- **`m ≥ 4`:** `(eq:ruled)` gives `6s ≤ 2d + T`, hence `s < 2r` and `2s < d`. -/
theorem twice_s_four {r α d T δ g b p' s m : ℤ} (hα : 1 ≤ α) (hαr : α < r)
    (hT : T = d - 3 * r - α) (hT3 : 3 ≤ T) (h5 : 5 * T < 3 * r + α) (hδ : δ = g - d)
    (hδ0 : T - 1 + T / 2 ≤ δ) (hm : 4 ≤ m) (hp' : δ - T + 1 ≤ p')
    (hb : m * b ≤ 2 * δ - 2 - m * p')
    (hruled : m * (m - 1) * s ≤ 2 * d * (m - 1) - 2 * (g - 1) + 2 * m * (b - 1)) :
    s < 2 * r ∧ 2 * s < d := by
  have hδ3 : 3 * T - 3 ≤ 2 * δ := by omega
  have hpos : 0 < m * (m - 1) := by nlinarith
  have key : m * (m - 1) * (6 * s) ≤ m * (m - 1) * (2 * d + T) := by
    have e1 : 0 ≤ (m - 3) * (m - 4) * d := by
      apply mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e2 : 0 ≤ T * (m + 9) * (m - 4) := by
      apply mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e3 : 0 ≤ (m - 2) * (2 * δ - 3 * T + 3) := mul_nonneg (by omega) (by omega)
    have e4 : m * p' ≥ m * (δ - T + 1) := mul_le_mul_of_nonneg_left hp' (by omega)
    nlinarith
  have h6 : 6 * s ≤ 2 * d + T := le_of_mul_le_mul_left key hpos
  omega

/-- **Comparison with the required degree** in Theorem `thm:twice`: for a surface of degree
`e = r + β < 2r` with `2e < d`, an index `j` with `je ≥ d` has `j ≥ 3`, `e > 2β`, and
`je − 6(β − g₀) > 2g₀ − 2` for `0 ≤ g₀ ≤ β`. -/
theorem twice_compare {r β d g₀ : ℤ} {j : ℕ} (hβ : 0 ≤ β) (he : r + β < 2 * r)
    (hed : 2 * (r + β) < d) (hj : d ≤ (j : ℤ) * (r + β)) (hg0 : 0 ≤ g₀) (hg₀ : g₀ ≤ β) :
    3 ≤ j ∧ 2 * β < r + β ∧ 2 * g₀ - 2 < (j : ℤ) * (r + β) - 6 * (β - g₀) := by
  have hj3 : 3 ≤ j := by
    by_contra h
    push Not at h
    have : (j : ℤ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp h
    nlinarith
  refine ⟨hj3, by omega, ?_⟩
  have : (3 : ℤ) * (r + β) ≤ (j : ℤ) * (r + β) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj3) (by omega)
  omega

/-! ### Lemma `lem:completeC`: the shift `(eq:shift)` with its margin -/

theorem wTerm_mono {B B' t : ℤ} (h : B' ≤ B) : wTerm B' t ≤ wTerm B t := by
  unfold wTerm; omega

/-- **`(eq:shift)` below the last index**, with margin `b`:
`π_{α−b}(d, n+b) + b ≤ π_α(d, n)` for `1 ≤ b ≤ α < r` and `d > r + α`. -/
theorem shift_lt {r α b d : ℤ} (hb : 1 ≤ b) (hbα : b ≤ α) (hαr : α < r) (hd : r + α < d) :
    piOf (r + b) (α - b) d + b ≤ piOf r α d := by
  rw [piOf_eq_sum (by omega) (by omega) (by omega) d.toNat (by omega),
    piOf_eq_sum (by omega) hαr (by omega) d.toNat (by omega)]
  obtain ⟨J, hJ⟩ : ∃ J, d.toNat = J + 1 := ⟨d.toNat - 1, by omega⟩
  rw [hJ, Finset.sum_range_succ', Finset.sum_range_succ']
  have e : ∀ x : ℤ, x * (r + b + (α - b)) = x * (r + α) := fun x => by ring
  simp only [e]
  have hrest : ∑ j ∈ range J, wTerm (α - b) (((((j + 1 : ℕ) : ℤ) + 1) * (r + α) - d)) ≤
      ∑ j ∈ range J, wTerm α (((((j + 1 : ℕ) : ℤ) + 1) * (r + α) - d)) :=
    Finset.sum_le_sum fun j _ => wTerm_mono (by omega)
  have h0 : wTerm (α - b) (((((0 : ℕ) : ℤ) + 1) * (r + α) - d)) + b =
      wTerm α (((((0 : ℕ) : ℤ) + 1) * (r + α) - d)) := by
    push_cast
    rw [wTerm_neg (by omega) (by omega), wTerm_neg (by omega) (by omega)]
    ring
  linarith

/-- **`(eq:shift)` at the last index**, with margin `b`: `π_{r−b}(d, n+b) + b ≤ π_r(d, n)` for
`1 ≤ b ≤ r` and `d > 2r`. -/
theorem shift_top {r b d : ℤ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hbr : b ≤ r) (hd : 2 * r + 1 ≤ d) :
    piOf (r + b) (r - b) d + b ≤ piLastOf r d := by
  rw [piOf_eq_sum (by omega) (by omega) (by omega) (d.toNat + 1) (by omega),
    piLastOf_eq_sum hr hd (d.toNat + 1) (by omega), sum_Icc_one_eq]
  obtain ⟨J, hJ⟩ : ∃ J, d.toNat + 1 = J + 1 := ⟨d.toNat, rfl⟩
  rw [hJ, Finset.sum_range_succ', Finset.sum_range_succ']
  have e : ∀ x : ℤ, x * (r + b + (r - b)) = 2 * r * x := fun x => by ring
  simp only [e]
  have hrest : ∑ j ∈ range J, wTerm (r - b) (2 * r * (((j + 1 : ℕ) : ℤ) + 1) - d) ≤
      ∑ j ∈ range J, wLast r d (j + 1 + 1) := by
    apply Finset.sum_le_sum
    intro j _
    unfold wLast
    have hj : j + 1 + 1 ≠ 1 := by omega
    simp only [hj, ite_false, sub_zero]
    push_cast
    generalize 2 * r * ((j : ℤ) + 1 + 1) - d = t
    unfold wTerm
    split_ifs <;> omega
  have h0 : wTerm (r - b) (2 * r * (((0 : ℕ) : ℤ) + 1) - d) + b = wLast r d (0 + 1) := by
    rw [zero_add, wLast_one (by omega) hd]
    push_cast
    rw [wTerm_neg (by omega) (by omega)]
    ring
  linarith

/-- `π_α(d, n)` at either kind of index. -/
theorem shift_any {r α b d : ℤ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hbα : b ≤ α) (hαr : α ≤ r)
    (hd : 2 * r + 1 ≤ d) (hd' : r + α < d) : piOf (r + b) (α - b) d + b ≤ piAt r α d := by
  unfold piAt
  split_ifs with h
  · subst h; exact shift_top hr hb hbα hd
  · exact shift_lt hb hbα (lt_of_le_of_ne hαr h) hd'

/-- **Lemma `lem:completeC`, numerical part.** Re-embedding by `b` more sections, `0 < b < α`,
the enlarged curve passes the whole simultaneous test in `ℙ^{r+b}`. -/
theorem completeC_test {r α b d g : ℤ} (hr : 2 ≤ r) (hb : 1 ≤ b) (hbα : b < α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) (hg : piAt r α d < g) :
    ∀ β, α - b ≤ β → β ≤ r + b → piAt (r + b) β d < g := by
  have hs := shift_any (d := d) (by omega) hb hbα.le hαr (by omega) (by omega)
  intro β h1 h2
  obtain ⟨hcmp, -⟩ := thresholds_compare (r := r + b) (α := α - b) (d := d) (by omega)
    (by omega) (by omega) (by omega)
  have hβ := hcmp β h1 h2
  have hα' : piAt (r + b) (α - b) d = piOf (r + b) (α - b) d := by
    simp [piAt]; omega
  have hδ : thrDelta (r + b) (α - b) d ≤ 1 := by
    unfold thrDelta
    split_ifs with h3 h4
    · exact le_rfl
    · omega
    · norm_num
  omega

/-- **Lemma `lem:completeC`, the case `b ≥ α`:** `π_0(d, n+α) ≤ π_α(d, n)`. -/
theorem completeC_full {r α d : ℤ} (hr : 1 ≤ r) (hα : 1 ≤ α) (hαr : α ≤ r)
    (hd : 2 * r + 2 * α + 1 ≤ d) : piOf (r + α) 0 d ≤ piAt r α d := by
  have := shift_any (d := d) hr hα le_rfl hαr (by omega) (by omega)
  simp only [sub_self] at this
  omega

/-! ### Lemma `lem:firstdrop`, the last index `α = r` -/

/-- Growth before the first drop at the last index: `f i ≥ 2ri − r − 1` for `2 ≤ i < j`. -/
theorem growth_top (hf1 : f 1 = r) {j : ℕ} (h2 : 2 * r - 1 ≤ f 2 - f 1)
    (hbefore : ∀ i, 3 ≤ i → i < j → 2 * r ≤ f i - f (i - 1)) :
    ∀ i, 2 ≤ i → i < j → 2 * r * (i : ℤ) - r - 1 ≤ f i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; push_cast; rw [hf1] at h2; linarith
  | succ i hi ih =>
    intro hij
    have := ih (by omega)
    have hb := hbefore (i + 1) (by omega) hij
    simp only [Nat.add_sub_cancel] at hb
    push_cast
    linarith

/-- **First drop at the last index** (Lemma `lem:firstdrop`, `α = r`). The threshold is `2r − 1`
at `j = 2` and `2r` for `j ≥ 3`. If the defects exceed `π_r`, then `r ≤ s`, `v_j ≥ s − r + 2`,
`d ≥ j(s+1) + 1`, and for `s = 2r − 1` also `j ≥ 3`, `f_{j−1} ≥ 3r − 1` and `v_j ≥ r + 2`. -/
theorem firstDrop_top (hr : 2 ≤ r) (hN : 4 * r ≤ N) (hf1 : f 1 = r)
    (hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N)
    {j : ℕ} (hj : 2 ≤ j) (h2 : 2 < j → 2 * r - 1 ≤ f 2 - f 1)
    (hbefore : ∀ i, 3 ≤ i → i < j → 2 * r ≤ f i - f (i - 1))
    (hdrop : f j - f (j - 1) < if j = 2 then 2 * r - 1 else 2 * r) (J : ℕ) (hJ : N + 2 ≤ J)
    (hgen : piLastOf r (N + 1) < ∑ i ∈ Icc 1 J, (N - f i)) :
    r ≤ f j - f (j - 1) ∧ f j - f (j - 1) - r + 2 ≤ N - f j ∧
      (j : ℤ) * (f j - f (j - 1) + 1) + 1 ≤ N + 1 ∧
      (f j - f (j - 1) = 2 * r - 1 → 3 ≤ j ∧ 3 * r - 1 ≤ f (j - 1) ∧ r + 2 ≤ N - f j) := by
  set s := f j - f (j - 1) with hsdef
  have hstep : min N (f (j - 1) + f 1) ≤ f j := by
    have := hsup (j - 1) 1 (by omega) le_rfl
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  rw [hf1] at hstep
  rcases eq_or_lt_of_le hj with hj2 | hj3
  · -- `j = 2`
    subst hj2
    simp only [↓reduceIte] at hdrop
    have hf2 : min N (f 1 + f 1) ≤ f 2 := hsup 1 1 le_rfl le_rfl
    rw [hf1] at hf2
    have hle2 := hle 2
    simp only [show (2 : ℕ) - 1 = 1 by rfl, hf1] at hsdef hdrop ⊢
    have : 2 * r ≤ f 2 := by simp only [min_def] at hf2; split_ifs at hf2 <;> omega
    refine ⟨by omega, by omega, by push_cast; omega, fun h => by omega⟩
  -- `j ≥ 3`
  have hj3' : j ≠ 2 := by omega
  simp only [hj3', ↓reduceIte] at hdrop
  have hgrow := growth_top hf1 (h2 hj3) hbefore
  have hg1 := hgrow (j - 1) (by omega) (by omega)
  have hjc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
  rw [hjc] at hg1
  set z := 2 * r * (j : ℤ) - (N + 1) with hz
  have hv3 : N - f j ≤ 3 * r - s - z := by
    have : f j = f (j - 1) + s := by omega
    nlinarith
  -- a small deficit at `j` is impossible
  have key : ¬ (N - f j ≤ 0 ∨ N - f j ≤ s - r + 1 ∨ (s = 2 * r - 1 ∧ N - f j = r + 1)) := by
    intro hsmall
    have hvr : N - f j ≤ r + 1 := by rcases hsmall with h | h | h <;> omega
    have hj1 : N - 1 ≤ f (j + 1) := by
      have := hsup j 1 (by omega) le_rfl
      rw [hf1] at this
      simp only [min_def] at this; split_ifs at this <;> omega
    have hj2' : N ≤ f (j + 2) := by
      have := hsup (j + 1) 1 (by omega) le_rfl
      rw [hf1] at this
      simp only [min_def] at this; split_ifs at this <;> omega
    rw [piLastOf_eq_sum (by omega) (by omega) J (by omega)] at hgen
    have hall : ∀ i ∈ Icc 1 J, N - f i ≤ wLast r (N + 1) i := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rcases lt_trichotomy i j with h | h | h
      · rcases eq_or_lt_of_le hi.1 with h1 | h1
        · subst h1; rw [wLast_one (by omega) (by omega), hf1]; omega
        · have hg := hgrow i (by omega) h
          have hw := (le_max_right _ _).trans
            (wLast_ge (r := r) (d := N + 1) (by omega) (j := i) (by omega))
          linarith
      · subst h
        unfold wLast
        have hne : i ≠ 1 := by omega
        simp only [hne, ite_false, sub_zero]
        rw [← hz]
        unfold wTerm
        rcases hsmall with h0 | h1 | ⟨h2', h3'⟩
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
      · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with h1 | h1
        · subst h1
          unfold wLast
          have hne : j + 1 ≠ 1 := by omega
          simp only [hne, ite_false]
          have hz' : 2 * r * ((j + 1 : ℕ) : ℤ) = 2 * r * (j : ℤ) + 2 * r := by push_cast; ring
          unfold wTerm
          by_cases hvr' : N - f j ≤ r
          · have : N ≤ f (j + 1) := by
              have := hsup j 1 (by omega) le_rfl
              rw [hf1] at this
              simp only [min_def] at this; split_ifs at this <;> omega
            have := hle (j + 1)
            split_ifs <;> omega
          · have hcase : s = 2 * r - 1 ∧ N - f j = r + 1 := by
              rcases hsmall with h | h | h <;> omega
            have := hle (j + 1)
            split_ifs <;> omega
        · have := ge_N_of_ge (by omega) hf1 hsup (by omega : 1 ≤ j + 2) hj2' i (by omega)
          have := hle i
          have := (le_max_left _ _).trans
            (wLast_ge (r := r) (d := N + 1) (by omega) (j := i) (by omega))
          omega
    have := Finset.sum_le_sum hall
    linarith
  have hrs : r ≤ s := by
    by_contra hcon
    push Not at hcon
    apply key
    left
    simp only [min_def] at hstep; split_ifs at hstep <;> omega
  have hv : s - r + 2 ≤ N - f j := by
    by_contra hcon
    push Not at hcon
    exact key (Or.inr (Or.inl (by omega)))
  have htop : s = 2 * r - 1 → 3 ≤ j ∧ 3 * r - 1 ≤ f (j - 1) ∧ r + 2 ≤ N - f j := by
    intro hs
    refine ⟨hj3, ?_, ?_⟩
    · have : (3 : ℤ) ≤ j := by exact_mod_cast hj3
      nlinarith
    · by_contra hcon
      push Not at hcon
      exact key (Or.inr (Or.inr ⟨hs, by omega⟩))
  refine ⟨hrs, hv, ?_, htop⟩
  have hj' : (3 : ℤ) ≤ j := by exact_mod_cast hj3
  rcases eq_or_lt_of_le (show s ≤ 2 * r - 1 by omega) with hs | hs
  · have := (htop hs).2.2
    nlinarith
  · nlinarith

/-! ### Small inequalities in the geometric steps -/

/-- Lemma `lem:secondseries`, last step: `min(e, r + m − 1) ≥ s + 1`. -/
theorem secondSeries_count {r s b m e : ℤ} (hs : s ≤ 2 * r - 1) (hb : s - r + 2 ≤ b)
    (hb' : s = 2 * r - 1 → r + 2 ≤ b) (he : s < e) (hm : min b r ≤ m)
    (hm' : r + 2 ≤ b → r + 1 ≤ m) : s + 1 ≤ min e (r + m - 1) := by
  simp only [min_def] at hm ⊢; split_ifs at hm ⊢ <;> omega

/-- Proposition `prop:residue`, set-up: with `c = B − p`, `a = ⌊j/2⌋`, `4B ≤ (j − 1)e` and
`0 ≤ p ≤ B`, one has `ae ≥ 2B`, `h⁰(ℰ) ≥ ae + 1 − p − 2c ≥ p + 1`, `je − 4c > 2p − 2` and
`(j − 1)e − 4c ≥ 4p`. -/
theorem residue_setup {j : ℕ} {e B p : ℤ} (hj : 3 ≤ j) (he : 0 ≤ e) (hp : 0 ≤ p) (hpB : p ≤ B)
    (hB : 4 * B ≤ ((j : ℤ) - 1) * e) :
    2 * B ≤ ((j / 2 : ℕ) : ℤ) * e ∧ p + 1 ≤ ((j / 2 : ℕ) : ℤ) * e + 1 - p - 2 * (B - p) ∧
      2 * p - 2 < (j : ℤ) * e - 4 * (B - p) ∧ 4 * p ≤ ((j : ℤ) - 1) * e - 4 * (B - p) := by
  have ha : (j : ℤ) - 1 ≤ 2 * ((j / 2 : ℕ) : ℤ) := by
    have := Nat.div_add_mod j 2
    have := Nat.mod_lt j (show 0 < 2 by norm_num)
    omega
  have h1 : ((j : ℤ) - 1) * e ≤ 2 * ((j / 2 : ℕ) : ℤ) * e := mul_le_mul_of_nonneg_right ha he
  refine ⟨by linarith, by linarith, by nlinarith, by linarith⟩

/-- Lemma `lem:composite`: `κ e ≤ 4p − 2` with `e ≥ p ≥ 1` and `κ ≥ 2` gives `κ ∈ {2, 3}` and
`e ≤ 2p − 1`; and `3b₀ ≤ α − 1` gives `n − 1 + 2b₀ ≤ n + α − 2`. -/
theorem composite_count {κ e p b₀ n α : ℤ} (hκ : 2 ≤ κ) (hep : p ≤ e) (hp : 1 ≤ p)
    (hκe : κ * e ≤ 4 * p - 2) (hb0 : 0 ≤ b₀) (hb : 3 * b₀ ≤ α - 1) :
    κ ≤ 3 ∧ e ≤ 2 * p - 1 ∧ n - 1 + 2 * b₀ ≤ n + α - 2 := by
  refine ⟨?_, by nlinarith, by omega⟩
  by_contra h
  push Not at h
  nlinarith

end Castelnuovo.LargeNum
