import Mathlib

/-!
# Lemma `ver`: the numerical part

Source: `linear_ranges.tex`, Section 8 ("Large degree"), Lemma `ver`.

Setting: `f j = h_Γ(j) − 1` for the generic hyperplane section, `N = d − 1`, with (genineq)
`f 0 = 0`, `f 1 = r`, `f (i + j) ≥ min(N, f i + f j)`, `f j ≤ N` and
`p_a ≤ ∑_{j ≥ 1} (N − f j)`. In the range `N ≥ 92 r` one has (lowpi) `π_α ≥ N² / (4r)`, so a
curve with `p_a > π_α` has `4 r p_a > N²`. This file proves the three numerical claims of the
proof of Lemma `ver` under `4 r g > N²` with `g ≤ ∑_{j=1}^{J} (N − f j)`:

* `f i < 3 i r` for `i = 1, 2, 4, 8`;
* `f i ≤ N / 11` for `i = 1, 2, 4`, and `f 8 ≤ 8N / 35`;
* not all of `f 2 ≥ 5 f 1 / 2`, `f 4 ≥ 5 f 2 / 2`, `f 8 ≥ 5 f 4 / 2`, `f 16 ≥ 9 f 8 / 4` hold
  (the binary-digit estimate with `Q = 1125/32`).
-/

namespace Castelnuovo

open Finset

/-! ### Two summation tools -/

/-- `∑_{u ≥ 0} (z − uQ)₊ ≤ z² / (2Q) + z / 2 + Q / 8` for `z ≥ 0`. -/
theorem sum_max_sub_le {Q : ℝ} (hQ : 0 < Q) :
    ∀ (M : ℕ) (z : ℝ), 0 ≤ z →
      ∑ u ∈ range M, max 0 (z - u * Q) ≤ z ^ 2 / (2 * Q) + z / 2 + Q / 8 := by
  intro M
  induction M with
  | zero =>
    intro z hz
    simp only [range_zero, sum_empty]
    positivity
  | succ M ih =>
    intro z hz
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_succ]
    rw [max_eq_right hz]
    have key : ∀ u : ℕ, z - ((u : ℝ) + 1) * Q = (z - Q) - u * Q := by intro u; ring
    simp only [key]
    rcases le_or_gt Q z with hzQ | hzQ
    · have := ih (z - Q) (by linarith)
      have e : (z - Q) ^ 2 / (2 * Q) + (z - Q) / 2 + Q / 8 + z =
          z ^ 2 / (2 * Q) + z / 2 + Q / 8 := by
        field_simp; ring
      linarith
    · have h0 : ∑ u ∈ range M, max 0 (z - Q - u * Q) = 0 := by
        apply sum_eq_zero
        intro u _
        apply max_eq_left
        have : (0 : ℝ) ≤ u * Q := by positivity
        linarith
      rw [h0, zero_add]
      have h1 : 0 ≤ (z - Q / 2) ^ 2 / (2 * Q) := by positivity
      have e : (z - Q / 2) ^ 2 / (2 * Q) = z ^ 2 / (2 * Q) - z / 2 + Q / 8 := by
        field_simp; ring
      linarith

/-- Splitting `range (i M)` by residues mod `i`. -/
theorem sum_range_mul_eq (h : ℕ → ℝ) (i M : ℕ) :
    ∑ j ∈ range (i * M), h j = ∑ t ∈ range i, ∑ u ∈ range M, h (i * u + t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]

/-- Superadditivity with a cap extends to finite sums. -/
theorem min_sum_le (f : ℕ → ℕ) (N : ℕ) (hsup : ∀ i j, min N (f i + f j) ≤ f (i + j)) :
    ∀ l : List ℕ, min N (l.map f).sum ≤ f l.sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := hsup a l.sum
    have : min N (f a + (l.map f).sum) ≤ min N (f a + f l.sum) := by
      rcases le_total (l.map f).sum N with hS | hS
      · rw [min_eq_right hS] at ih
        exact min_le_min_left _ (by omega)
      · rw [min_eq_left hS] at ih
        rw [min_eq_left (by omega : N ≤ f a + f l.sum)]
        exact min_le_left _ _
    exact this.trans h

/-- `∑_{j=1}^{J} (N − f j) ≤ ∑_{j < iM} (N − f j) − N` once `iM > J`. -/
theorem sum_Icc_le_sum_range (f : ℕ → ℕ) (N : ℕ) (hle : ∀ j, f j ≤ N) (h0 : f 0 = 0)
    (J n : ℕ) (hn : J < n) :
    ∑ j ∈ Icc 1 J, ((N : ℝ) - f j) ≤ ∑ j ∈ range n, ((N : ℝ) - f j) - N := by
  have hnn : ∀ j, 0 ≤ (N : ℝ) - f j := fun j => by
    have := hle j; rw [sub_nonneg]; exact_mod_cast this
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n), h0]
  simp only [Nat.cast_zero, sub_zero, zero_add, add_sub_cancel_left]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [mem_Icc] at hj; simp only [mem_Ico]; omega
  · intro j _ _; exact hnn j

/-- Grouping by residues: if every `f (i u + t)` is at least `min(N, φ t u)` then
`∑_{j=1}^{J} (N − f j) ≤ ∑_{t < i} ∑_{u < M} (N − φ t u)₊ − N`. -/
theorem sum_le_of_lower (f : ℕ → ℕ) (N : ℕ) (hle : ∀ j, f j ≤ N) (h0 : f 0 = 0)
    (i M J : ℕ) (hJ : J < i * M) (φ : ℕ → ℕ → ℝ)
    (hφ : ∀ t < i, ∀ u, min (N : ℝ) (φ t u) ≤ f (i * u + t)) :
    ∑ j ∈ Icc 1 J, ((N : ℝ) - f j) ≤
      ∑ t ∈ range i, ∑ u ∈ range M, max 0 ((N : ℝ) - φ t u) - N := by
  refine (sum_Icc_le_sum_range f N hle h0 J (i * M) hJ).trans ?_
  rw [sum_range_mul_eq]
  gcongr with t ht u _
  have := hφ t (mem_range.1 ht) u
  rcases le_total (N : ℝ) (φ t u) with h | h
  · rw [min_eq_left h] at this; exact le_max_of_le_left (by linarith)
  · rw [min_eq_right h] at this; exact le_max_of_le_right (by linarith)

/-- Lower bound along a residue class: `f (i u + t) ≥ min(N, u f i)`. -/
theorem lower_mul (f : ℕ → ℕ) (N : ℕ) (hsup : ∀ i j, min N (f i + f j) ≤ f (i + j))
    (i u t : ℕ) : min (N : ℝ) (u * f i) ≤ f (i * u + t) := by
  have h := min_sum_le f N hsup (List.replicate u i ++ [t])
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    smul_eq_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have h' : min N (u * f i) ≤ f (u * i + t) :=
    (min_le_min_left _ (Nat.le_add_right _ _)).trans h
  rw [mul_comm u i] at h'
  exact_mod_cast h'

/-! ### The three claims -/

section Claims

variable (f : ℕ → ℕ) (N r : ℕ) (hr : 0 < r) (hN : 92 * r ≤ N)
  (hsup : ∀ i j, min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N) (h0 : f 0 = 0)
  (J : ℕ)

include hr hN hsup hle h0 in
/-- **Claim 1.** If `f i ≥ 3 i r` for some `1 ≤ i ≤ 8`, then
`4 r ∑_{j=1}^{J} (N − f j) ≤ N²`. -/
theorem ver_claim_three (i : ℕ) (hi1 : 1 ≤ i) (hi8 : i ≤ 8) (hfi : 3 * i * r ≤ f i) :
    4 * r * ∑ j ∈ Icc 1 J, ((N : ℝ) - f j) ≤ (N : ℝ) ^ 2 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hNR : (92 : ℝ) * r ≤ N := by exact_mod_cast hN
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hi8R : (i : ℝ) ≤ 8 := by exact_mod_cast hi8
  have hfiR : (3 : ℝ) * i * r ≤ f i := by exact_mod_cast hfi
  set Q : ℝ := 3 * i * r with hQ
  have hQ0 : 0 < Q := by positivity
  have hs := sum_le_of_lower f N hle h0 i (J + 1) J (by nlinarith) (fun _ u => u * f i)
    (fun t _ u => lower_mul f N hsup i u t)
  have hterm : ∀ u : ℕ, max 0 ((N : ℝ) - u * f i) ≤ max 0 ((N : ℝ) - u * Q) := by
    intro u
    apply max_le_max le_rfl
    have : (u : ℝ) * Q ≤ u * f i := mul_le_mul_of_nonneg_left hfiR (Nat.cast_nonneg u)
    linarith
  have hinner : ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - u * f i) ≤
      (N : ℝ) ^ 2 / (2 * Q) + N / 2 + Q / 8 :=
    (sum_le_sum fun u _ => hterm u).trans (sum_max_sub_le hQ0 _ _ (Nat.cast_nonneg N))
  have hsum : ∑ t ∈ range i, ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - u * f i) ≤
      i * ((N : ℝ) ^ 2 / (2 * Q) + N / 2 + Q / 8) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg i)
  -- `i (N²/(2Q) + N/2 + Q/8) − N ≤ N² / (4r)` for `N ≥ 92 r`, `i ≤ 8`.
  have hfinal : 4 * r * ((i : ℝ) * ((N : ℝ) ^ 2 / (2 * Q) + N / 2 + Q / 8) - N) ≤
      (N : ℝ) ^ 2 := by
    rw [hQ]
    have e : 4 * (r : ℝ) * ((i : ℝ) * ((N : ℝ) ^ 2 / (2 * (3 * i * r)) + N / 2 +
        3 * i * r / 8) - N) = 2 / 3 * (N : ℝ) ^ 2 + 2 * i * r * N + 3 / 2 * i ^ 2 * r ^ 2 -
        4 * r * N := by
      field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hi8R hrR.le, mul_nonneg hrR.le (Nat.cast_nonneg N)]
  calc 4 * r * ∑ j ∈ Icc 1 J, ((N : ℝ) - f j)
      ≤ 4 * r * (∑ t ∈ range i, ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - u * f i) - N) := by
        gcongr
    _ ≤ 4 * r * ((i : ℝ) * ((N : ℝ) ^ 2 / (2 * Q) + N / 2 + Q / 8) - N) := by gcongr
    _ ≤ (N : ℝ) ^ 2 := hfinal

/-- Truncated sums `∑_{u<M} (1 − u c)₊` stop at the first `K` with `K c ≥ 1`. -/
theorem sum_max_one_sub_le (c : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 ≤ K * c) (M : ℕ) :
    ∑ u ∈ range M, max 0 (1 - u * c) ≤ ∑ u ∈ range K, max 0 (1 - u * c) := by
  have hz : ∀ u, K ≤ u → max 0 (1 - (u : ℝ) * c) = 0 := by
    intro u hu
    apply max_eq_left
    have : (K : ℝ) ≤ u := by exact_mod_cast hu
    nlinarith
  calc ∑ u ∈ range M, max 0 (1 - u * c)
      = ∑ u ∈ range M ∩ range K, max 0 (1 - u * c) := by
        refine (sum_subset inter_subset_left fun u hu hnot => ?_).symm
        apply hz
        by_contra h
        exact hnot (mem_inter.2 ⟨hu, mem_range.2 (by omega)⟩)
    _ ≤ ∑ u ∈ range K, max 0 (1 - u * c) :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => le_max_left _ _

include hr hN hsup hle h0 in
/-- **Claim 2.** If `f i ≥ c N` with `∑_{u ≥ 0} (1 − u c)₊ ≤ S`, then
`∑_{j=1}^{J} (N − f j) ≤ (i S − 1) N`. Used with `c = 1/11` (`S = 6`, `i ≤ 4`) and
`c = 8/35` (`S = 19/7`, `i = 8`); in both cases `(i S − 1) N ≤ N² / (4r)`. -/
theorem ver_claim_frac (i : ℕ) (c S : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 ≤ K * c)
    (hS : ∑ u ∈ range K, max 0 (1 - u * c) ≤ S) (hfi : c * N ≤ f i) (hi : 1 ≤ i) :
    ∑ j ∈ Icc 1 J, ((N : ℝ) - f j) ≤ (i * S - 1) * N := by
  have hs := sum_le_of_lower f N hle h0 i (J + 1) J (by nlinarith) (fun _ u => u * f i)
    (fun t _ u => lower_mul f N hsup i u t)
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hterm : ∀ u : ℕ, max 0 ((N : ℝ) - u * f i) ≤ N * max 0 (1 - u * c) := by
    intro u
    rw [mul_max_of_nonneg _ _ hNn, mul_zero]
    apply max_le_max le_rfl
    have : (u : ℝ) * (c * N) ≤ u * f i := mul_le_mul_of_nonneg_left hfi (Nat.cast_nonneg u)
    nlinarith
  have hinner : ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - u * f i) ≤ N * S := by
    calc ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - u * f i)
        ≤ ∑ u ∈ range (J + 1), N * max 0 (1 - u * c) := sum_le_sum fun u _ => hterm u
      _ = N * ∑ u ∈ range (J + 1), max 0 (1 - u * c) := by rw [mul_sum]
      _ ≤ N * S := mul_le_mul_of_nonneg_left
          ((sum_max_one_sub_le c hc K hK _).trans hS) hNn
  have hsum : ∑ t ∈ range i, ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - u * f i) ≤ i * (N * S) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg i)
  nlinarith

/-- `∑_{u ≥ 0} (1 − u/11)₊ = 6`. -/
theorem sum_eleven : ∑ u ∈ range 11, max 0 (1 - (u : ℝ) * (1 / 11)) ≤ 6 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- `∑_{u ≥ 0} (1 − 8u/35)₊ = 19/7`. -/
theorem sum_thirtyfive : ∑ u ∈ range 5, max 0 (1 - (u : ℝ) * (8 / 35)) ≤ 19 / 7 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- The binary-digit weight `B_t = ∑ b_k (5/2)^k` for `t = ∑_{k<4} b_k 2^k`. -/
noncomputable def binWeight (t : ℕ) : ℝ :=
  ((t % 2 : ℕ) : ℝ) + ((t / 2 % 2 : ℕ) : ℝ) * (5 / 2) + ((t / 4 % 2 : ℕ) : ℝ) * (25 / 4) +
    ((t / 8 % 2 : ℕ) : ℝ) * (125 / 8)

theorem binWeight_le (t : ℕ) : binWeight t ≤ 203 / 8 := by
  unfold binWeight
  have h1 : ((t % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have h2 : ((t / 2 % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have h4 : ((t / 4 % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have h8 : ((t / 8 % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  linarith

include hr hN hsup hle h0 in
/-- **Claim 3 (`Q = 1125/32`).** If `f 1 ≥ r`, `2 f 2 ≥ 5 f 1`, `2 f 4 ≥ 5 f 2`,
`2 f 8 ≥ 5 f 4` and `4 f 16 ≥ 9 f 8`, then `4 r ∑_{j=1}^{J} (N − f j) < N²`. -/
theorem ver_claim_binary (h1 : r ≤ f 1) (h2 : 5 * f 1 ≤ 2 * f 2) (h4 : 5 * f 2 ≤ 2 * f 4)
    (h8 : 5 * f 4 ≤ 2 * f 8) (h16 : 9 * f 8 ≤ 4 * f 16) :
    4 * r * ∑ j ∈ Icc 1 J, ((N : ℝ) - f j) < (N : ℝ) ^ 2 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hNR : (92 : ℝ) * r ≤ N := by exact_mod_cast hN
  set Q : ℝ := 1125 / 32
  have h1R : (r : ℝ) ≤ f 1 := by exact_mod_cast h1
  have h2R : (5 : ℝ) * f 1 ≤ 2 * f 2 := by exact_mod_cast h2
  have h4R : (5 : ℝ) * f 2 ≤ 2 * f 4 := by exact_mod_cast h4
  have h8R : (5 : ℝ) * f 4 ≤ 2 * f 8 := by exact_mod_cast h8
  have h16R : (9 : ℝ) * f 8 ≤ 4 * f 16 := by exact_mod_cast h16
  have g2 : 5 / 2 * (r : ℝ) ≤ f 2 := by linarith
  have g4 : 25 / 4 * (r : ℝ) ≤ f 4 := by linarith
  have g8 : 125 / 8 * (r : ℝ) ≤ f 8 := by linarith
  have g16 : Q * r ≤ f 16 := by simp only [Q]; linarith
  -- lower bound along each residue class mod 16
  have hlow : ∀ t < 16, ∀ u : ℕ, min (N : ℝ) (r * (u * Q + binWeight t)) ≤ f (16 * u + t) := by
    intro t ht u
    set l : List ℕ := List.replicate u 16 ++ List.replicate (t % 2) 1 ++
      List.replicate (t / 2 % 2) 2 ++ List.replicate (t / 4 % 2) 4 ++ List.replicate (t / 8 % 2) 8
    have hl := min_sum_le f N hsup l
    have hsum : l.sum = 16 * u + t := by
      simp only [l, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
    have hmap : (l.map f).sum = u * f 16 + (t % 2) * f 1 + (t / 2 % 2) * f 2 +
        (t / 4 % 2) * f 4 + (t / 8 % 2) * f 8 := by
      simp only [l, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        smul_eq_mul]
    rw [hsum, hmap] at hl
    have hlR : min (N : ℝ) (u * f 16 + (t % 2 : ℕ) * f 1 + (t / 2 % 2 : ℕ) * f 2 +
        (t / 4 % 2 : ℕ) * f 4 + (t / 8 % 2 : ℕ) * f 8) ≤ f (16 * u + t) := by
      exact_mod_cast hl
    refine le_trans (min_le_min_left _ ?_) hlR
    unfold binWeight
    have a0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    have a1 : (0 : ℝ) ≤ ((t % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ ((t / 2 % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have a4 : (0 : ℝ) ≤ ((t / 4 % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have a8 : (0 : ℝ) ≤ ((t / 8 % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left g16 a0, mul_le_mul_of_nonneg_left h1R a1,
      mul_le_mul_of_nonneg_left g2 a2, mul_le_mul_of_nonneg_left g4 a4,
      mul_le_mul_of_nonneg_left g8 a8]
  have hs := sum_le_of_lower f N hle h0 16 (J + 1) J (by omega)
    (fun t u => r * (u * Q + binWeight t)) hlow
  -- each residue class: `∑_u (N − r B_t − u r Q)₊ ≤ φ(N − r B_t)` with step `r Q`
  have hQr : 0 < r * Q := by positivity
  have hcls : ∀ t ∈ range 16, ∑ u ∈ range (J + 1), max 0 ((N : ℝ) - r * (u * Q + binWeight t))
      ≤ (N - r * binWeight t) ^ 2 / (2 * (r * Q)) + (N - r * binWeight t) / 2 + r * Q / 8 := by
    intro t _
    have hz : 0 ≤ (N : ℝ) - r * binWeight t := by
      have := binWeight_le t
      nlinarith
    have e : ∀ u : ℕ, (N : ℝ) - r * (u * Q + binWeight t) = (N - r * binWeight t) - u * (r * Q) :=
      fun u => by ring
    simp only [e]
    exact sum_max_sub_le hQr _ _ hz
  have hbig := (hs.trans (sub_le_sub_right (sum_le_sum hcls) _))
  -- explicit evaluation over the sixteen residues
  set x : ℝ := N / r with hx
  have hNx : (N : ℝ) = x * r := by rw [hx]; field_simp
  have hx92 : 92 ≤ x := by rw [hx, le_div_iff₀ hrR]; linarith
  have hφ : ∀ b : ℝ, (x * r - r * b) ^ 2 / (2 * (r * Q)) + (x * r - r * b) / 2 + r * Q / 8 =
      r * ((x - b) ^ 2 / (2 * Q) + (x - b) / 2 + Q / 8) := by
    intro b; field_simp
  rw [hNx] at hbig ⊢
  simp only [hφ] at hbig
  rw [← mul_sum] at hbig
  have hpoly : ∑ t ∈ range 16, ((x - binWeight t) ^ 2 / (2 * Q) + (x - binWeight t) / 2 + Q / 8)
      - x < x ^ 2 / 4 := by
    simp only [sum_range_succ, sum_range_zero, binWeight, Q]
    norm_num
    nlinarith [hx92]
  have : 4 * r * (r * ∑ t ∈ range 16, ((x - binWeight t) ^ 2 / (2 * Q) +
      (x - binWeight t) / 2 + Q / 8) - x * r) < (x * r) ^ 2 := by
    have := mul_lt_mul_of_pos_left hpoly (by positivity : (0 : ℝ) < 4 * r ^ 2)
    nlinarith
  calc 4 * r * ∑ j ∈ Icc 1 J, ((x * r : ℝ) - f j)
      ≤ 4 * r * (r * ∑ t ∈ range 16, ((x - binWeight t) ^ 2 / (2 * Q) +
          (x - binWeight t) / 2 + Q / 8) - x * r) := by gcongr
    _ < (x * r) ^ 2 := this

include hr hN hsup hle h0 in
/-- **Lemma `ver`, numerical content.** Suppose `4 r g > N²` (from `p_a > π_α ≥ N²/(4r)`) and
`g ≤ ∑_{j=1}^{J} (N − f j)` (genineq). Then `f i < 3 i r` for `1 ≤ i ≤ 8`, `f i < N/11` for
`1 ≤ i ≤ 4`, `f 8 < 8N/35`, and the four excess conditions cannot all hold. -/
theorem ver_numeric (g : ℝ) (hg : (N : ℝ) ^ 2 < 4 * r * g)
    (hpa : g ≤ ∑ j ∈ Icc 1 J, ((N : ℝ) - f j)) (h1 : r ≤ f 1) :
    (∀ i, 1 ≤ i → i ≤ 8 → f i < 3 * i * r) ∧
    (∀ i, 1 ≤ i → i ≤ 4 → (f i : ℝ) < N / 11) ∧
    (f 8 : ℝ) < 8 * N / 35 ∧
    ¬ (5 * f 1 ≤ 2 * f 2 ∧ 5 * f 2 ≤ 2 * f 4 ∧ 5 * f 4 ≤ 2 * f 8 ∧ 9 * f 8 ≤ 4 * f 16) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hNR : (92 : ℝ) * r ≤ N := by exact_mod_cast hN
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbig : (N : ℝ) ^ 2 < 4 * r * ∑ j ∈ Icc 1 J, ((N : ℝ) - f j) :=
    hg.trans_le (mul_le_mul_of_nonneg_left hpa (by positivity))
  refine ⟨fun i hi1 hi8 => ?_, fun i hi1 hi4 => ?_, ?_, fun ⟨a, b, c, d⟩ => ?_⟩
  · by_contra hc
    have := ver_claim_three f N r hr hN hsup hle h0 J i hi1 hi8 (by omega)
    linarith
  · by_contra hc
    push Not at hc
    have h := ver_claim_frac f N r hr hN hsup hle h0 J i (1 / 11) 6 (by norm_num) 11
      (by norm_num) sum_eleven (by linarith) hi1
    have hi4R : (i : ℝ) ≤ 4 := by exact_mod_cast hi4
    have : ((i : ℝ) * 6 - 1) * N ≤ 23 * N := by nlinarith
    nlinarith
  · by_contra hc
    push Not at hc
    have h := ver_claim_frac f N r hr hN hsup hle h0 J 8 (8 / 35) (19 / 7) (by norm_num) 5
      (by norm_num) sum_thirtyfive (by linarith) (by norm_num)
    nlinarith
  · have := ver_claim_binary f N r hr hN hsup hle h0 J h1 a b c d
    linarith

end Claims

end Castelnuovo
