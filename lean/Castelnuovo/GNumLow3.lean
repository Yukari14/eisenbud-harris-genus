import Castelnuovo.GNumLowDeg

/-!
# Genus paper, §5: dimensions two and three (numerical parts)

Source: `secK_low.tex` of the genus manuscript.

* `low_two_steps`: the increment argument in the proof of `prop:low-two` (`r = 2`).
* `low_three_ranges`: `(eq:low-three)`.
* `low_w_table`, `low_wlow`, `low_123`: `(eq:low-w)`, `(eq:low-wlow)`, `(eq:low-123)`.
* `low_count`: Lemma `lem:low-count`, with Lemma `lem:low-h4` as a hypothesis.
* `low_three_degree`: the numerics at the end of `prop:low-three`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

open Finset

/-- **`prop:low-two`, the increments.** Let `r = 2`, `s = s_j ∈ {2, 3}`, `z = v_j ≥ s`, `z ≥ 4`
if `s = 3`. Suppose the increments are non-increasing from `j` on (Lemma `lem:low-mac`) and
`s_{i+1} ≥ min(2, v_i)` (`(eq:setup-cast)`), where `v_{j+1} = z − s_{j+1}`. Then there are
`t ∈ {j, j+1}` and `e ∈ {2, 3}` with `s_t = s_{t+1} = e`; here we record the three increments
`s_j, s_{j+1}, s_{j+2}`. -/
theorem low_two_steps {s z s1 s2 : ℤ} (hs : s = 2 ∨ s = 3) (hz : s ≤ z) (hz3 : s = 3 → 4 ≤ z)
    (hm1 : s1 ≤ s) (hm2 : s2 ≤ s1) (hc1 : min 2 z ≤ s1) (hc2 : min 2 (z - s1) ≤ s2) :
    (s1 = s ∧ (s = 2 ∨ s = 3)) ∨ (s2 = s1 ∧ s1 = 2) := by
  rcases hs with rfl | rfl
  · left; simp only [min_def] at hc1; split_ifs at hc1 <;> omega
  · simp only [min_def] at hc1 hc2; split_ifs at hc1 hc2 <;> omega

/-- **`(eq:low-three)`.** For `r = 3`, a first drop at `j ≥ 4`: from `(eq:low-start)` and
`(eq:low-drop)` and `dim S₂ = 10`: `h₂ ∈ {9, 10}`, `h₃ ≥ 15`, `3 ≤ s ≤ 5`, `d ≥ 17`. -/
theorem low_three_ranges {h2 h3 s d : ℤ} {j : ℕ} (hj : 4 ≤ j) (h2l : 3 * 3 ≤ h2) (h2u : h2 ≤ 10)
    (h3l : h2 + 2 * 3 ≤ h3) (hs : 3 ≤ s) (hs' : s ≤ 2 * 3 - 1)
    (hd : (j : ℤ) * (s + 1) + 1 ≤ d) :
    (h2 = 9 ∨ h2 = 10) ∧ 15 ≤ h3 ∧ 3 ≤ s ∧ s ≤ 5 ∧ 17 ≤ d := by
  have : (4 : ℤ) ≤ j := by exact_mod_cast hj
  refine ⟨by omega, by omega, hs, by omega, by nlinarith⟩

/-- **`(eq:low-w)`.** The weights of `π_3(d, 4)` for `i ≥ 2`, with `ζ = 6i − d`. -/
theorem low_w_table {d : ℤ} {i : ℕ} (hi : 2 ≤ i) :
    let ζ := 6 * (i : ℤ) - d
    (ζ ≤ -1 → wR 3 d i = 3 - ζ) ∧ (ζ = 0 → wR 3 d i = 4) ∧ (ζ = 1 → wR 3 d i = 3) ∧
      (ζ = 2 → wR 3 d i = 2) ∧ (ζ = 3 → wR 3 d i = 2) ∧ (ζ = 4 → wR 3 d i = 1) ∧
      (ζ = 5 → wR 3 d i = 1) ∧ (ζ = 6 → wR 3 d i = 1) ∧ (7 ≤ ζ → wR 3 d i = 0) := by
  intro ζ
  have hi1 : i ≠ 1 := by omega
  have e : 2 * 3 * (i : ℤ) - d = ζ := by simp only [ζ]; ring
  unfold wR
  simp only [hi1, ite_false, sub_zero, e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hz <;> split_ifs <;> omega

/-- **`(eq:low-wlow)`.** `w_i ≥ max(0, d − 6i + 3)` for `i ≥ 2`. -/
theorem low_wlow {d : ℤ} {i : ℕ} (hi : 2 ≤ i) : max 0 (d - 6 * i + 3) ≤ wR 3 d i := by
  rw [wR_eq]
  have := LargeNum.wLast_ge (r := 3) (d := d) (by norm_num) hi
  have e : d - (2 * (i : ℤ) - 1) * 3 = d - 6 * i + 3 := by ring
  rwa [e] at this

/-- **`(eq:low-123)`.** With `h₁ = 4`, `h₂ ≥ 9`, `h₃ ≥ 15` and `d ≥ 17`:
`v₁ = w₁`, `v₂ ≤ d − 9 ≤ w₂`, `v₃ ≤ d − 15 ≤ w₃`. -/
theorem low_123 {d h2 h3 : ℤ} (hd : 17 ≤ d) (hh2 : 9 ≤ h2) (hh3 : 15 ≤ h3) :
    d - 4 = wR 3 d 1 ∧ d - h2 ≤ d - 9 ∧ d - 9 ≤ wR 3 d 2 ∧ d - h3 ≤ d - 15 ∧
      d - 15 ≤ wR 3 d 3 := by
  have w2 := low_wlow (d := d) (i := 2) le_rfl
  have w3 := low_wlow (d := d) (i := 3) (by norm_num)
  push_cast at w2 w3
  refine ⟨by rw [wR_one (by norm_num) (by omega)]; ring, by omega, by omega, by omega, by omega⟩

/-- **Lemma `lem:low-count`.** Let `r = 3`, first drop at `j ≥ 4`, and `(h₂, h₃) ≠ (9, 15)`.
Hypotheses supplied by the geometry: `h₁ = 4`, `h₂ ∈ {9, 10}`, `h₃ ≥ 15`, `h₄ < d`
(`(eq:low-drop)`), the product bound `(eq:high-prod)` `h_{i+l} ≥ min(d, h_i + h_l − 1)`,
`h_i ≤ d`, `Σ v_i > π_3(d, 4)` (`(eq:low-genus)`), and Lemma `lem:low-h4`: `h₄ ≤ 24`, and
`h₂ = 9 → h₃ = 16 ∧ h₄ ≤ 22`. With `R = h₂ − 1`, `γ' = h₄ − 2h₂ + 1`:
`0 ≤ γ' ≤ R − 3` and `d ≥ 2R + 2γ' + 3`. -/
theorem low_count {d : ℤ} {h : ℕ → ℤ} (h1 : h 1 = 4) (h2v : h 2 = 9 ∨ h 2 = 10)
    (h3l : 15 ≤ h 3) (hne : ¬ (h 2 = 9 ∧ h 3 = 15)) (h4d : h 4 < d)
    (hprod : ∀ i l, 1 ≤ i → 1 ≤ l → min d (h i + h l - 1) ≤ h (i + l))
    (hle : ∀ i, h i ≤ d) (J : ℕ) (hJ : d + 1 ≤ J)
    (hgen : piLastOf 3 d < ∑ i ∈ Icc 1 J, (d - h i))
    (hh4 : h 4 ≤ 24) (hh4' : h 2 = 9 → h 3 = 16 ∧ h 4 ≤ 22) :
    0 ≤ h 4 - 2 * h 2 + 1 ∧ h 4 - 2 * h 2 + 1 ≤ (h 2 - 1) - 3 ∧
      2 * (h 2 - 1) + 2 * (h 4 - 2 * h 2 + 1) + 3 ≤ d := by
  have p22 : min d (h 2 + h 2 - 1) ≤ h 4 := hprod 2 2 (by norm_num) (by norm_num)
  have p31 : min d (h 3 + h 1 - 1) ≤ h 4 := hprod 3 1 (by norm_num) (by norm_num)
  rw [h1] at p31
  have hγ0 : 2 * h 2 - 1 ≤ h 4 := by simp only [min_def] at p22; split_ifs at p22 <;> omega
  have h4l : h 3 + 3 ≤ h 4 := by simp only [min_def] at p31; split_ifs at p31 <;> omega
  refine ⟨by omega, by rcases h2v with e | e <;> [have := hh4' e; skip] <;> omega, ?_⟩
  -- the inequality for `d`
  by_contra hcon
  have hd30 : d ≤ 30 := by rcases h2v with e | e <;> [have := hh4' e; skip] <;> omega
  have hd19 : 19 ≤ d := by omega
  have p41 : min d (h 4 + h 1 - 1) ≤ h 5 := hprod 4 1 (by norm_num) (by norm_num)
  have p42 : min d (h 4 + h 2 - 1) ≤ h 6 := hprod 4 2 (by norm_num) (by norm_num)
  have p21 : min d (h 2 + h 1 - 1) ≤ h 3 := hprod 2 1 (by norm_num) (by norm_num)
  rw [h1] at p41 p21
  have h6 : h 6 = d := by
    have := hle 6; simp only [min_def] at p42; split_ifs at p42 <;> omega
  have hfull : ∀ i, 6 ≤ i → h i = d :=
    full_after (r := 3) (by norm_num)
      (fun i hi => by have := hprod i 1 hi le_rfl; rwa [h1, show h i + 4 - 1 = h i + 3 by ring]
        at this) hle (by norm_num) h6
  rw [sum_Icc_prefix _ (by omega : 5 ≤ J) (fun i hi => by rw [hfull i (by omega)]; ring),
    sum_Icc_five, h1] at hgen
  have h5d := hle 5
  have h3d := hle 3
  simp only [min_def] at p41 p21
  interval_cases d <;> norm_num [piLastOf, piLastFormula] at hgen <;>
    split_ifs at p41 p21 <;> omega

/-- **`prop:low-three`, the degree of `B`.** With `h₂ ∈ {9, 10}`, `h₄ ≤ 24`,
`h₂ = 9 → h₄ ≤ 22`, and `2e ≤ h₄ − h₂`, `3 ≤ e`: `e ≤ 7`; for `3 ≤ e ≤ 7` the values
`π_0(e, 3) = 0, 1, 2, 4, 6`, so `4π_0(e, 3) < 4e ≤ (j − 1)e` for `j ≥ 5` and
`2π_0(e, 3) ≤ 12 < d` for `d ≥ 17`. -/
theorem low_three_degree {e h2 h4 d : ℤ} {j : ℕ} (h2v : h2 = 9 ∨ h2 = 10) (hh4 : h4 ≤ 24)
    (hh4' : h2 = 9 → h4 ≤ 22) (he : 2 * e ≤ h4 - h2) (he3 : 3 ≤ e) (hj : 5 ≤ j)
    (hd : 17 ≤ d) :
    e ≤ 7 ∧ 4 * piOf 2 0 e < 4 * e ∧ 4 * e ≤ ((j : ℤ) - 1) * e ∧ 2 * piOf 2 0 e ≤ 12 ∧
      12 < d := by
  have he7 : e ≤ 7 := by rcases h2v with h | h <;> [have := hh4' h; skip] <;> omega
  have hj' : (5 : ℤ) ≤ j := by exact_mod_cast hj
  have hval : piOf 2 0 e < e ∧ 2 * piOf 2 0 e ≤ 12 := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = n := ⟨e.toNat, by omega⟩
    have : n ≤ 7 := by omega
    have : 3 ≤ n := by omega
    interval_cases n <;> decide
  refine ⟨he7, by omega, by nlinarith, hval.2, by omega⟩

end Castelnuovo.GNum
