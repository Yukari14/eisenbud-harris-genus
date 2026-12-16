import Castelnuovo.GNumDrop

/-!
# Genus paper, §11: curves of small degree (Theorem `thm:lowdeg-main`, numerical part)

Source: `secJ_lowdeg.tex` of the genus manuscript.

The geometry supplies: the complete series `|H|` embeds `X` in `ℙ^{R+1}`, `R ≥ r`; the
generic hyperplane section has Hilbert function `h` with `h 1 = R + 1`, `h i ≤ d`,
`h (i+1) ≥ min(d, h i + R)` (`(eq:setup-cast)` in dimension `R`), and `g ≤ Σ_{i≥1}(d − h i)`.
The hypotheses of the theorem are `d ≤ 4r` and `g > G(d, r+1)`. The conclusion used afterwards
is that `h 2 = 2R + 1 + γ` with `0 ≤ γ ≤ R − 3` and `d ≥ 2R + 2γ + 4` (the hypotheses of
Theorem Q), and that `R + γ ≤ ⌊(d − 4)/2⌋`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

open Finset

/-- A sum over `Icc 1 J` of a function vanishing beyond `n ≤ J` is the sum over `Icc 1 n`. -/
theorem sum_Icc_prefix (f : ℕ → ℤ) {n J : ℕ} (hnJ : n ≤ J) (h0 : ∀ i, n < i → f i = 0) :
    ∑ i ∈ Icc 1 J, f i = ∑ i ∈ Icc 1 n, f i := by
  symm
  apply Finset.sum_subset
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi hni
    simp only [Finset.mem_Icc, not_and, not_le] at hi hni
    exact h0 i (hni hi.1)

theorem sum_Icc_two (f : ℕ → ℤ) : ∑ i ∈ Icc 1 2, f i = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]

theorem sum_Icc_three (f : ℕ → ℤ) : ∑ i ∈ Icc 1 3, f i = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by norm_num), sum_Icc_two]

theorem sum_Icc_five (f : ℕ → ℤ) : ∑ i ∈ Icc 1 5, f i = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    sum_Icc_three]

/-- **§11, `G` for `d ≤ 2r`.** `G(d, r+1) = ⌊(d−1)/2⌋ + 2·[d = 2r]`. -/
theorem lowdeg_G_small {r d : ℤ} (hr : 1 ≤ r) (hd1 : 1 ≤ d) (hd : d ≤ 2 * r) :
    piLastOf r d = (d - 1) / 2 + 2 * (if d = 2 * r then 1 else 0) := by
  rw [piLastOf_formula (m := 0) (ε := d - 1) hr (by omega) (by omega) (by ring)]
  norm_num
  (try split_ifs) <;> omega

/-- **§11, `G` for `2r < d ≤ 4r`.** `G(d, r+1) = d − r − 1 + ⌈(d−2r)/2⌉ + 2·[d = 4r]`. -/
theorem lowdeg_G_mid {r d : ℤ} (hr : 1 ≤ r) (hd1 : 2 * r < d) (hd : d ≤ 4 * r) :
    piLastOf r d = d - r - 1 + (d - 2 * r + 1) / 2 + 2 * (if d = 4 * r then 1 else 0) := by
  rw [piLastOf_formula (m := 1) (ε := d - 1 - 2 * r) hr (by omega) (by omega) (by ring)]
  norm_num
  (try split_ifs) <;> omega

/-- **`(eq:lowdeg-G)`.** For `1 ≤ d ≤ 4r`: `G(d, r+1) ≥ d − r − 1 + max(0, ⌈(d − 2r)/2⌉)`. -/
theorem lowdeg_G_ge {r d : ℤ} (hr : 1 ≤ r) (hd1 : 1 ≤ d) (hd : d ≤ 4 * r) :
    d - r - 1 + max 0 ((d - 2 * r + 1) / 2) ≤ piLastOf r d := by
  rcases le_or_gt d (2 * r) with h | h
  · rw [lowdeg_G_small hr hd1 h]; split_ifs <;> omega
  · rw [lowdeg_G_mid hr h hd]; split_ifs <;> omega

/-- **§11:** the right-hand side of `(eq:lowdeg-G)` does not increase with `r`. -/
theorem lowdeg_rhs_anti {r R d : ℤ} (hR : r ≤ R) :
    d - R - 1 + max 0 ((d - 2 * R + 1) / 2) ≤ d - r - 1 + max 0 ((d - 2 * r + 1) / 2) := by
  omega

/-- **Theorem `thm:lowdeg-main`, numerical part.** Let `2 ≤ r ≤ R`, `1 ≤ d ≤ 4r`, `h` a
Hilbert function in `ℙ^R` as above with `g ≤ Σ v_i` and `g > G(d, r+1)`. Then
`h₂ = 2R + 1 + γ` with `0 ≤ γ ≤ R − 3`, `2R + 2γ + 4 ≤ d` (so Theorem Q applies) and
`R + γ ≤ ⌊(d − 4)/2⌋`. -/
theorem lowdeg_main {r R d g : ℤ} {h : ℕ → ℤ} (hr : 2 ≤ r) (hR : r ≤ R) (hd1 : 1 ≤ d)
    (hd : d ≤ 4 * r) (h1 : h 1 = R + 1)
    (hcast : ∀ i, 1 ≤ i → min d (h i + R) ≤ h (i + 1)) (hle : ∀ i, h i ≤ d) (J : ℕ)
    (hJ : d + 1 ≤ J) (hg : g ≤ ∑ i ∈ Icc 1 J, (d - h i)) (hG : piLastOf r d < g) :
    0 ≤ h 2 - (2 * R + 1) ∧ h 2 - (2 * R + 1) ≤ R - 3 ∧
      2 * R + 2 * (h 2 - (2 * R + 1)) + 4 ≤ d ∧ R + (h 2 - (2 * R + 1)) ≤ (d - 4) / 2 := by
  have hGe := lowdeg_G_ge (by omega : 1 ≤ r) hd1 hd
  have hanti := lowdeg_rhs_anti (d := d) hR
  have c1 : min d (h 1 + R) ≤ h 2 := hcast 1 le_rfl
  have c2 : min d (h 2 + R) ≤ h 3 := hcast 2 (by norm_num)
  have c3 : min d (h 3 + R) ≤ h 4 := hcast 3 (by norm_num)
  rw [h1] at c1
  have h1d := hle 1
  rw [h1] at h1d
  -- a small second deficit is impossible
  have hz : max 0 ((d - 2 * R + 1) / 2) < d - h 2 := by
    by_contra hcon
    have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ 3)
      (by have := hle 3; simp only [min_def] at c2; split_ifs at c2 <;> omega)
    rw [sum_Icc_prefix _ (by omega : 2 ≤ J) (fun i hi => by rw [hfull i (by omega)]; ring),
      sum_Icc_two, h1] at hg
    omega
  have hh2 : 2 * R + 1 ≤ h 2 := by simp only [min_def] at c1; split_ifs at c1 <;> omega
  have hγ : 2 * R + 2 * (h 2 - (2 * R + 1)) + 4 ≤ d := by omega
  refine ⟨by omega, ?_, hγ, by omega⟩
  -- the boundary case `γ = R − 2`
  by_contra hcon
  have hRr : R = r := by omega
  have hd4 : d = 4 * r := by omega
  subst hRr hd4
  have h2v : h 2 = 3 * R - 1 := by omega
  have h3v : 4 * R - 1 ≤ h 3 := by simp only [min_def] at c2; split_ifs at c2 <;> omega
  have hfull := full_after (by omega) hcast hle (by omega : 1 ≤ 4)
    (by have := hle 4; simp only [min_def] at c3; split_ifs at c3 <;> omega)
  rw [sum_Icc_prefix _ (by omega : 3 ≤ J) (fun i hi => by rw [hfull i (by omega)]; ring),
    sum_Icc_three, h1, h2v] at hg
  have hG4 : piLastOf R (4 * R) = 4 * R + 1 := by
    rw [lowdeg_G_mid (by omega) (by omega) le_rfl]; simp; omega
  omega

/-- **Theorem `thm:lowdeg-main`, "in particular".** If `d ≤ 2r + 2α` then
`⌊(d − 4)/2⌋ ≤ r + α − 2`. -/
theorem lowdeg_particular {r α d : ℤ} (hd : d ≤ 2 * r + 2 * α) : (d - 4) / 2 ≤ r + α - 2 := by
  omega

end Castelnuovo.GNum
