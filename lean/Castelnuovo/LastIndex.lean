import Mathlib
import Castelnuovo.Reduction

/-!
# The last index `π_r` as a sum of local terms

Source: `linear_ranges.tex`, "Comparison for later use" (end of Section 7):
for `α = r` use `w_j = w(r + 1, 2rj − d)`, subtracting one at `j = 1` and one whenever
`2rj − d` is even in `[2, 2r − 2]`. With `d − 1 = 2rm + ε`, `0 ≤ ε < 2r`, the 1982 formula is

  `π_r = 2r·m(m−1)/2 + m(ε + r + 1) − 1 + ⌊(2 + ε)/2⌋ + 2·[ε = 2r − 1]`.

We prove `π_r = Σ_{j=1}^{J} w_j` for `J ≥ m + 2`, `m ≥ 1`, and the corresponding reduction
`p_a ≤ π_r` from local bounds.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open MvPolynomial

/-- The 1982 bound at the last index. -/
def piLastFormula (r m ε : ℤ) : ℤ :=
  2 * r * (m * (m - 1) / 2) + m * (ε + r + 1) - 1 + (2 + ε) / 2 + 2 * (if ε = 2 * r - 1 then 1 else 0)

/-- The corrected local term at the last index, for `j ≥ 1`. -/
def wLast (r d : ℤ) (j : ℕ) : ℤ :=
  wTerm (r + 1) (2 * r * j - d) - (if j = 1 then 1 else 0) -
    (if (2 * r * j - d) % 2 = 0 ∧ 2 ≤ 2 * r * j - d ∧ 2 * r * j - d ≤ 2 * r - 2 then 1 else 0)

theorem piLastFormula_eq_sum {r : ℤ} {m : ℕ} {ε d : ℤ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hε0 : 0 ≤ ε) (hε : ε < 2 * r) (hd : d - 1 = m * (2 * r) + ε) {J : ℕ} (hJ : m + 2 ≤ J) :
    piLastFormula r m ε = ∑ j ∈ Finset.Icc 1 J, wLast r d j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  -- `Icc 1 (m + 2 + k) = Icc 1 m ∪ {m+1} ∪ {m+2} ∪ Icc (m+3) (m+2+k)`
  have hsplit : ∑ j ∈ Finset.Icc 1 (m + 2 + k), wLast r d j =
      ∑ j ∈ Finset.Icc 1 m, wLast r d j + wLast r d (m + 1) + wLast r d (m + 2) +
        ∑ j ∈ Finset.Icc (m + 3) (m + 2 + k), wLast r d j := by
    have e1 : Finset.Icc 1 (m + 2 + k) =
        insert (m + 2) (insert (m + 1) (Finset.Icc 1 m)) ∪ Finset.Icc (m + 3) (m + 2 + k) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : Disjoint (insert (m + 2) (insert (m + 1) (Finset.Icc 1 m)))
        (Finset.Icc (m + 3) (m + 2 + k)) := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_Icc] at hx hx'; omega
    rw [e1, Finset.sum_union h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  rw [hsplit]
  -- tail
  have htail : ∑ j ∈ Finset.Icc (m + 3) (m + 2 + k), wLast r d j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj3 : ((m : ℤ) + 3) ≤ j := by
      have := (Finset.mem_Icc.1 hj).1; exact_mod_cast this
    have hbig : 2 * r * ((m : ℤ) + 3) ≤ 2 * r * j := mul_le_mul_of_nonneg_left hj3 (by omega)
    have hf : 2 * r * ((m : ℤ) + 3) = 2 * r * m + 6 * r := by ring
    have hmr : 2 * r * (m : ℤ) = m * (2 * r) := by ring
    unfold wLast wTerm
    have hj1 : j ≠ 1 := by have := (Finset.mem_Icc.1 hj).1; omega
    simp only [hj1, if_false]
    split_ifs <;> omega
  -- the two boundary terms
  have hmr : 2 * r * (((m + 1 : ℕ) : ℤ)) - d = 2 * r - 1 - ε := by push_cast; linarith
  have hmr2 : 2 * r * (((m + 2 : ℕ) : ℤ)) - d = 4 * r - 1 - ε := by push_cast; linarith
  have hb1 : wLast r d (m + 1) = (2 + ε) / 2 + (if ε = 2 * r - 1 then 1 else 0) := by
    unfold wLast wTerm
    rw [hmr, if_neg (by omega)]
    split_ifs <;> omega
  have hb2 : wLast r d (m + 2) = (if ε = 2 * r - 1 then 1 else 0) := by
    unfold wLast wTerm
    rw [hmr2, if_neg (by omega)]
    split_ifs <;> omega
  -- the head is linear, minus one at `j = 1`
  have hhead : ∀ j ∈ Finset.Icc 1 m, wLast r d j =
      (r + d - 2 * r * j) - (if j = 1 then 1 else 0) := by
    intro j hj
    have hjm : (j : ℤ) ≤ m := by have := (Finset.mem_Icc.1 hj).2; exact_mod_cast this
    have hle : 2 * r * (j : ℤ) ≤ 2 * r * m := mul_le_mul_of_nonneg_left hjm (by omega)
    have hmr' : 2 * r * (m : ℤ) = m * (2 * r) := by ring
    have ht : 2 * r * (j : ℤ) - d ≤ -1 := by linarith
    unfold wLast
    rw [wTerm_neg (by omega) ht]
    have hpar : ¬((2 * r * (j : ℤ) - d) % 2 = 0 ∧ 2 ≤ 2 * r * (j : ℤ) - d ∧
        2 * r * (j : ℤ) - d ≤ 2 * r - 2) := by omega
    rw [if_neg hpar]
    ring
  rw [Finset.sum_congr rfl hhead, htail, hb1, hb2, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_Icc.2 ⟨le_refl 1, hm⟩)]
  -- closed form of the linear part
  have hlin : ∀ n : ℕ, 2 * ∑ j ∈ Finset.Icc 1 n, (r + d - 2 * r * (j : ℤ)) =
      2 * n * (r + d) - 2 * r * (n * (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
        Finset.sum_insert (by simp), mul_add, ih]
      push_cast; ring
  have hc := two_mul_choose_two (m : ℤ)
  have hl := hlin m
  unfold piLastFormula
  have hdm : d = m * (2 * r) + ε + 1 := by linarith
  have key : 2 * (2 * r * ((m : ℤ) * (m - 1) / 2)) = 2 * r * (m * (m - 1)) := by
    rw [show 2 * (2 * r * ((m : ℤ) * (m - 1) / 2)) = 2 * r * (2 * ((m : ℤ) * (m - 1) / 2)) by ring,
      hc]
  have hmd : (m : ℤ) * d = m * (m * (2 * r) + ε + 1) := by rw [hdm]
  linarith [hl, key, hmd]

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- **Local bounds imply `p_a ≤ π_r`** (last index). -/
theorem genus_le_piLast {I : Ideal (MvPolynomial σ K)} {pts : ι → σ → K}
    (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) (hd : 1 ≤ Fintype.card ι)
    {r : ℤ} {m : ℕ} {ε : ℤ} (hr : 1 ≤ r) (hm : 1 ≤ m) (hε0 : 0 ≤ ε) (hε : ε < 2 * r)
    (hdec : (Fintype.card ι : ℤ) - 1 = m * (2 * r) + ε)
    {J : ℕ} (hJ : m + 2 ≤ J) {g : ℤ}
    (hP : (hilbertFn I J : ℤ) = Fintype.card ι * J + 1 - g)
    (hloc : ∀ i ∈ Finset.Icc 1 J,
      (Fintype.card ι : ℤ) - hilbertPts pts i ≤ wLast r (Fintype.card ι) i) :
    g ≤ piLastFormula r m ε := by
  have h1 := genus_le_sum_defect hI hℓ1 hℓ0 hnzd hd hP
  have h2 := Finset.sum_le_sum hloc
  rw [piLastFormula_eq_sum hr hm hε0 hε hdec hJ]
  linarith

end Castelnuovo
