import Mathlib

/-!
# The Eisenbud–Harris genus bounds `π_α` as sums of local terms

Sources: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), "Comparison for later use"
(end of Section 7), and `thresholds.tex`, proof of the Proposition.

For `B, t ∈ ℤ` put `w(B, t) = max(0, B − 1 − t, B − ⌈t/2⌉)`. For `0 ≤ β < r`,
`E = r + β`, `d − 1 = m E + ε` with `0 ≤ ε < E`, the 1982 formula reads

  `π_β = E·m(m−1)/2 + m(ε + β) + max(0, ⌊(β − r + 1 + ε)/2⌋)`.

We prove `π_β = Σ_{j=1}^{J} w(β, jE − d)` for every `J ≥ m + 1`.
-/

namespace Castelnuovo

/-- The local term `w(B, t) = max(0, B − 1 − t, B − ⌈t/2⌉)`; `⌈t/2⌉ = (t + 1) / 2` in `ℤ`. -/
def wTerm (B t : ℤ) : ℤ := max 0 (max (B - 1 - t) (B - (t + 1) / 2))

/-- The 1982 Eisenbud–Harris bound `π_β(d, r + 1)` for `β < r`, in terms of `m, ε`. -/
def piFormula (r β m ε : ℤ) : ℤ :=
  (r + β) * (m * (m - 1) / 2) + m * (ε + β) + max 0 ((β - r + 1 + ε) / 2)

theorem wTerm_neg {B t : ℤ} (hB : 0 ≤ B) (ht : t ≤ -1) : wTerm B t = B - 1 - t := by
  unfold wTerm; omega

theorem wTerm_eq_zero {B t : ℤ} (hB : 0 ≤ B) (ht : 2 * B ≤ t) : wTerm B t = 0 := by
  unfold wTerm; omega

theorem wTerm_next {β r ε : ℤ} (hε : ε < r + β) :
    wTerm β (r + β - 1 - ε) = max 0 ((β - r + 1 + ε) / 2) := by
  unfold wTerm; omega

/-- `Σ_{j=1}^{m} (c − jE) = m c − E·m(m+1)/2`, doubled to stay in `ℤ`. -/
theorem sum_linear (c E : ℤ) :
    ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (c - ((j : ℤ) + 1) * E) =
      2 * m * c - E * (m * (m + 1))
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_linear c E m]
    push_cast
    ring

theorem two_mul_choose_two (m : ℤ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  have : 2 ∣ m * (m - 1) := by
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (m - 1), by rw [hk]; ring⟩
    · exact ⟨m * k, by rw [hk]; ring⟩
  exact Int.mul_ediv_cancel' this

/-- **`π_β` as a sum of local terms.** For `0 ≤ β < r`, `m ≥ 1`, `0 ≤ ε < r + β` and
`d − 1 = m(r + β) + ε`, every `J ≥ m + 1` gives `π_β = Σ_{j=1}^{J} w(β, j(r+β) − d)`. -/
theorem piFormula_eq_sum {r β : ℤ} {m : ℕ} {ε d : ℤ} (hβ : 0 ≤ β) (hr : β < r)
    (hε0 : 0 ≤ ε) (hε : ε < r + β) (hd : d - 1 = m * (r + β) + ε) {J : ℕ} (hJ : m + 1 ≤ J) :
    piFormula r β m ε = ∑ j ∈ Finset.range J, wTerm β (((j : ℤ) + 1) * (r + β) - d) := by
  set E := r + β with hE
  -- split the range into `j < m`, `j = m`, `j > m`
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  -- the tail vanishes
  have htail : ∑ x ∈ Finset.range k, wTerm β ((((m + 1 + x : ℕ) : ℤ) + 1) * E - d) = 0 := by
    refine Finset.sum_eq_zero fun x _ => wTerm_eq_zero hβ ?_
    have hx : (0 : ℤ) ≤ x := by positivity
    push_cast
    nlinarith
  -- the middle term
  have hmid : wTerm β ((((m : ℕ) : ℤ) + 1) * E - d) = max 0 ((β - r + 1 + ε) / 2) := by
    have : (((m : ℕ) : ℤ) + 1) * E - d = r + β - 1 - ε := by rw [hE]; linarith
    rw [this]
    exact wTerm_next hε
  -- the head is linear
  have hhead : ∀ j ∈ Finset.range m, wTerm β (((j : ℤ) + 1) * E - d) =
      (β - 1 + d) - ((j : ℤ) + 1) * E := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : ((j : ℤ) + 1) ≤ m := by exact_mod_cast hj
    rw [wTerm_neg hβ]
    · ring
    · have : ((j : ℤ) + 1) * E ≤ m * E := mul_le_mul_of_nonneg_right hj' (by omega)
      linarith
  rw [Finset.sum_congr rfl hhead, htail, hmid, add_zero]
  have h2 := sum_linear (β - 1 + d) E m
  have hc := two_mul_choose_two (m : ℤ)
  unfold piFormula
  rw [← hE]
  -- compare twice both sides
  have key : 2 * (E * ((m : ℤ) * (m - 1) / 2) + m * (ε + β)) =
      2 * ∑ j ∈ Finset.range m, ((β - 1 + d) - ((j : ℤ) + 1) * E) := by
    rw [h2, mul_add, ← mul_assoc, mul_comm 2 E, mul_assoc, hc]
    have : d = m * E + ε + 1 := by linarith
    rw [this]; ring
  linarith

end Castelnuovo
