import Castelnuovo.LowPi

/-!
# Two degree thresholds: exact comparison of the hypotheses

Source: `thresholds.tex`, Proposition in Section 3. For `r ≥ 2`, `1 ≤ α < r`, `d ≥ 2r+2α+1`:
`max_{α ≤ β ≤ r} π_β(d, r+1) − π_α(d, r+1)` is `1` at `d = 2r+2α+1`, `2` at `d = 4r, α = r−1`,
and `0` otherwise.
-/

namespace Castelnuovo

open Finset

theorem divmod_of_eq {a E m ε : ℤ} (hE : 0 < E) (h : a = m * E + ε) (h0 : 0 ≤ ε)
    (h1 : ε < E) : a / E = m ∧ a % E = ε := by
  rw [Int.ediv_emod_unique hE]
  exact ⟨by rw [h]; ring, h0, h1⟩

theorem piOf_eval {r β d m ε : ℤ} (hE : 0 < r + β) (hd : d - 1 = m * (r + β) + ε)
    (h0 : 0 ≤ ε) (h1 : ε < r + β) : piOf r β d = piFormula r β m ε := by
  obtain ⟨e1, e2⟩ := divmod_of_eq hE hd h0 h1
  unfold piOf
  rw [e1, e2]

theorem piLastOf_eval {r d m ε : ℤ} (hE : 0 < 2 * r) (hd : d - 1 = m * (2 * r) + ε)
    (h0 : 0 ≤ ε) (h1 : ε < 2 * r) : piLastOf r d = piLastFormula r m ε := by
  obtain ⟨e1, e2⟩ := divmod_of_eq hE hd h0 h1
  unfold piLastOf
  rw [e1, e2]

theorem piFormula_two (r β ε : ℤ) :
    piFormula r β 2 ε = (r + β) + 2 * (ε + β) + max 0 ((β - r + 1 + ε) / 2) := by
  unfold piFormula
  have h : (2 : ℤ) * (2 - 1) / 2 = 1 := by norm_num
  rw [h]
  ring

theorem piLastFormula_one (r ε : ℤ) :
    piLastFormula r 1 ε = (ε + r + 1) - 1 + (2 + ε) / 2 +
      2 * (if ε = 2 * r - 1 then 1 else 0) := by
  unfold piLastFormula
  have h : (1 : ℤ) * (1 - 1) / 2 = 0 := by norm_num
  rw [h]
  ring

/-- The first two local terms bound `π_β` from below. -/
theorem piOf_ge_two_terms {r β d : ℤ} (hβ : 0 ≤ β) (hr : β < r) (hd : 2 * (r + β) + 1 ≤ d) :
    2 * d - 3 * r - β - 2 ≤ piOf r β d := by
  rw [piOf_eq_sum hβ hr (by omega) (d.toNat + 2) (by omega)]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (d.toNat + 2) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [mem_range]
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun j : ℕ => wTerm β (((j : ℤ) + 1) * (r + β) - d))
    (fun i _ _ => by show 0 ≤ wTerm β _; unfold wTerm; omega)
  rw [Finset.sum_pair (by norm_num)] at h
  have e0 : wTerm β ((((0 : ℕ) : ℤ) + 1) * (r + β) - d) = d - r - 1 := by
    norm_num
    unfold wTerm
    omega
  have e1 : wTerm β ((((1 : ℕ) : ℤ) + 1) * (r + β) - d) = d - 2 * r - β - 1 := by
    norm_num
    unfold wTerm
    omega
  rw [e0, e1] at h
  omega

theorem piLastOf_eq_sum {r d : ℤ} (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d) (J : ℕ) (hJ : d + 1 ≤ J) :
    piLastOf r d = ∑ j ∈ Icc 1 J, wLast r d j := by
  have hE : 0 < 2 * r := by omega
  set m := (d - 1) / (2 * r) with hm
  have hε0 : 0 ≤ (d - 1) % (2 * r) := Int.emod_nonneg _ hE.ne'
  have hε : (d - 1) % (2 * r) < 2 * r := Int.emod_lt_of_pos _ hE
  have hdiv := Int.mul_ediv_add_emod (d - 1) (2 * r)
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    nlinarith
  have hdm : d - 1 = (m.toNat : ℤ) * (2 * r) + (d - 1) % (2 * r) := by
    rw [Int.toNat_of_nonneg (by omega)]
    linarith [mul_comm m (2 * r)]
  have hmle : m ≤ d - 1 := by nlinarith
  have := piLastFormula_eq_sum (m := m.toNat) hr (by omega) hε0 hε hdm (J := J) (by omega)
  rwa [Int.toNat_of_nonneg (by omega)] at this

theorem sum_Icc_one_eq (f : ℕ → ℤ) : ∀ J : ℕ, ∑ j ∈ Icc 1 J, f j = ∑ j ∈ range J, f (j + 1)
  | 0 => by simp
  | J + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_eq f J, Finset.sum_range_succ]

/-- Termwise comparison of the last index with index `r − 1` for `d > 4r`. -/
theorem wLast_le {r d : ℤ} (hr : 2 ≤ r) (hd : 4 * r + 1 ≤ d) (j : ℕ) :
    wLast r d (j + 1) ≤ wTerm (r - 1) (((j : ℤ) + 1) * (r + (r - 1)) - d) := by
  have e : ((j : ℤ) + 1) * (r + (r - 1)) - d = 2 * r * ((j + 1 : ℕ) : ℤ) - d - ((j : ℤ) + 1) := by
    push_cast
    ring
  rw [e]
  unfold wLast wTerm
  rcases Nat.lt_or_ge j 3 with hj | hj
  · interval_cases j <;> norm_num <;> split_ifs <;> omega
  · have hj' : (3 : ℤ) ≤ j := by exact_mod_cast hj
    rw [if_neg (by omega)]
    generalize 2 * r * ((j + 1 : ℕ) : ℤ) - d = T
    split_ifs <;> omega

/-- `π_r ≤ π_{r−1}` once `d > 4r`. -/
theorem piLastOf_le_top {r d : ℤ} (hr : 2 ≤ r) (hd : 4 * r + 1 ≤ d) :
    piLastOf r d ≤ piOf r (r - 1) d := by
  rw [piLastOf_eq_sum (by omega) (by omega) (d.toNat + 1) (by omega), sum_Icc_one_eq,
    piOf_eq_sum (by omega) (by omega) (by omega) (d.toNat + 1) (by omega)]
  exact Finset.sum_le_sum fun j _ => wLast_le hr hd j

/-- The size of the gap between the two formulations. -/
def thrDelta (r α d : ℤ) : ℤ :=
  if d = 2 * r + 2 * α + 1 then 1 else if d = 4 * r ∧ α = r - 1 then 2 else 0

/-- `π_β(d, r+1)` at any index `β ≤ r`. -/
def piAt (r β d : ℤ) : ℤ := if β = r then piLastOf r d else piOf r β d

/-- The last index against `π_α`. -/
theorem piLast_vs {r α d : ℤ} (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α < r)
    (hd : 2 * r + 2 * α + 1 ≤ d) :
    piLastOf r d ≤ piOf r α d + thrDelta r α d ∧
      (thrDelta r α d ≠ 0 → piLastOf r d = piOf r α d + thrDelta r α d) := by
  have hmono : ∀ β, α ≤ β → β < r → piOf r β d ≤ piOf r α d := by
    intro β h1 h2
    have := piOf_antitone (r := r) (β := α) (d := d) (by omega) (by omega) (β - α).toNat
      (by omega)
    have e : α + ((β - α).toNat : ℤ) = β := by omega
    rwa [e] at this
  by_cases hA : d = 2 * r + 2 * α + 1
  · have hδ : thrDelta r α d = 1 := by simp [thrDelta, hA]
    have p1 : piOf r α d = r + 3 * α := by
      rw [piOf_eval (m := 2) (ε := 0) (by omega) (by omega) le_rfl (by omega), piFormula_two]
      omega
    have p2 : piLastOf r d = r + 3 * α + 1 := by
      rw [piLastOf_eval (m := 1) (ε := 2 * α) (by omega) (by omega) (by omega) (by omega),
        piLastFormula_one]
      split_ifs <;> omega
    rw [hδ, p1, p2]
    exact ⟨le_rfl, fun _ => rfl⟩
  rcases lt_trichotomy d (4 * r) with hD | hD | hD
  · -- `2r + 2α + 2 ≤ d < 4r`
    have hδ : thrDelta r α d = 0 := by
      unfold thrDelta
      rw [if_neg hA, if_neg (by omega)]
    have p2 : piLastOf r d = d - r - 1 + (d + 1 - 2 * r) / 2 := by
      rw [piLastOf_eval (m := 1) (ε := d - 1 - 2 * r) (by omega) (by ring) (by omega)
        (by omega), piLastFormula_one]
      split_ifs <;> omega
    have p1 := piOf_ge_two_terms (r := r) (β := α) (d := d) (by omega) hαr (by omega)
    rw [hδ]
    refine ⟨by omega, fun h => absurd rfl h⟩
  · -- `d = 4r`
    have p2 : piLastOf r d = 4 * r + 1 := by
      rw [piLastOf_eval (m := 1) (ε := 2 * r - 1) (by omega) (by omega) (by omega) (by omega),
        piLastFormula_one]
      split_ifs <;> omega
    by_cases hB : α = r - 1
    · have hδ : thrDelta r α d = 2 := by
        unfold thrDelta
        rw [if_neg hA, if_pos ⟨hD, hB⟩]
      have p1 : piOf r α d = 4 * r - 1 := by
        rw [piOf_eval (m := 2) (ε := 1) (by omega) (by rw [hB]; omega) (by omega)
          (by omega), piFormula_two]
        omega
      rw [hδ, p1, p2]
      exact ⟨by omega, fun _ => by ring⟩
    · have hδ : thrDelta r α d = 0 := by
        unfold thrDelta
        rw [if_neg hA, if_neg (fun h => hB h.2)]
      have p3 : piOf r (r - 2) d = 4 * r + 1 := by
        rw [piOf_eval (m := 2) (ε := 3) (by omega) (by omega) (by omega) (by omega),
          piFormula_two]
        omega
      have := hmono (r - 2) (by omega) (by omega)
      rw [hδ]
      refine ⟨by omega, fun h => absurd rfl h⟩
  · -- `d > 4r`
    have hδ : thrDelta r α d = 0 := by
      unfold thrDelta
      rw [if_neg hA, if_neg (by omega)]
    have h1 := piLastOf_le_top hr (by omega : 4 * r + 1 ≤ d)
    have h2 := hmono (r - 1) (by omega) (by omega)
    rw [hδ]
    refine ⟨by omega, fun h => absurd rfl h⟩

/-- **Proposition (`thresholds.tex`).** For `r ≥ 2`, `1 ≤ α < r`, `d ≥ 2r+2α+1`, the maximum of
`π_β(d, r+1)` over `α ≤ β ≤ r` exceeds `π_α(d, r+1)` by exactly `thrDelta r α d`: one at
`d = 2r+2α+1`, two at `d = 4r` with `α = r−1`, zero otherwise. -/
theorem thresholds_compare {r α d : ℤ} (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α < r)
    (hd : 2 * r + 2 * α + 1 ≤ d) :
    (∀ β, α ≤ β → β ≤ r → piAt r β d ≤ piAt r α d + thrDelta r α d) ∧
      ∃ β, α ≤ β ∧ β ≤ r ∧ piAt r β d = piAt r α d + thrDelta r α d := by
  obtain ⟨hl1, hl2⟩ := piLast_vs hr hα hαr hd
  have hαne : α ≠ r := ne_of_lt hαr
  have hpα : piAt r α d = piOf r α d := by simp [piAt, hαne]
  have hpr : piAt r r d = piLastOf r d := by simp [piAt]
  have hδ0 : 0 ≤ thrDelta r α d := by unfold thrDelta; split_ifs <;> norm_num
  refine ⟨fun β h1 h2 => ?_, ?_⟩
  · rcases eq_or_lt_of_le h2 with rfl | hlt
    · rw [hpr, hpα]
      exact hl1
    · have hβne : β ≠ r := ne_of_lt hlt
      have := piOf_antitone (r := r) (β := α) (d := d) (by omega) (by omega) (β - α).toNat
        (by omega)
      have e : α + ((β - α).toNat : ℤ) = β := by omega
      rw [e] at this
      simp only [piAt, hβne, if_false, hpα]
      omega
  · by_cases hδ : thrDelta r α d = 0
    · exact ⟨α, le_rfl, hαr.le, by rw [hδ, add_zero]⟩
    · exact ⟨r, hαr.le, le_rfl, by rw [hpr, hpα]; exact hl2 hδ⟩

end Castelnuovo
