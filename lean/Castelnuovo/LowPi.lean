import Castelnuovo.Numerics
import Castelnuovo.LastIndex
import Castelnuovo.Veronese

/-!
# Monotonicity of `π_β` and the lower bound (lowpi)

Source: `linear_ranges.tex`.
* Section 7, "Comparison for later use": each `w_j = w(β, jE − d)` is nonincreasing in `β < r`
  (the first is constant, and for `j ≥ 2` the argument increases by at least two), hence
  `π_β` is nonincreasing in `β < r`.
* Section 8, (lowpi): for `N = d − 1 ≥ 92 r` and `1 ≤ α ≤ r`, `π_α ≥ N² / (4r)`, using
  monotonicity down to `β = r − 1` and a direct estimate at the last index `β = r`.

Combined with `Castelnuovo.ver_numeric` this gives Lemma `ver` from `p_a > π_α`.
-/

namespace Castelnuovo

open Finset

/-- One step of `β ↦ β + 1` in a single local term. -/
theorem wTerm_step {B t : ℤ} (hB : 0 ≤ B) (j : ℕ) (ht : j = 0 → t ≤ -2) :
    wTerm (B + 1) (t + ((j : ℤ) + 1)) ≤ wTerm B t := by
  unfold wTerm
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have := ht rfl
    simp only [Nat.cast_zero, zero_add]
    omega
  · have : (1 : ℤ) ≤ j := by exact_mod_cast hj
    omega

/-- `π_β(d, r + 1)` as a function of `d`, for `β < r`. -/
def piOf (r β d : ℤ) : ℤ := piFormula r β ((d - 1) / (r + β)) ((d - 1) % (r + β))

/-- `π_r(d, r + 1)` as a function of `d`. -/
def piLastOf (r d : ℤ) : ℤ := piLastFormula r ((d - 1) / (2 * r)) ((d - 1) % (2 * r))

theorem piOf_eq_sum {r β d : ℤ} (hβ : 0 ≤ β) (hr : β < r) (hd : 1 ≤ d) (J : ℕ)
    (hJ : d ≤ J) :
    piOf r β d = ∑ j ∈ range J, wTerm β (((j : ℤ) + 1) * (r + β) - d) := by
  have hE : 0 < r + β := by omega
  set m := (d - 1) / (r + β) with hm
  have hm0 : 0 ≤ m := Int.ediv_nonneg (by omega) hE.le
  have hε0 : 0 ≤ (d - 1) % (r + β) := Int.emod_nonneg _ hE.ne'
  have hε : (d - 1) % (r + β) < r + β := Int.emod_lt_of_pos _ hE
  have hdiv := Int.mul_ediv_add_emod (d - 1) (r + β)
  have hdm : d - 1 = (m.toNat : ℤ) * (r + β) + (d - 1) % (r + β) := by
    rw [Int.toNat_of_nonneg hm0]; linarith [mul_comm m (r + β)]
  have hmle : m ≤ d - 1 := by nlinarith
  have := piFormula_eq_sum (m := m.toNat) hβ hr hε0 hε hdm (J := J) (by omega)
  rwa [Int.toNat_of_nonneg hm0] at this

/-- **`π_{β+1} ≤ π_β`** for `β + 1 < r` and `d > r + β + 1`. -/
theorem piOf_succ_le {r β d : ℤ} (hβ : 0 ≤ β) (hr : β + 1 < r) (hd : r + β + 2 ≤ d) :
    piOf r (β + 1) d ≤ piOf r β d := by
  rw [piOf_eq_sum (by omega) hr (by omega) d.toNat (by omega),
    piOf_eq_sum hβ (by omega) (by omega) d.toNat (by omega)]
  apply sum_le_sum
  intro j _
  have h := wTerm_step (B := β) (t := ((j : ℤ) + 1) * (r + β) - d) hβ j
    (fun h => by subst h; simp only [Nat.cast_zero, zero_add, one_mul]; omega)
  have e : ((j : ℤ) + 1) * (r + (β + 1)) - d = ((j : ℤ) + 1) * (r + β) - d + ((j : ℤ) + 1) := by
    ring
  rw [e]; exact h

/-- `π_β` is nonincreasing in `β < r` once `d ≥ 2r`. -/
theorem piOf_antitone {r β d : ℤ} (hβ : 0 ≤ β) (hd : 2 * r ≤ d) :
    ∀ k : ℕ, β + k < r → piOf r (β + k) d ≤ piOf r β d
  | 0 => fun _ => by simp
  | k + 1 => fun h => by
      have ih := piOf_antitone hβ hd k (by omega)
      have hstep := piOf_succ_le (r := r) (β := β + k) (d := d) (by omega)
        (by push_cast at h; omega) (by omega)
      push_cast
      rw [← add_assoc]
      exact hstep.trans ih

/-- At `β = r − 1`: `4 r π_{r−1} ≥ N²` once `N ≥ 92 r`. -/
theorem piOf_top_ge {r d : ℤ} (hr : 2 ≤ r) (hN : 92 * r ≤ d - 1) :
    (d - 1) ^ 2 ≤ 4 * r * piOf r (r - 1) d := by
  unfold piOf piFormula
  have hE : r + (r - 1) = 2 * r - 1 := by ring
  rw [hE]
  have hE0 : 0 < 2 * r - 1 := by omega
  set m := (d - 1) / (2 * r - 1)
  set ε := (d - 1) % (2 * r - 1)
  have hε0 : 0 ≤ ε := Int.emod_nonneg _ hE0.ne'
  have hε : ε < 2 * r - 1 := Int.emod_lt_of_pos _ hE0
  have hdiv : (2 * r - 1) * m + ε = d - 1 := Int.mul_ediv_add_emod (d - 1) (2 * r - 1)
  have hc := two_mul_choose_two m
  have hq : r - 1 - r + 1 + ε = ε := by ring
  rw [hq, max_eq_right (Int.ediv_nonneg hε0 (by norm_num))]
  set c := m * (m - 1) / 2
  set q := ε / 2
  have hq2 : ε - 1 ≤ 2 * q := by omega
  have hEm : 4 * r ≤ (2 * r - 1) * m := by omega
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    nlinarith
  rw [← hdiv]
  have hc2 : 4 * r * ((2 * r - 1) * c) = 2 * r * (2 * r - 1) * (m * (m - 1)) := by
    rw [← hc]; ring
  have p1 : 0 ≤ (m - 1) * ((2 * r - 1) * m - 2 * r) :=
    mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ ε * (2 * r - 2 - ε) := mul_nonneg hε0 (by omega)
  have p3 : 0 ≤ m * ε := mul_nonneg (by omega) hε0
  have p4 : 2 * r * (ε - 1) ≤ 2 * r * (2 * q) := mul_le_mul_of_nonneg_left hq2 (by omega)
  nlinarith

/-- At the last index: `4 r π_r ≥ N²` whenever `N ≥ 2r`. -/
theorem piLastOf_ge {r d : ℤ} (hr : 1 ≤ r) (hN : 2 * r ≤ d - 1) :
    (d - 1) ^ 2 ≤ 4 * r * piLastOf r d := by
  unfold piLastOf piLastFormula
  have hE0 : 0 < 2 * r := by omega
  set m := (d - 1) / (2 * r)
  set ε := (d - 1) % (2 * r)
  have hε0 : 0 ≤ ε := Int.emod_nonneg _ hE0.ne'
  have hε : ε < 2 * r := Int.emod_lt_of_pos _ hE0
  have hdiv : 2 * r * m + ε = d - 1 := Int.mul_ediv_add_emod (d - 1) (2 * r)
  have hc := two_mul_choose_two m
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    nlinarith
  set c := m * (m - 1) / 2
  set p := (2 + ε) / 2
  set ind : ℤ := if ε = 2 * r - 1 then 1 else 0
  have hind : 0 ≤ ind := by simp only [ind]; split_ifs <;> norm_num
  have hp : ε + 1 ≤ 2 * p := by omega
  rw [← hdiv]
  have hc2 : 4 * r * (2 * r * c) = 4 * r * r * (m * (m - 1)) := by rw [← hc]; ring
  have p1 : 0 ≤ ε * (2 * r - 1 - ε) := mul_nonneg hε0 (by omega)
  have p2 : 2 * r * (ε + 1) ≤ 2 * r * (2 * p) := mul_le_mul_of_nonneg_left hp (by omega)
  have p3 : 0 ≤ r * ind := mul_nonneg (by omega) hind
  have p4 : 0 ≤ r * (m - 1) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- **(lowpi), `α < r`.** For `1 ≤ α < r` and `N = d − 1 ≥ 92 r`: `4 r π_α ≥ N²`. -/
theorem lowpi_lt {r α d : ℤ} (hα : 1 ≤ α) (hαr : α < r) (hN : 92 * r ≤ d - 1) :
    (d - 1) ^ 2 ≤ 4 * r * piOf r α d := by
  have htop := piOf_top_ge (r := r) (d := d) (by omega) hN
  have hmono := piOf_antitone (r := r) (β := α) (d := d) (by omega) (by omega)
    (r - 1 - α).toNat (by omega)
  have e : α + ((r - 1 - α).toNat : ℤ) = r - 1 := by omega
  rw [e] at hmono
  nlinarith

/-- **(lowpi), `α = r`.** -/
theorem lowpi_last {r d : ℤ} (hr : 1 ≤ r) (hN : 92 * r ≤ d - 1) :
    (d - 1) ^ 2 ≤ 4 * r * piLastOf r d :=
  piLastOf_ge hr (by omega)

/-- **Lemma `ver` from the genus.** Let `N = d − 1 ≥ 92 r`, `1 ≤ α ≤ r`, and let `π` be
`π_α(d, r + 1)` (`piOf` for `α < r`, `piLastOf` for `α = r`). If `p_a > π` and (genineq)
holds, then `f i < 3 i r` (`1 ≤ i ≤ 8`), `f i < N/11` (`1 ≤ i ≤ 4`), `f 8 < 8N/35`, and the four
excess conditions `f_{2i} ≥ 5 f_i / 2` (`i = 1, 2, 4`), `f_{16} ≥ 9 f_8 / 4` do not all hold. -/
theorem ver_of_genus (f : ℕ → ℕ) (N r : ℕ) (hr : 0 < r) (hN : 92 * r ≤ N)
    (hsup : ∀ i j, min N (f i + f j) ≤ f (i + j)) (hle : ∀ j, f j ≤ N) (h0 : f 0 = 0)
    (h1 : r ≤ f 1) (J : ℕ) (α : ℤ) (hα : 1 ≤ α) (hαr : α ≤ r) (pa : ℤ)
    (hpa : (pa : ℝ) ≤ ∑ j ∈ Icc 1 J, ((N : ℝ) - f j))
    (hgen : (if α < r then piOf r α (N + 1) else piLastOf r (N + 1)) < pa) :
    (∀ i, 1 ≤ i → i ≤ 8 → f i < 3 * i * r) ∧
    (∀ i, 1 ≤ i → i ≤ 4 → (f i : ℝ) < N / 11) ∧
    (f 8 : ℝ) < 8 * N / 35 ∧
    ¬ (5 * f 1 ≤ 2 * f 2 ∧ 5 * f 2 ≤ 2 * f 4 ∧ 5 * f 4 ≤ 2 * f 8 ∧ 9 * f 8 ≤ 4 * f 16) := by
  have hNz : 92 * (r : ℤ) ≤ ((N : ℤ) + 1) - 1 := by push_cast; omega
  have hlow : ((N : ℤ) + 1 - 1) ^ 2 ≤
      4 * r * (if α < r then piOf r α (N + 1) else piLastOf r (N + 1)) := by
    split_ifs with h
    · exact lowpi_lt hα h hNz
    · exact lowpi_last (by omega) hNz
  have hg : ((N : ℤ)) ^ 2 < 4 * r * pa := by
    have : (0 : ℤ) < 4 * r := by omega
    have := mul_lt_mul_of_pos_left hgen this
    simp only [add_sub_cancel_right] at hlow
    linarith
  have hgR : (N : ℝ) ^ 2 < 4 * r * (pa : ℝ) := by exact_mod_cast hg
  exact ver_numeric f N r hr hN hsup hle h0 J pa hgR hpa h1

end Castelnuovo
