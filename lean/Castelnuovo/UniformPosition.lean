import Mathlib
import Castelnuovo.Reduction

/-!
# Uniform position, superadditivity, and the first step of the genus theorem

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Section 8, inequality (genineq) and
the first paragraph of "The range `r ≥ 81α`".

*Uniform position* (the classical monodromy input, stated as a hypothesis): for every `i`, any
`h_Γ(i)` of the points impose independent conditions on forms of degree `i`; equivalently the
evaluation space of degree `i` forms separates `h_Γ(i) − 1` points.

Consequences proved here:
* superadditivity `h_Γ(i + j) ≥ min(d, h_Γ(i) + h_Γ(j) − 1)` (this is (genineq) with
  `f_j = h_Γ(j) − 1`);
* if the quadratic excess is large, `h_Γ(2) ≥ 2r + 1 + 2α`, then every defect
  `d − h_Γ(j)` is at most `w(α, j(r + α) − d)`, hence `p_a ≤ π_α`. In the paper this rules out
  `γ ≥ 2α` under the hypothesis `p_a > π_α`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open MvPolynomial

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- Uniform position of the points: degree `i` forms separate `h_Γ(i) − 1` points, for all `i`. -/
def UniformPosition (pts : ι → σ → K) : Prop :=
  ∀ i, Separates (pointForms pts i) (hilbertPts pts i - 1)

theorem pointForms_add (pts : ι → σ → K) (i j : ℕ) :
    pointForms pts (i + j) = pointForms pts i * pointForms pts j := by
  rw [pointForms_eq_pow, pointForms_eq_pow pts i, pointForms_eq_pow pts j, pow_add]

theorem hilbertPts_pos (pts : ι → σ → K) (hd : 1 ≤ Fintype.card ι) (hU : UniformPosition pts)
    (i : ℕ) : 1 ≤ hilbertPts pts i := by
  have h := (hU i).finrank_ge
  rw [← hilbertPts] at h
  omega

/-- **Superadditivity (genineq).** -/
theorem hilbertPts_superadd {pts : ι → σ → K} (hd : 1 ≤ Fintype.card ι)
    (hU : UniformPosition pts) (i j : ℕ) :
    min (Fintype.card ι) (hilbertPts pts i + hilbertPts pts j - 1) ≤ hilbertPts pts (i + j) := by
  have h := finrank_mul_ge (hU i) (hU j)
  rw [← pointForms_add] at h
  have hi := hilbertPts_pos pts hd hU i
  have hj := hilbertPts_pos pts hd hU j
  have : hilbertPts pts i - 1 + (hilbertPts pts j - 1) + 1 =
      hilbertPts pts i + hilbertPts pts j - 1 := by omega
  rw [this] at h
  exact h

/-- Growth of a sequence with `f₁ = r`, `f₂ ≥ 2r + 2α`, `f_{i+2} ≥ min(N, f_i + f₂)`:
`f_j ≥ min(N, j r + 2α⌊j/2⌋)` for `j ≥ 1`. -/
theorem growth {f : ℕ → ℤ} {N r α : ℤ} (hr : 0 ≤ r) (hα : 0 ≤ α) (h1 : f 1 = r)
    (h2 : 2 * r + 2 * α ≤ f 2) (hrec : ∀ i, 1 ≤ i → min N (f i + f 2) ≤ f (i + 2)) :
    ∀ j, 1 ≤ j → min N (j * r + 2 * α * ((j / 2 : ℕ) : ℤ)) ≤ f j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · simp [h1]
      · refine (min_le_right _ _).trans ?_
        norm_num
        linarith
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have hi := ih i (by omega) (by omega)
      have hstep := hrec i (by omega)
      have hdiv : ((i + 2) / 2 : ℕ) = i / 2 + 1 := by omega
      rw [hdiv]
      set g := (i : ℤ) * r + 2 * α * ((i / 2 : ℕ) : ℤ)
      have hg : ((i + 2 : ℕ) : ℤ) * r + 2 * α * (((i / 2 + 1 : ℕ)) : ℤ) = g + 2 * r + 2 * α := by
        simp only [g]; push_cast; ring
      rw [hg]
      refine le_trans ?_ hstep
      rcases le_or_gt N (f i) with hNf | hNf
      · have : N ≤ f i + f 2 := by linarith
        rw [min_eq_left this]
        exact min_le_left _ _
      · have hgi : g ≤ f i := by
          rcases min_le_iff.1 hi with h | h
          · exact absurd h (not_le.2 hNf)
          · exact h
        exact min_le_min_left _ (by linarith)

/-- Defect bound from the growth bound: `N − f_j ≤ w(α, j(r + α) − (N + 1))`. -/
theorem defect_le_w {f : ℕ → ℤ} {N r α : ℤ} (hα : 0 ≤ α) {j : ℕ}
    (hj : min N (j * r + 2 * α * ((j / 2 : ℕ) : ℤ)) ≤ f j) :
    N - f j ≤ wTerm α (j * (r + α) - (N + 1)) := by
  have hw0 : 0 ≤ wTerm α (j * (r + α) - (N + 1)) := le_max_left _ _
  have hw1 : α - 1 - (j * (r + α) - (N + 1)) ≤ wTerm α (j * (r + α) - (N + 1)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hfl : (j : ℤ) - 1 ≤ 2 * ((j / 2 : ℕ) : ℤ) := by omega
  have hfl' : α * ((j : ℤ) - 1) ≤ α * (2 * ((j / 2 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left hfl hα
  rcases min_le_iff.1 hj with h | h
  · linarith
  · nlinarith

/-- **First step of the genus theorem.** Under uniform position, if the hyperplane section
spans `ℙ^r` (`h_Γ(1) = r + 1`) and has quadratic excess at least `2α`
(`h_Γ(2) ≥ 2r + 1 + 2α`), then `p_a ≤ π_α`. -/
theorem genus_le_pi_of_large_excess {I : Ideal (MvPolynomial σ K)} {pts : ι → σ → K}
    (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) (hd : 1 ≤ Fintype.card ι) (hU : UniformPosition pts)
    {r α : ℕ} (hαr : α < r) (hspan : hilbertPts pts 1 = r + 1)
    (hexc : 2 * r + 1 + 2 * α ≤ hilbertPts pts 2)
    {m : ℕ} {ε : ℤ} (hε0 : 0 ≤ ε) (hε : ε < r + α)
    (hdec : (Fintype.card ι : ℤ) - 1 = m * ((r : ℤ) + α) + ε)
    {J : ℕ} (hJ : m + 1 ≤ J) {g : ℤ}
    (hP : (hilbertFn I J : ℤ) = Fintype.card ι * J + 1 - g) :
    g ≤ piFormula r α m ε := by
  set d := Fintype.card ι
  set f : ℕ → ℤ := fun j => (hilbertPts pts j : ℤ) - 1
  have h1 : f 1 = r := by simp [f, hspan]
  have h2 : 2 * (r : ℤ) + 2 * α ≤ f 2 := by
    simp only [f]; have : ((2 * r + 1 + 2 * α : ℕ) : ℤ) ≤ hilbertPts pts 2 := by exact_mod_cast hexc
    push_cast at this; linarith
  have hrec : ∀ i, 1 ≤ i → min ((d : ℤ) - 1) (f i + f 2) ≤ f (i + 2) := by
    intro i _
    have h := hilbertPts_superadd hd hU i 2
    have hi := hilbertPts_pos pts hd hU i
    have h2' := hilbertPts_pos pts hd hU 2
    simp only [f]
    omega
  have hgrow := growth (N := (d : ℤ) - 1) (Nat.cast_nonneg r) (Nat.cast_nonneg α) h1 h2 hrec
  refine genus_le_pi hI hℓ1 hℓ0 hnzd hd (by positivity) (by exact_mod_cast hαr) hε0 hε hdec hJ hP ?_
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
  have := defect_le_w (Nat.cast_nonneg α) (hgrow i hi1)
  simp only [f] at this
  have e : ((d : ℤ) - 1 + 1) = d := by ring
  rw [e] at this
  linarith

end Castelnuovo
