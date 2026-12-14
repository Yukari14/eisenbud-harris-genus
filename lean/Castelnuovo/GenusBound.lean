import Mathlib
import Castelnuovo.Separation

/-!
# Castelnuovo's genus bound, Hilbert-function form

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Section 1, inequality (inc) and
the bound `p_a(Y) ≤ B_r(e) = Σ_{i≥1} (e − 1 − i(r − 1))₊`.

Setting. `I` is an ideal of `K[x_σ]` (the ideal of a curve `C ⊂ ℙ^n`, `n + 1 = #σ`), `ℓ` a
linear form that is a non-zero-divisor modulo `I` (a hyperplane not containing `C`), and
`pts : ι → (σ → K)` a finite family of points on which `I` and `ℓ` vanish (the hyperplane
section `Γ = C ∩ H`). The Hilbert function `h_I(j)` is the dimension of the image of the forms
of degree `j` in `K[x]/I`, and `h_Γ(j)` the rank of evaluation of degree `j` forms on `Γ`.

Proved here, without further input:
* `h_I(j+1) ≥ h_I(j) + h_Γ(j+1)` (first inequality of (inc));
* if the linear forms separate `r` points of `Γ` (linear general position in `H ≅ ℙ^r`), then
  `h_Γ(j) ≥ min(d, j r + 1)` (second inequality of (inc));
* hence, if `h_I(j) = d j + 1 − g`, then `g ≤ Σ_{i=1}^{j} (d − 1 − i r)₊`: Castelnuovo's bound.

The classical geometric inputs are the hypotheses: the Hilbert polynomial `d j + 1 − p_a` of a
curve, that a general hyperplane section consists of `d` distinct points, and their linear
general position (uniform position / general position lemma in characteristic zero).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open MvPolynomial Submodule Module

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]

/-! ### Hilbert functions -/

/-- Evaluation of polynomials at the points `pts`. -/
noncomputable def evalPts (pts : ι → σ → K) : MvPolynomial σ K →ₐ[K] (ι → K) :=
  AlgHom.pi fun i => MvPolynomial.aeval (pts i)

/-- Image of the degree `j` forms in `K[x]/I`. -/
noncomputable def gradedPiece (I : Ideal (MvPolynomial σ K)) (j : ℕ) : Submodule K (MvPolynomial σ K ⧸ I) :=
  (homogeneousSubmodule σ K j).map (Ideal.Quotient.mkₐ K I).toLinearMap

instance (I : Ideal (MvPolynomial σ K)) (j : ℕ) : FiniteDimensional K (gradedPiece I j) := by
  exact Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg σ K j).map _)

/-- The Hilbert function `h_I(j)`. -/
noncomputable def hilbertFn (I : Ideal (MvPolynomial σ K)) (j : ℕ) : ℕ :=
  finrank K (gradedPiece I j)

/-- Evaluations of the degree `j` forms at the points. -/
noncomputable def pointForms (pts : ι → σ → K) (j : ℕ) : Submodule K (ι → K) :=
  (homogeneousSubmodule σ K j).map (evalPts pts).toLinearMap

/-- `h_Γ(j)`: the rank of evaluation of degree `j` forms on the points. -/
noncomputable def hilbertPts (pts : ι → σ → K) (j : ℕ) : ℕ := finrank K (pointForms pts j)

/-- The forms of degree `j` restrict to the `j`-th power of the linear forms: `W^j`. -/
theorem pointForms_eq_pow (pts : ι → σ → K) (j : ℕ) :
    pointForms pts j = pointForms pts 1 ^ j := by
  rw [pointForms, pointForms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]

/-- **Castelnuovo's lemma.** Points in linear general position in `ℙ^r` impose at least
`min(d, j r + 1)` conditions on forms of degree `j`. -/
theorem hilbertPts_ge (pts : ι → σ → K) {r : ℕ} (hW : Separates (pointForms pts 1) r)
    (j : ℕ) : min (Fintype.card ι) (j * r + 1) ≤ hilbertPts pts j := by
  rw [hilbertPts, pointForms_eq_pow]
  exact (hW.pow j).finrank_ge

section Section

variable {I : Ideal (MvPolynomial σ K)} {pts : ι → σ → K}

/-- Evaluation at the points, on `K[x]/I`. -/
noncomputable def evalQuot (hI : ∀ f ∈ I, evalPts pts f = 0) :
    (MvPolynomial σ K ⧸ I) →ₐ[K] (ι → K) :=
  Ideal.Quotient.liftₐ I (evalPts pts) hI

theorem map_gradedPiece_evalQuot (hI : ∀ f ∈ I, evalPts pts f = 0) (j : ℕ) :
    (gradedPiece I j).map (evalQuot hI).toLinearMap = pointForms pts j := by
  rw [gradedPiece, pointForms, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap, evalQuot,
    Ideal.Quotient.liftₐ_comp]

/-- `h_I(j) ≥ h_Γ(j)`. -/
theorem hilbertPts_le_hilbertFn (hI : ∀ f ∈ I, evalPts pts f = 0) (j : ℕ) :
    hilbertPts pts j ≤ hilbertFn I j := by
  rw [hilbertPts, hilbertFn, ← map_gradedPiece_evalQuot hI]
  exact Submodule.finrank_map_le _ _

/-- **First inequality of (inc).** If `ℓ` is a linear form, a non-zero-divisor modulo `I`, and
`I`, `ℓ` vanish at the points, then `h_I(j+1) ≥ h_I(j) + h_Γ(j+1)`. -/
theorem hilbertFn_step (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) (j : ℕ) :
    hilbertFn I j + hilbertPts pts (j + 1) ≤ hilbertFn I (j + 1) := by
  set q := Ideal.Quotient.mkₐ K I
  set e := (evalQuot hI).toLinearMap
  set M := gradedPiece I (j + 1)
  set mulℓ := LinearMap.mulLeft K (q ℓ)
  set M' := (gradedPiece I j).map mulℓ
  -- multiplication by `ℓ` is injective modulo `I`
  have hinj : Function.Injective mulℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : Ideal.Quotient.mk I (ℓ * f) = 0 := by
      rw [map_mul]; simpa [mulℓ, q] using hy
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hnzd f (Ideal.Quotient.eq_zero_iff_mem.1 this))
  have hM' : finrank K M' = hilbertFn I j :=
    ((Submodule.equivMapOfInjective _ hinj _).finrank_eq).symm
  -- `ℓ · (degree j) ⊆ degree j+1`, and it is killed by evaluation
  have hM'M : M' ≤ M := by
    rintro _ ⟨y, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨ℓ * f, ?_, by simp [mulℓ, q, map_mul]⟩
    have := (mem_homogeneousSubmodule 1 ℓ).1 hℓ1
    have := this.mul ((mem_homogeneousSubmodule j f).1 hf)
    rw [add_comm] at this
    exact (mem_homogeneousSubmodule (j + 1) _).2 this
  have hM'ker : M' ≤ LinearMap.ker e := by
    rintro _ ⟨y, _, rfl⟩
    rw [LinearMap.mem_ker]
    have hℓ0' : evalQuot hI (q ℓ) = 0 := by
      rw [← AlgHom.comp_apply, evalQuot, Ideal.Quotient.liftₐ_comp]; exact hℓ0
    simp only [mulℓ, e, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, hℓ0',
      zero_mul]
  -- rank–nullity on `M`
  have hrn := LinearMap.finrank_range_add_finrank_ker (e.domRestrict M)
  rw [LinearMap.range_domRestrict, map_gradedPiece_evalQuot hI, LinearMap.ker_domRestrict] at hrn
  have hle : finrank K M' ≤ finrank K ((LinearMap.ker e).comap M.subtype) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hM'M).finrank_eq]
    exact Submodule.finrank_mono (Submodule.comap_mono (le_inf hM'M hM'ker |>.trans inf_le_right))
  rw [hilbertPts]
  show hilbertFn I j + finrank K (pointForms pts (j + 1)) ≤ finrank K M
  omega

/-- Summing the step: `h_I(j) ≥ Σ_{i ≤ j} h_Γ(i)`. -/
theorem hilbertFn_ge_sum (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) :
    ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), hilbertPts pts i ≤ hilbertFn I j
  | 0 => by simpa using hilbertPts_le_hilbertFn hI 0
  | j + 1 => by
    rw [Finset.sum_range_succ]
    have := hilbertFn_ge_sum hI hℓ1 hℓ0 hnzd j
    have := hilbertFn_step hI hℓ1 hℓ0 hnzd j
    omega

/-- **Castelnuovo's bound.** Suppose `d ≥ 1` points of the hyperplane section are in linear
general position in `ℙ^r` (the linear forms separate `r` of them), `ℓ` is a non-zero-divisor
modulo `I`, and `h_I(j) = d j + 1 − g`. Then `g ≤ Σ_{i=1}^{j} (d − 1 − i r)₊`. -/
theorem castelnuovo_bound (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) {r : ℕ} (hW : Separates (pointForms pts 1) r)
    (hd : 1 ≤ Fintype.card ι) {j : ℕ} {g : ℤ}
    (hP : (hilbertFn I j : ℤ) = Fintype.card ι * j + 1 - g) :
    g ≤ ∑ i ∈ Finset.Icc 1 j, ((Fintype.card ι - (i * r + 1) : ℕ) : ℤ) := by
  set d := Fintype.card ι
  have hsum := hilbertFn_ge_sum hI hℓ1 hℓ0 hnzd j
  have hterm : ∀ i ∈ Finset.range (j + 1), min d (i * r + 1) ≤ hilbertPts pts i :=
    fun i _ => hilbertPts_ge pts hW i
  have hlow := (Finset.sum_le_sum hterm).trans hsum
  -- split off `i = 0` and compare termwise
  have hsplit : ∑ i ∈ Finset.range (j + 1), min d (i * r + 1) =
      1 + ∑ i ∈ Finset.Icc 1 j, min d (i * r + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), zero_mul, zero_add,
      Nat.min_eq_right hd]
    rfl
  have hpair : ∀ i ∈ Finset.Icc 1 j,
      ((d - (i * r + 1) : ℕ) : ℤ) = d - (min d (i * r + 1) : ℕ) := by
    intro i _
    rcases le_total d (i * r + 1) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.min_eq_left h]; simp
    · rw [Nat.min_eq_right h, Nat.cast_sub h]
  rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  have hlowZ : ((1 + ∑ i ∈ Finset.Icc 1 j, min d (i * r + 1) : ℕ) : ℤ) ≤ hilbertFn I j := by
    rw [← hsplit]; exact_mod_cast hlow
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at hlowZ
  linarith

/-- `h_Γ(0) ≥ 1` as soon as there is a point. -/
theorem hilbertPts_zero_ge (pts : ι → σ → K) (hd : 1 ≤ Fintype.card ι) :
    1 ≤ hilbertPts pts 0 := by
  have h := (separates_one (K := K) (ι := ι)).finrank_ge
  rw [hilbertPts, pointForms_eq_pow, pow_zero]
  simpa [Nat.min_eq_right hd] using h

/-- **Genus bounded by the defects of the hyperplane section.** If `h_I(j) = d j + 1 − g` then
`g ≤ Σ_{i=1}^{j} (d − h_Γ(i))`. -/
theorem genus_le_sum_defect (hI : ∀ f ∈ I, evalPts pts f = 0) {ℓ : MvPolynomial σ K}
    (hℓ1 : ℓ ∈ homogeneousSubmodule σ K 1) (hℓ0 : evalPts pts ℓ = 0)
    (hnzd : ∀ f, ℓ * f ∈ I → f ∈ I) (hd : 1 ≤ Fintype.card ι) {j : ℕ} {g : ℤ}
    (hP : (hilbertFn I j : ℤ) = Fintype.card ι * j + 1 - g) :
    g ≤ ∑ i ∈ Finset.Icc 1 j, ((Fintype.card ι : ℤ) - hilbertPts pts i) := by
  have hsum := hilbertFn_ge_sum hI hℓ1 hℓ0 hnzd j
  have h0 := hilbertPts_zero_ge pts hd
  have hsplit : ∑ i ∈ Finset.range (j + 1), hilbertPts pts i =
      hilbertPts pts 0 + ∑ i ∈ Finset.Icc 1 j, hilbertPts pts i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rfl
  rw [hsplit] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hZ : ((hilbertPts pts 0 + ∑ i ∈ Finset.Icc 1 j, hilbertPts pts i : ℕ) : ℤ) ≤
      hilbertFn I j := by exact_mod_cast hsum
  rw [Nat.cast_add, Nat.cast_sum] at hZ
  have h0' : (1 : ℤ) ≤ hilbertPts pts 0 := by exact_mod_cast h0
  linarith

end Section

end Castelnuovo
