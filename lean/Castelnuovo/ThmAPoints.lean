import Castelnuovo.InvGeneric
import Castelnuovo.ThmBPoints
import Castelnuovo.VeronesePull
import Castelnuovo.IncDegree

/-!
# Theorem A for a symmetric point: the first curve

`eh_large_ranges.tex`, Lemma `lem:twobranches`. Let `Γ` be a symmetric point of degree
`d ≥ 36r + 2` (`r ≥ 4`), with coordinate space `W ∋ 1` of dimension `r + 1`, whose defects add up
to more than `π_r(d, r + 1)`. Then `Γ` lies on a curve of degree at most `3r − 2`:

* if `R = h_Γ(2) − 1 ≤ 3r − 2`, the quadratic inverse theorem applies to `W`;
* otherwise `f₄ < 8r + ⌊r/7⌋`, the quadratic inverse theorem applies to `W²` (the quadratic
  Veronese image), and the curve pulls back with half the degree.
-/

namespace Castelnuovo.ThmAPoints

open Module TauCeti Castelnuovo.PtsA Castelnuovo.Sym

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem sum_Icc_one_eq_range (g : ℕ → ℤ) :
    ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, g j = ∑ j ∈ Finset.range M, g (j + 1)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, sum_Icc_one_eq_range g M]

/-- A sum over `Icc 1 M` of terms vanishing from `n ≤ M` on equals the sum over `range n`. -/
theorem sum_Icc_eq_range (g : ℕ → ℤ) {n M : ℕ} (hnM : n ≤ M) (hg : ∀ j, n < j → g j = 0) :
    ∑ j ∈ Finset.Icc 1 M, g j = ∑ j ∈ Finset.range n, g (j + 1) := by
  rw [sum_Icc_one_eq_range, ← Finset.sum_range_add_sum_Ico _ hnM]
  have hz : ∑ j ∈ Finset.Ico n M, g (j + 1) = 0 :=
    Finset.sum_eq_zero fun j hj => hg _ (by simp only [Finset.mem_Ico] at hj; omega)
  rw [hz, add_zero]

/-- **Lemma `lem:twobranches`**, point form. -/
theorem twoBranches_points [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (W : Submodule k F) (h1 : (1 : F) ∈ W) {r : ℕ}
    (hr : 4 ≤ r) (hW : finrank k W = r + 1) (hd : 36 * r + 2 ≤ finrank k F)
    (hpi : piLastOf r (finrank k F) <
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))) :
    ∃ e, e ≤ 3 * r - 2 ∧ CurveThrough W h1 e := by
  set d := finrank k F with hddef
  set f : ℕ → ℤ := fun j => (finrank k ↥(W ^ j) : ℤ) - 1 with hfdef
  have hf1 : f 1 = r := by
    show (finrank k ↥(W ^ 1) : ℤ) - 1 = r
    rw [pow_one, hW]; push_cast; ring
  have hsup : ∀ i j, min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) := fun i j =>
    ThmBPoints.genineq_of_symmetric hsym h1 i j
  have hle : ∀ j, f j ≤ (d : ℤ) - 1 := by
    intro j
    have := Submodule.finrank_le (W ^ j)
    show (finrank k ↥(W ^ j) : ℤ) - 1 ≤ _
    have : (finrank k ↥(W ^ j) : ℤ) ≤ d := by exact_mod_cast this
    linarith
  have hW2 : W * W = W ^ 2 := (pow_two W).symm
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, finrank k ↥(W * W) = 2 * r + 1 + γ := by
    have h : min ((d : ℤ) - 1) (f 1 + f 1) ≤ f 2 := hsup 1 1
    rw [hf1] at h
    have hf2 : f 2 = (finrank k ↥(W * W) : ℤ) - 1 := by
      show (finrank k ↥(W ^ 2) : ℤ) - 1 = _
      rw [hW2]
    rw [hf2] at h
    refine ⟨finrank k ↥(W * W) - (2 * r + 1), ?_⟩
    have : (2 * r : ℤ) ≤ (finrank k ↥(W * W) : ℤ) - 1 := by
      rcases min_le_iff.mp h with h' | h'
      · push_cast at hd; omega
      · linarith
    omega
  have hf2 : f 2 = 2 * r + γ := by
    show (finrank k ↥(W ^ 2) : ℤ) - 1 = _
    rw [← hW2, hγ]; push_cast; ring
  rcases Nat.lt_or_ge (r + γ) (2 * r - 1) with hR | hR
  · -- first branch
    refine ⟨r + γ, by omega, ?_⟩
    exact Inverse.quadratic_inverse hsym hupt W h1 (by omega) hW hγ (by omega) (by omega)
  · -- second branch: the quadratic Veronese image
    have hsup' : ∀ i j, 1 ≤ i → 1 ≤ j → min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) :=
      fun i j _ _ => hsup i j
    -- the tail of the defects vanishes
    have hge : ∀ j : ℕ, 1 ≤ j → min ((d : ℤ) - 1) (j : ℤ) ≤ f j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rw [hf1]; exact (min_le_right _ _).trans (by push_cast; omega)
      | succ j hj ih =>
        have h := hsup j 1
        rw [hf1] at h
        refine le_trans (le_min (min_le_left _ _) ?_) h
        rcases min_le_iff.mp ih with h' | h'
        · have hr0 : (0 : ℤ) ≤ r := by positivity
          exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by push_cast; omega)
    have hfull : ∀ j, (d : ℤ) - 1 ≤ f (j + d) := by
      intro j
      have h := hge (j + d) (by omega)
      rwa [min_eq_left (by push_cast; omega)] at h
    have hsum : ∑ j ∈ Finset.Icc 1 (4 * d + 3), ((d : ℤ) - 1 - f j) =
        ∑ j ∈ Finset.range d, ((d : ℤ) - finrank k ↥(W ^ (j + 1))) := by
      rw [sum_Icc_eq_range (fun j => (d : ℤ) - 1 - f j) (n := d) (M := 4 * d + 3) (by omega) (fun j hj => by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + d := ⟨j - d, by omega⟩
        have := hfull m; have := hle (m + d)
        show (d : ℤ) - 1 - f (m + d) = 0
        linarith)]
      refine Finset.sum_congr rfl fun j _ => ?_
      show (d : ℤ) - 1 - ((finrank k ↥(W ^ (j + 1)) : ℤ) - 1) = _
      ring
    have hf4 := LargeNum.quartic_lt (f := f) (N := (d : ℤ) - 1) (r := r) (by exact_mod_cast hr)
      (by push_cast; omega) hf1 (by rw [hf2]; push_cast; omega) hsup' hle (A := d) (by omega)
      (by push_cast; omega) (le_of_eq hsum.symm) (by
        have e : (d : ℤ) - 1 + 1 = d := by ring
        rw [e]; exact hpi)
    -- the Veronese image `W²`
    set R := 2 * r + γ with hRdef
    have h1' : (1 : F) ∈ W * W := by simpa using Submodule.mul_mem_mul h1 h1
    have hW4 : (W * W) * (W * W) = W ^ 4 := by rw [hW2, ← pow_add]
    have hf4def : f 4 = (finrank k ↥((W * W) * (W * W)) : ℤ) - 1 := by
      show (finrank k ↥(W ^ 4) : ℤ) - 1 = _
      rw [hW4]
    have hf4R : 2 * (R : ℤ) ≤ f 4 := by
      have h : min ((d : ℤ) - 1) (f 2 + f 2) ≤ f 4 := hsup 2 2
      rw [hf2] at h
      rcases min_le_iff.mp h with h' | h'
      · push_cast at hd hf4; omega
      · push_cast; linarith
    obtain ⟨γ', hγ'⟩ : ∃ γ' : ℕ, finrank k ↥((W * W) * (W * W)) = 2 * R + 1 + γ' :=
      ⟨finrank k ↥((W * W) * (W * W)) - (2 * R + 1), by rw [hf4def] at hf4R; push_cast at hf4R; omega⟩
    obtain ⟨hg1, hg2, hg3, hg4⟩ := LargeNum.thmA_veronese (r := r) (R := R) (f4 := f 4)
      (d := d) (by exact_mod_cast hr) (by push_cast; omega) hf4R hf4 (by exact_mod_cast hd)
    rw [hf4def, hγ'] at hg1 hg2 hg3
    push_cast at hg1 hg2 hg3 hg4
    have hcur := Inverse.quadratic_inverse hsym hupt (W * W) h1' (r := R) (γ := γ')
      (by omega) (by rw [hγ]; omega) hγ' (by omega) (by omega)
    have hlt : 2 * (R + γ') < d := by omega
    refine ⟨(R + γ') / 2, by omega, ?_⟩
    exact VeronesePull.curveThrough_of_sq h1 h1' hcur hlt

open scoped Classical

/-- The Hilbert function of a symmetric point is full from degree `d − 1` on, so the defect sum
over `Icc 1 M` (`M ≥ d`) is the sum over `range d`. -/
theorem sum_Icc_defects [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    {W : Submodule k F} (h1 : (1 : F) ∈ W) {r : ℕ} (hr : 1 ≤ r) (hW : finrank k W = r + 1)
    {M : ℕ} (hM : finrank k F ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, ((finrank k F : ℤ) - 1 - ((finrank k ↥(W ^ j) : ℤ) - 1)) =
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1))) := by
  set d := finrank k F with hddef
  set f : ℕ → ℤ := fun j => (finrank k ↥(W ^ j) : ℤ) - 1 with hfdef
  have hf1 : f 1 = r := by
    show (finrank k ↥(W ^ 1) : ℤ) - 1 = r
    rw [pow_one, hW]; push_cast; ring
  have hsup : ∀ i j, min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) := fun i j =>
    ThmBPoints.genineq_of_symmetric hsym h1 i j
  have hle : ∀ j, f j ≤ (d : ℤ) - 1 := by
    intro j
    have := Submodule.finrank_le (W ^ j)
    show (finrank k ↥(W ^ j) : ℤ) - 1 ≤ _
    have : (finrank k ↥(W ^ j) : ℤ) ≤ d := by exact_mod_cast this
    linarith
  have hge : ∀ j : ℕ, 1 ≤ j → min ((d : ℤ) - 1) (j : ℤ) ≤ f j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [hf1]; exact (min_le_right _ _).trans (by push_cast; omega)
    | succ j hj ih =>
      have h := hsup j 1
      rw [hf1] at h
      refine le_trans (le_min (min_le_left _ _) ?_) h
      rcases min_le_iff.mp ih with h' | h'
      · have hr0 : (0 : ℤ) ≤ r := by positivity
        exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by push_cast; omega)
  rw [sum_Icc_eq_range (fun j => (d : ℤ) - 1 - f j) (n := d) (M := M) hM (fun j hj => by
    have h := hge j (by omega)
    rw [min_eq_left (by push_cast; omega)] at h
    have := hle j
    show (d : ℤ) - 1 - f j = 0
    linarith)]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (d : ℤ) - 1 - ((finrank k ↥(W ^ (j + 1)) : ℤ) - 1) = _
  ring

/-- **The residue criterion** (Proposition `prop:residue`), in the form used for Theorem A: at a
first drop of order `j ≥ 3`, if the symmetric point lies on a curve of degree at most `e` with
`6B_r(e) ≤ (j − 1)e` and `2B_r(e) < d`, then it lies on a curve of degree at most the increment
`s = h_j − h_{j−1}`. (The paper assumes only `4B_r(e) ≤ (j − 1)e`; the stronger `6B_r(e)` holds in
Theorem A, where `j ≥ 13`, and makes the common-support argument of Lemma `terminal` available
without differentiating in the coefficients.) -/
def ResidueCriterion (k : Type) [Field k] : Prop :=
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F], IsSymmetric k F →
    ∀ (W : Submodule k F) (h1 : (1 : F) ∈ W) (r j s e : ℕ), finrank k W = r + 1 → 3 ≤ j →
      finrank k ↥(W ^ j) = finrank k ↥(W ^ (j - 1)) + s → r ≤ s → s + 1 ≤ 2 * r →
      s + 2 ≤ r + (finrank k F - finrank k ↥(W ^ j)) → j * (s + 1) + 1 ≤ finrank k F →
      (s + 1 = 2 * r → r + 2 ≤ finrank k F - finrank k ↥(W ^ j)) →
      CurveThrough W h1 e → 6 * LargeNum.castB r e ≤ ((j : ℤ) - 1) * e →
      2 * LargeNum.castB r e < finrank k F → CurveThrough W h1 s

/-- **Theorem A, point form.** Let `Γ` be a symmetric point of degree `d ≥ 36r + 2` (`r ≥ 4`)
whose defects add up to more than `Π_α = max_{α ≤ β ≤ r} π_β`. Then `Γ` lies on a curve of degree
at most `r + α − 1`. The residue criterion is used only when the first drop `j` has
`je ≥ d` (then `j ≥ 13`) for the curve of Lemma `lem:twobranches`; otherwise Bézout and `(inc)` suffice. -/
theorem thmA_points [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (hres : ResidueCriterion k)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r α : ℕ} (hr : 4 ≤ r) (hα : 1 ≤ α) (hαr : α ≤ r)
    (hW : finrank k W = r + 1) (hd : 36 * r + 2 ≤ finrank k F)
    (hpi : ∀ β : ℕ, α ≤ β → β ≤ r → piAt r β (finrank k F) <
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))) :
    CurveThrough W h1 (r + α - 1) := by
  set d := finrank k F with hddef
  set f : ℕ → ℤ := fun j => (finrank k ↥(W ^ j) : ℤ) - 1 with hfdef
  have hf1 : f 1 = r := by
    show (finrank k ↥(W ^ 1) : ℤ) - 1 = r
    rw [pow_one, hW]; push_cast; ring
  have hsup : ∀ i j, 1 ≤ i → 1 ≤ j → min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) :=
    fun i j _ _ => ThmBPoints.genineq_of_symmetric hsym h1 i j
  have hle : ∀ j, f j ≤ (d : ℤ) - 1 := by
    intro j
    have := Submodule.finrank_le (W ^ j)
    show (finrank k ↥(W ^ j) : ℤ) - 1 ≤ _
    have : (finrank k ↥(W ^ j) : ℤ) ≤ d := by exact_mod_cast this
    linarith
  have hsumI := sum_Icc_defects hsym h1 (r := r) (by omega) hW (M := 4 * d + 3) (by omega)
  -- the first curve
  have hlast := hpi r hαr le_rfl
  simp only [piAt, if_true] at hlast
  obtain ⟨e, he, hcur⟩ := twoBranches_points hsym hupt W h1 hr hW hd hlast
  -- the first drop
  let thr : ℕ → ℤ := fun j => if α = r ∧ j = 2 then 2 * r - 1 else r + α
  have hex : ∃ j, 2 ≤ j ∧ f j - f (j - 1) < thr j := by
    refine ⟨d + 1, by omega, ?_⟩
    have h1' := sum_Icc_defects hsym h1 (r := r) (by omega) hW (M := d) le_rfl
    have hfull : ∀ j, d ≤ j → f j = (d : ℤ) - 1 := by
      intro j hj
      have h := ThmBPoints.genineq_of_symmetric hsym h1 1 (j - 1)
      have := hle j
      -- `f` reaches `d − 1` by degree `d − 1`
      have hge : ∀ i : ℕ, 1 ≤ i → min ((d : ℤ) - 1) (i : ℤ) ≤ f i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => rw [hf1]; exact (min_le_right _ _).trans (by push_cast; omega)
        | succ i hi ih =>
          have h := hsup i 1 hi le_rfl
          rw [hf1] at h
          refine le_trans (le_min (min_le_left _ _) ?_) h
          rcases min_le_iff.mp ih with h' | h'
          · have hr0 : (0 : ℤ) ≤ r := by positivity
            exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by push_cast; omega)
      have h2 := hge j (by omega)
      rw [min_eq_left (by push_cast; omega)] at h2
      linarith
    have e1 := hfull (d + 1) (by omega)
    have e2 := hfull (d + 1 - 1) (by omega)
    rw [e1, e2]
    simp only [thr]
    split_ifs <;> omega
  obtain ⟨j, ⟨hj2, hdrop⟩, hmin'⟩ : ∃ j, (2 ≤ j ∧ f j - f (j - 1) < thr j) ∧
      ∀ i < j, ¬ (2 ≤ i ∧ f i - f (i - 1) < thr i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hmin : ∀ i, 2 ≤ i → i < j → thr i ≤ f i - f (i - 1) := by
    intro i hi hij
    have := hmin' i hij
    push Not at this
    exact this hi
  -- the data of the first drop
  obtain ⟨hrs, hvs, hds, htop⟩ : r ≤ f j - f (j - 1) ∧ f j - f (j - 1) - r + 2 ≤ (d : ℤ) - 1 - f j ∧
      (j : ℤ) * (f j - f (j - 1) + 1) + 1 ≤ (d : ℤ) - 1 + 1 ∧
      (f j - f (j - 1) = 2 * r - 1 → 3 ≤ j ∧ r + 2 ≤ (d : ℤ) - 1 - f j) := by
    rcases eq_or_lt_of_le hαr with hαr' | hαr'
    · subst hαr'
      have hthr : ∀ i, thr i = if i = 2 then 2 * (α : ℤ) - 1 else 2 * α := by
        intro i; simp only [thr, true_and]; split_ifs <;> ring
      obtain ⟨a1, a2, a3, a4⟩ := LargeNum.firstDrop_top (f := f) (N := (d : ℤ) - 1) (r := α)
        (by exact_mod_cast (by omega : 2 ≤ α)) (by push_cast; omega) hf1 hsup hle hj2
        (fun h2 => by have := hmin 2 le_rfl h2; rw [hthr] at this; simpa using this)
        (fun i hi hij => by have := hmin i (by omega) hij; rw [hthr, if_neg (by omega)] at this
                            exact this)
        (by rw [hthr] at hdrop; exact hdrop) (4 * d + 3) (by push_cast; omega)
        (by rw [show (d : ℤ) - 1 + 1 = d by ring, hsumI]; exact hlast)
      exact ⟨a1, a2, a3, fun h => ⟨(a4 h).1, (a4 h).2.2⟩⟩
    · have hpa := hpi α le_rfl hαr
      simp only [piAt, if_neg (by omega : ¬ (α : ℤ) = r)] at hpa
      have hthr : ∀ i, thr i = (r : ℤ) + α := by
        intro i; simp only [thr]; rw [if_neg (by omega)]
      obtain ⟨a1, a2, a3⟩ := LargeNum.firstDrop_lt (f := f) (N := (d : ℤ) - 1) (r := r)
        (α := α) (by exact_mod_cast hα) (by exact_mod_cast hαr') hf1 hsup hle (by push_cast; omega)
        hj2 (fun i hi hij => by have := hmin i hi hij; rwa [hthr] at this)
        (by rwa [hthr] at hdrop) d (by omega)
        (by
          rw [show (d : ℤ) - 1 + 1 = d by ring]
          refine lt_of_lt_of_eq hpa (Finset.sum_congr rfl fun i _ => ?_)
          show _ = (d : ℤ) - 1 - ((finrank k ↥(W ^ (i + 1)) : ℤ) - 1)
          ring)
      refine ⟨a1, a2, a3, fun h => ?_⟩
      rw [hthr] at hdrop
      omega
  -- the increment `s`
  have hsle : f j - f (j - 1) ≤ r + α - 1 := by
    have : thr j ≤ r + α := by simp only [thr]; split_ifs <;> omega
    omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = f j - f (j - 1) := ⟨(f j - f (j - 1)).toNat, by omega⟩
  have hsj : finrank k ↥(W ^ j) = finrank k ↥(W ^ (j - 1)) + s := by
    have : (finrank k ↥(W ^ j) : ℤ) = finrank k ↥(W ^ (j - 1)) + s := by
      rw [hs]; simp only [hfdef]; ring
    exact_mod_cast this
  have hfj : f j = (finrank k ↥(W ^ j) : ℤ) - 1 := rfl
  have hsα : s ≤ r + α - 1 := by omega
  -- a curve of degree at most `s`
  have hcs : CurveThrough W h1 s := by
    rcases Nat.lt_or_ge (j * e) d with hje | hje
    · -- Bézout and `(inc)`
      have hsr : s < 1 + j * (r - 1) := by
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · obtain rfl : j = 2 := by omega
          have : thr 2 ≤ 2 * r - 1 := by
            simp only [thr]
            split_ifs with hc
            · omega
            · have : α ≠ r := fun h => hc ⟨h, trivial⟩
              omega
          omega
        · have : 3 * (r - 1) ≤ j * (r - 1) := Nat.mul_le_mul_right _ hj3
          omega
      exact IncDegree.curveThrough_le_increment (UPT.incBound_of_upt hupt) W h1
        (by omega) hW hj2 hsj hsr hcur hje
    · -- the residue criterion
      have hj13 : 13 ≤ j := by
        by_contra h13; push Not at h13
        have : j * e ≤ 12 * (3 * r - 2) := Nat.mul_le_mul (by omega) he
        omega
      have hB := LargeNum.castB_le (r := r) (e := e) (by exact_mod_cast (by omega : 2 ≤ r))
        (by positivity) (by push_cast; omega)
      have hB0 : 0 ≤ LargeNum.castB r e := by
        unfold LargeNum.castB
        exact Finset.sum_nonneg fun i _ => le_max_left _ _
      have hB1 : 6 * LargeNum.castB r e ≤ ((j : ℤ) - 1) * e := by
        have : (12 : ℤ) ≤ (j : ℤ) - 1 := by push_cast; omega
        have he0 : (0 : ℤ) ≤ e := by positivity
        nlinarith
      have hB2 : 2 * LargeNum.castB r e < d := by
        have : (e : ℤ) ≤ 3 * r - 2 := by push_cast; omega
        push_cast at hd
        omega
      exact hres F hsym W h1 r j s e hW (by omega) hsj (by omega) (by omega)
        (by have := Submodule.finrank_le (W ^ j); omega) (by
          have : (j : ℤ) * (s + 1) + 1 ≤ d := by rw [hs]; linarith
          exact_mod_cast this)
        (fun h => by
          have := Submodule.finrank_le (W ^ j)
          have h' := (htop (by omega)).2
          omega)
        hcur hB1 hB2
  exact PtsB.curveThrough_mono hcs (by omega)

end Castelnuovo.ThmAPoints
