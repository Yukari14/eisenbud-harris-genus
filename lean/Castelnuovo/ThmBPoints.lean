import Castelnuovo.DefectBound
import Castelnuovo.LargeNumerics

/-!
# Theorem B for a symmetric point, range (ii) with `d ≥ 4r + 3α + 1`

`eh_large_ranges.tex`, proof of Theorem B. Let `Γ` be a symmetric point of degree `d`, with
coordinate space `W ∋ 1` of dimension `r + 1`, and suppose the Eisenbud–Harris sum of its defects
`∑_j (d − h_Γ(j))` exceeds `π_α(d, r + 1)`. In range (ii) (`r ≥ 22α`) with `d ≥ 4r + 3α + 1`:

* the excess `γ = h_Γ(2) − 2r − 1` satisfies `0 ≤ γ ≤ 2α − 1` (Lemma `lem:gammabound`);
* part (A) of the point theorem gives a curve through `Γ` of degree `r + γ`;
* the defect bound in every degree (`DefectBound`) lowers its degree to `r + α − 1`.

Only the uniform position theorem is assumed.
-/

namespace Castelnuovo.ThmBPoints

open Module TauCeti Castelnuovo.PtsA Castelnuovo.Sym

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The superadditivity `(genineq)` of `f_j = h_Γ(j) − 1` at a symmetric point. -/
theorem genineq_of_symmetric [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    {W : Submodule k F} (h1 : (1 : F) ∈ W) (i j : ℕ) :
    min ((finrank k F : ℤ) - 1) (((finrank k ↥(W ^ i) : ℤ) - 1) + ((finrank k ↥(W ^ j) : ℤ) - 1))
      ≤ (finrank k ↥(W ^ (i + j)) : ℤ) - 1 := by
  haveI : Algebra.IsSeparable k F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hne : ∀ m : ℕ, W ^ m ≠ ⊥ := by
    intro m h0
    have : (1 : F) ∈ W ^ m := by
      have : (1 : Submodule k F) ≤ W ^ m := by
        calc (1 : Submodule k F) = 1 ^ m := (one_pow m).symm
          _ ≤ W ^ m := pow_le_pow_left' (Submodule.one_le.mpr h1) m
      exact this (Submodule.one_le.mp le_rfl)
    rw [h0] at this
    exact one_ne_zero ((Submodule.mem_bot k).mp this)
  have h := finrank_mul_ge_of_symmetric hsym (hne i) (hne j)
  rw [← pow_add] at h
  have hpos : 1 ≤ finrank k ↥(W ^ i) := Submodule.one_le_finrank_iff.mpr (hne i)
  have hpos' : 1 ≤ finrank k ↥(W ^ j) := Submodule.one_le_finrank_iff.mpr (hne j)
  rcases min_le_iff.mp h with h' | h'
  · have : ((finrank k F : ℕ) : ℤ) ≤ (finrank k ↥(W ^ (i + j)) : ℤ) := by exact_mod_cast h'
    exact (min_le_left _ _).trans (by linarith)
  · have : ((finrank k ↥(W ^ i) + finrank k ↥(W ^ j) - 1 : ℕ) : ℤ) ≤
        (finrank k ↥(W ^ (i + j)) : ℤ) := by exact_mod_cast h'
    push_cast [Nat.cast_sub (by omega : 1 ≤ finrank k ↥(W ^ i) + finrank k ↥(W ^ j))] at this
    exact (min_le_right _ _).trans (by linarith)

/-- **Theorem B, point form, range (ii) with `d ≥ 4r + 3α + 1`.** -/
theorem thmB_points_A [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (W : Submodule k F) (h1 : (1 : F) ∈ W) {r α : ℕ}
    (hα : 1 ≤ α) (hr : 22 * α ≤ r) (hW : finrank k W = r + 1)
    (hd : 4 * r + 3 * α + 1 ≤ finrank k F)
    (hpi : piOf r α (finrank k F) <
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))) :
    CurveThrough W h1 (r + α - 1) := by
  set d := finrank k F with hddef
  set f : ℕ → ℤ := fun j => (finrank k ↥(W ^ j) : ℤ) - 1 with hfdef
  have hf1 : f 1 = r := by
    show (finrank k ↥(W ^ 1) : ℤ) - 1 = r
    rw [pow_one, hW]; push_cast; ring
  have hsup : ∀ i j, min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) := fun i j =>
    genineq_of_symmetric hsym h1 i j
  have hle : ∀ j, f j ≤ (d : ℤ) - 1 := by
    intro j
    have := Submodule.finrank_le (W ^ j)
    simp only [hfdef]
    have : (finrank k ↥(W ^ j) : ℤ) ≤ d := by exact_mod_cast this
    linarith
  have hW2 : W * W = W ^ 2 := (pow_two W).symm
  -- the excess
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
  -- `γ ≤ 2α − 1`
  have hγα : γ + 1 ≤ 2 * α := by
    by_contra hcon
    push Not at hcon
    have hgr := growth (f := f) (N := (d : ℤ) - 1) (r := r) (α := α) (by positivity)
      (by positivity) hf1 (by rw [hf2]; push_cast; omega) (fun i _ => hsup i 2)
    have hsum : ∑ j ∈ Finset.range d, ((d : ℤ) - finrank k ↥(W ^ (j + 1))) ≤ piOf r α d := by
      rw [piOf_eq_sum (by positivity) (by push_cast; omega) (by push_cast; omega) d le_rfl]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := defect_le_w (f := f) (N := (d : ℤ) - 1) (r := r) (by positivity)
        (hgr (j + 1) (by omega))
      have e1 : (d : ℤ) - 1 - f (j + 1) = (d : ℤ) - finrank k ↥(W ^ (j + 1)) := by
        show (d : ℤ) - 1 - ((finrank k ↥(W ^ (j + 1)) : ℤ) - 1) = _
        ring
      have e2 : (((j + 1 : ℕ) : ℤ) * ((r : ℤ) + α) - ((d : ℤ) - 1 + 1)) =
          ((j : ℤ) + 1) * ((r : ℤ) + α) - d := by push_cast; ring
      rw [e1, e2] at h
      exact h
    linarith
  -- part (A) of the point theorem
  obtain ⟨hA, hdA, -⟩ := LargeNum.thmB_range_ii_A (r := r) (α := α) (d := d) (γ := γ)
    (by exact_mod_cast hα) (by exact_mod_cast hr) (by positivity) (by push_cast; omega)
    (by exact_mod_cast hd)
  have hcur := UPT.pts_A_of_upt hsym hupt W h1 (r := r) (γ := γ) (by omega) hW hγ
    (by exact_mod_cast hA) (by
      have : ((4 * r + 1 + (3 * γ + 1) / 2 : ℕ) : ℤ) ≤ d := by
        push_cast
        have e : (((3 * γ + 1) / 2 : ℕ) : ℤ) = (3 * (γ : ℤ) + 1) / 2 := by push_cast; rfl
        omega
      exact_mod_cast this)
  exact DefectBound.curveThrough_of_pi hsym hupt W h1 (by omega) hW (β := γ) (by omega) hcur
    (by omega) (by omega) hpi

end Castelnuovo.ThmBPoints
