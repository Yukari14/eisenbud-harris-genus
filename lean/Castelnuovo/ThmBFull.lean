import Castelnuovo.ThmBPoints
import Castelnuovo.PtsCMain

/-!
# Theorem B for a symmetric point, both ranges

`eh_large_ranges.tex`, proof of Theorem B. Let `Γ` be a symmetric point of degree `d`, with
coordinate space `W ∋ 1` of dimension `r + 1`, whose Eisenbud–Harris sum of defects exceeds
`π_α(d, r + 1)`, in range (i) (`r ≥ 81α`, `d ≥ 2r + 2α + 1`) or range (ii) (`r ≥ 22α`,
`d ≥ 2r + 11α`). With `γ = h_Γ(2) − 2r − 1`:

* Lemma `lem:gammabound` (`LargeNum.excess_sum_b/c/d` and `growth`): `γ ≤ 2α − 1`, `γ ≤ α − 1`
  if `d ≤ 3r + α + 1`, `2γ < 3α` if `d ≤ 4r + 3α`, and `d ≥ 3r + 2γ − α + 2` if `γ ≥ α`;
* `γ = 0`: part (C) of the point theorem at level `b = 2` (`PtsC.pts_C_zero`);
* `γ ≥ 1`: part (C) (range (i), and range (ii) with `d ≤ 4r + 3α`), or Theorem B with part (A)
  (`ThmBPoints.thmB_points_A`, range (ii) with `d ≥ 4r + 3α + 1`);
* the defect bound in every degree (`DefectBound.curveThrough_of_pi`) lowers the degree
  `r + γ` to `r + α − 1`.

Only the uniform position theorem is assumed.
-/

namespace Castelnuovo.ThmBFull

open Module TauCeti Castelnuovo.PtsA Castelnuovo.Sym

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The constant `B` of part (C), in integers. -/
theorem BB_cast {r γ : ℕ} (hd : 2 * r + 2 * γ + 3 ≤ finrank k F) :
    (PtsC.BB k F r γ : ℤ) = LargeNum.bFloor γ ((finrank k F : ℤ) - 2 * r - 1 - γ) := by
  unfold PtsC.BB LargeNum.bFloor
  have e : ((finrank k F - 2 * r - 1 - γ : ℕ) : ℤ) = (finrank k F : ℤ) - 2 * r - 1 - γ := by
    omega
  push_cast
  rw [e]

/-- **Theorem B, point form.** -/
theorem thmB_points [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (W : Submodule k F) (h1 : (1 : F) ∈ W) {r α : ℕ}
    (hα : 1 ≤ α) (hαr : α < r) (hW : finrank k W = r + 1)
    (hrange : (81 * α ≤ r ∧ 2 * r + 2 * α + 1 ≤ finrank k F) ∨
      (22 * α ≤ r ∧ 2 * r + 11 * α ≤ finrank k F))
    (hpi : piOf r α (finrank k F) <
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))) :
    CurveThrough W h1 (r + α - 1) := by
  -- range (ii) with `d ≥ 4r + 3α + 1`
  by_cases hA : 22 * α ≤ r ∧ 4 * r + 3 * α + 1 ≤ finrank k F
  · exact ThmBPoints.thmB_points_A hsym hupt W h1 hα hA.1 hW hA.2 hpi
  set d := finrank k F with hddef
  have hd0 : 2 * r + 2 * α + 1 ≤ d := by rcases hrange with h | h <;> omega
  have hr22 : 22 * α ≤ r := by rcases hrange with h | h <;> omega
  set f : ℕ → ℤ := fun j => (finrank k ↥(W ^ j) : ℤ) - 1 with hfdef
  have hf1 : f 1 = r := by
    show (finrank k ↥(W ^ 1) : ℤ) - 1 = r
    rw [pow_one, hW]; push_cast; ring
  have hsup : ∀ i j, min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) := fun i j =>
    ThmBPoints.genineq_of_symmetric hsym h1 i j
  have hsup' : ∀ i j, 1 ≤ i → 1 ≤ j → min ((d : ℤ) - 1) (f i + f j) ≤ f (i + j) :=
    fun i j _ _ => hsup i j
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
      · omega
      · linarith
    omega
  have hf2 : f 2 = 2 * r + γ := by
    show (finrank k ↥(W ^ 2) : ℤ) - 1 = _
    rw [← hW2, hγ]; push_cast; ring
  -- a sum of defects at most `π_α` contradicts `hpi`
  have hsumN : ∑ j ∈ Finset.range d, ((d : ℤ) - 1 - f (j + 1)) =
      ∑ j ∈ Finset.range d, ((d : ℤ) - finrank k ↥(W ^ (j + 1))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hfdef]; ring
  have key : ∑ j ∈ Finset.range d, ((d : ℤ) - 1 - f (j + 1)) ≤ piOf r α (((d : ℤ) - 1) + 1) →
      False := by
    intro h
    rw [sub_add_cancel, hsumN] at h
    linarith
  -- Lemma `lem:gammabound`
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
  have hb : d ≤ 3 * r + α + 1 → γ + 1 ≤ α := by
    intro hd'
    by_contra hc
    exact key (LargeNum.excess_sum_b (f := f) (N := (d : ℤ) - 1) (r := r) (α := α)
      (by positivity) (by exact_mod_cast hαr) (by push_cast; omega) hf1 hsup' hle
      (by rw [hf2]; push_cast; omega) d (by omega) (by omega) (by omega))
  have hc : d ≤ 4 * r + 3 * α → 2 * γ < 3 * α := by
    intro hd'
    by_contra hc
    exact key (LargeNum.excess_sum_c (f := f) (N := (d : ℤ) - 1) (r := r) (α := α)
      (by positivity) (by exact_mod_cast hαr) (by push_cast; omega) hf1 hsup' hle
      (γ := γ) (by rw [hf2]) (by push_cast; omega) d (by omega) (by omega) (by omega))
  have hdd : α ≤ γ → 3 * r + 2 * γ + 2 ≤ d + α := by
    intro hαγ
    by_contra hc
    exact key (LargeNum.excess_sum_d (f := f) (N := (d : ℤ) - 1) (r := r) (α := α)
      (by positivity) (by exact_mod_cast hαr) hf1 hsup' hle (γ := γ) (by rw [hf2])
      (by exact_mod_cast hαγ) (by push_cast; omega) d (by omega) (by omega) (by omega))
  -- a curve of degree `r + γ`
  have hcur : CurveThrough W h1 (r + γ) := by
    rcases Nat.eq_zero_or_pos γ with h0 | hγ1
    · subst h0
      exact PtsC.pts_C_zero hsym hupt W h1 hW (by simpa using hγ) (by omega) (by omega)
        (by omega)
    rcases hrange with ⟨hr81, hdi⟩ | ⟨_, hdii⟩
    · obtain ⟨h1', h2', h3'⟩ := LargeNum.thmB_range_i (r := r) (α := α) (d := d) (γ := γ)
        (by exact_mod_cast hα) (by exact_mod_cast hr81) (by exact_mod_cast hdi)
        (by exact_mod_cast hγ1) (by push_cast; omega) (fun h => by
          have := hb (by exact_mod_cast h); push_cast; omega)
      exact PtsC.pts_C' hsym hupt W h1 hW hγ hγ1 (by exact_mod_cast h1')
        (by exact_mod_cast h2') (by omega)
    · have hd4 : d ≤ 4 * r + 3 * α := by
        by_contra h; exact hA ⟨hr22, by omega⟩
      have hγ2 := hc hd4
      have hdγ : 2 * r + 2 * γ + 3 ≤ d := by omega
      have hBc := BB_cast (k := k) (F := F) hdγ
      by_cases hsm : γ + 1 ≤ α
      · obtain ⟨-, h2', h3'⟩ := LargeNum.thmB_range_ii_small (r := r) (α := α) (d := d)
          (γ := γ) (by exact_mod_cast hα) (by exact_mod_cast hr22) (by exact_mod_cast hdii)
          (by exact_mod_cast hγ1) (by push_cast; omega)
        rw [← hBc] at h2' h3'
        exact PtsC.pts_C hsym hupt W h1 hW hγ hγ1 hdγ (by omega) (by omega)
      · have h3 := hdd (by omega)
        obtain ⟨-, h2', h3'⟩ := LargeNum.thmB_range_ii_large (r := r) (α := α) (d := d)
          (γ := γ) (by exact_mod_cast hα) (by exact_mod_cast hr22) (by push_cast; omega)
          (by push_cast; omega) (by push_cast; omega)
        rw [← hBc] at h2' h3'
        exact PtsC.pts_C hsym hupt W h1 hW hγ hγ1 hdγ (by omega) (by omega)
  exact DefectBound.curveThrough_of_pi hsym hupt W h1 (by omega) hW (β := γ) (by omega) hcur
    hαr (by omega) hpi

end Castelnuovo.ThmBFull
