import Mathlib

/-!
# Separation and the classical lower bound for Hilbert functions of points

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Section 1, inequality (cd) and the
second inequality of (inc). This is Castelnuovo's lemma: `d` points in linear general position
in `ℙ^r` impose at least `min(d, j r + 1)` conditions on forms of degree `j`.

Setting. Points are positions `ι` (a finite type), functions on the points form the algebra
`ι → K` with coordinatewise product. A subspace `U ≤ (ι → K)` *separates `k` points* if for
every set `Z` of at most `k` positions and every position `p ∉ Z` some `u ∈ U` vanishes on `Z`
and not at `p`. For the space `W` of linear forms evaluated at the points, separating `r`
points is exactly linear general position in `ℙ^r`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open Submodule Module

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- `U` separates any `k` positions from any further position. -/
def Separates (U : Submodule K (ι → K)) (k : ℕ) : Prop :=
  ∀ Z : Finset ι, Z.card ≤ k → ∀ p ∉ Z, ∃ u ∈ U, (∀ z ∈ Z, u z = 0) ∧ u p ≠ 0

theorem Separates.mono {U : Submodule K (ι → K)} {k l : ℕ} (h : Separates U k) (hl : l ≤ k) :
    Separates U l := fun Z hZ p hp => h Z (hZ.trans hl) p hp

/-- The constant functions separate `0` positions. -/
theorem separates_one : Separates (1 : Submodule K (ι → K)) 0 := by
  intro Z hZ p _
  have hZe : Z = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hZ)
  refine ⟨1, Submodule.one_le.1 le_rfl, by simp [hZe], by simp⟩

/-- **Products add separation.** If `U` separates `a` and `V` separates `b` positions, then
`UV` separates `a + b` positions. -/
theorem Separates.mul {U V : Submodule K (ι → K)} {a b : ℕ} (hU : Separates U a)
    (hV : Separates V b) : Separates (U * V) (a + b) := by
  intro Z hZ p hp
  -- split `Z` into a part of size `≤ a` and the rest, of size `≤ b`
  obtain ⟨Z₁, hZ₁Z, hZ₁⟩ := Finset.exists_subset_card_eq (s := Z) (n := min a Z.card)
    (min_le_right _ _)
  set Z₂ := Z \ Z₁
  have hcard₂ : Z₂.card ≤ b := by
    rw [Finset.card_sdiff_of_subset hZ₁Z, hZ₁]
    omega
  obtain ⟨u, hu, hu0, hup⟩ := hU Z₁ (by rw [hZ₁]; exact min_le_left _ _) p
    (fun h => hp (hZ₁Z h))
  obtain ⟨v, hv, hv0, hvp⟩ := hV Z₂ hcard₂ p (fun h => hp (Finset.sdiff_subset h))
  refine ⟨u * v, mul_mem_mul hu hv, fun z hz => ?_, ?_⟩
  · by_cases h : z ∈ Z₁
    · simp [hu0 z h]
    · simp [hv0 z (Finset.mem_sdiff.2 ⟨hz, h⟩)]
  · simp [hup, hvp]

/-- Powers: if `W` separates `r` positions then `W ^ j` separates `j r` positions. -/
theorem Separates.pow {W : Submodule K (ι → K)} {r : ℕ} (hW : Separates W r) :
    ∀ j : ℕ, Separates (W ^ j) (j * r)
  | 0 => by simpa using (separates_one (K := K) (ι := ι))
  | j + 1 => by
    rw [pow_succ, add_mul, one_mul]
    exact (Separates.pow hW j).mul hW

/-- **Separation gives dimension.** A subspace separating `k` positions has dimension at least
`min(#ι, k + 1)`. -/
theorem Separates.finrank_ge {U : Submodule K (ι → K)} {k : ℕ} (hU : Separates U k) :
    min (Fintype.card ι) (k + 1) ≤ finrank K U := by
  -- a set `Q` of `min(#ι, k+1)` positions
  obtain ⟨Q, -, hQ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := min (Fintype.card ι) (k + 1)) (by simp)
  -- for each `q ∈ Q` an element vanishing on `Q \ {q}` and not at `q`
  have hsep : ∀ q : Q, ∃ u ∈ U, (∀ z ∈ Q.erase q, u z = 0) ∧ u q ≠ 0 := by
    intro q
    refine hU (Q.erase q) ?_ q (Finset.notMem_erase _ _)
    rw [Finset.card_erase_of_mem q.2, hQ]
    omega
  choose f hfU hf0 hfq using hsep
  have hli : LinearIndependent K (fun q : Q => (⟨f q, hfU q⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have := congrArg (fun w : U => (w : ι → K) q) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single q] at this
    · exact (mul_eq_zero.1 this).resolve_right (hfq q)
    · intro q' _ hq'
      have : (q : ι) ∈ Q.erase q' := Finset.mem_erase.2 ⟨fun h => hq' (Subtype.ext h).symm, q.2⟩
      rw [hf0 q' q this, mul_zero]
    · simp
  have := hli.fintype_card_le_finrank
  simpa [hQ] using this

/-- **Castelnuovo's lemma.** If the linear forms `W` separate `r` points (linear general
position in `ℙ^r`), then `h_Γ(j) = dim W^j ≥ min(d, j r + 1)`. -/
theorem hilbert_points_ge {W : Submodule K (ι → K)} {r : ℕ} (hW : Separates W r) (j : ℕ) :
    min (Fintype.card ι) (j * r + 1) ≤ finrank K (W ^ j : Submodule K (ι → K)) :=
  (hW.pow j).finrank_ge

/-- The product inequality (cd): `dim UV ≥ min(d, dim U + dim V − 1)` for spaces that separate
as many positions as their dimension allows (MDS evaluation spaces, e.g. spaces defined over
`k` at a symmetric point). -/
theorem finrank_mul_ge {U V : Submodule K (ι → K)} {a b : ℕ} (hU : Separates U a)
    (hV : Separates V b) :
    min (Fintype.card ι) (a + b + 1) ≤ finrank K (U * V : Submodule K (ι → K)) :=
  (hU.mul hV).finrank_ge

end Castelnuovo
