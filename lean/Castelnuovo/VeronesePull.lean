import Castelnuovo.IncDegree

/-!
# Pulling a curve back from the quadratic Veronese image

`eh_large_ranges.tex`, Lemma `lem:twobranches`, second branch. In the language of the residue
field `F`, the quadratic Veronese image of the point has coordinate space `W²`. A curve through it
of degree `e` with `2e < d` lies in the Veronese variety: the quadratic relations
`L'(a)L'(b) = L'(ab)` hold on the curve by Bézout. The restriction of the lift to `W` then lifts
`W` itself, with poles at most half those of `L'`; so the preimage curve has degree at most
`e/2` (`curveThrough_of_sq`).
-/

namespace Castelnuovo.VeronesePull

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.PtsA
  Castelnuovo.PtsEnd

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem le_mul_self {W : Submodule k F} (h1 : (1 : F) ∈ W) : W ≤ W * W := by
  intro w hw
  simpa using Submodule.mul_mem_mul hw h1

/-- **Pullback from the Veronese image.** A curve through the quadratic Veronese image of the
point, of degree `e` with `2e < d`, pulls back to a curve through the point of degree at most
`e / 2`. -/
theorem curveThrough_of_sq [FiniteDimensional k F] {W : Submodule k F} (h1 : (1 : F) ∈ W)
    (h1' : (1 : F) ∈ W * W) {e : ℕ} (hcur : CurveThrough (W * W) h1' e)
    (hd : 2 * e < finrank k F) : CurveThrough W h1 (e / 2) := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L', G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  have hG0 : 0 ≤ G := PtsB.nonneg_of_one_mem (by rw [← hL1]; exact hLG _)
  set L : W →ₗ[k] K := L'.comp (Submodule.inclusion (le_mul_self h1)) with hLdef
  have hLapp : ∀ w : W, L w = L' ⟨w, le_mul_self h1 w.2⟩ := fun w => rfl
  have hdeg𝔓 : 2 * Divisor.degree G < 𝔓.degree := by
    rw [degree_eq_of_surjective hρ]
    have : ((2 * e : ℕ) : ℤ) < finrank k F := by exact_mod_cast hd
    push_cast at this
    linarith
  -- the Veronese relations
  have hrel : ∀ a b : W, L a * L b = L' ⟨a * b, Submodule.mul_mem_mul a.2 b.2⟩ := by
    intro a b
    obtain ⟨ha, hρa⟩ := hLρ ⟨a, le_mul_self h1 a.2⟩
    obtain ⟨hb, hρb⟩ := hLρ ⟨b, le_mul_self h1 b.2⟩
    obtain ⟨hab, hρab⟩ := hLρ ⟨a * b, Submodule.mul_mem_mul a.2 b.2⟩
    change L' ⟨a, le_mul_self h1 a.2⟩ * L' ⟨b, le_mul_self h1 b.2⟩ = _
    set f := L' ⟨a, le_mul_self h1 a.2⟩ * L' ⟨b, le_mul_self h1 b.2⟩ -
      L' ⟨a * b, Submodule.mul_mem_mul a.2 b.2⟩ with hf
    have hfint : f ∈ 𝔓.integers := sub_mem (mul_mem ha hb) hab
    have hρf : ρ ⟨f, hfint⟩ = 0 := by
      have e : (⟨f, hfint⟩ : 𝔓.integers) = ⟨_, ha⟩ * ⟨_, hb⟩ - ⟨_, hab⟩ := rfl
      rw [e, map_sub, map_mul, hρa, hρb, hρab]
      simp
    have hfGG : f ∈ riemannRochSpace (G + G) := by
      apply sub_mem
      · exact mul_mem_riemannRochSpace_add (hLG _) (hLG _)
      · exact riemannRochSpace_mono (le_add_of_nonneg_left hG0) (hLG _)
    by_cases hf0 : f = 0
    · exact sub_eq_zero.mp hf0
    have hmax : (⟨f, hfint⟩ : 𝔓.integers) ∈ IsLocalRing.maximalIdeal 𝔓.integers := by
      rw [← ker_eq_maximalIdeal hρ]; exact hρf
    have hlt := (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp hmax
    exact absurd (eq_zero_of_vanish hK hG0 𝔓 hdeg𝔓 hfGG hlt) hf0
  -- half the pole divisor
  set G₁ : Divisor k K := G.mapRange (fun x => x / 2) (by simp) with hG₁
  have hG₁c : ∀ P, G₁.coeff P = G.coeff P / 2 := fun P => rfl
  have hLG₁ : ∀ w : W, L w ∈ riemannRochSpace G₁ := by
    intro w
    by_cases hw0 : L w = 0
    · rw [hw0]; exact zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord hw0]
    intro P
    have hsq : L w * L w ∈ riemannRochSpace G := by rw [hrel]; exact hLG _
    have hsq0 : L w * L w ≠ 0 := mul_ne_zero hw0 hw0
    have h := (mem_riemannRochSpace_iff_neg_le_ord hsq0).mp hsq P
    rw [P.ord_mul hw0 hw0] at h
    rw [hG₁c]
    omega
  have hG₁le : 2 • G₁ ≤ G := by
    intro P
    have h0 := hG0 P
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    change (2 • G₁) P ≤ G P
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    have : G₁ P = G P / 2 := rfl
    rw [this]
    push_cast
    omega
  have hdegG₁ : 2 * Divisor.degree G₁ ≤ Divisor.degree G := by
    have := Divisor.degree_le_of_le hG₁le
    simpa [map_nsmul] using this
  refine ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G₁, hρ, ?_, ?_, ?_, ?_, hLG₁⟩
  · rw [hLapp]; exact hL1
  · intro w
    exact hLρ ⟨w, le_mul_self h1 w.2⟩
  · -- generation
    apply eq_top_iff.mpr
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine Submodule.mul_induction_on' (C := fun x hx =>
      L' ⟨x, hx⟩ ∈ IntermediateField.adjoin k (Set.range L)) ?_ ?_ hx
    · intro a ha b hb
      rw [← hrel ⟨a, ha⟩ ⟨b, hb⟩]
      exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · intro x hx y hy ihx ihy
      have e : (⟨x + y, add_mem hx hy⟩ : ↥(W * W)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add]
      exact add_mem ihx ihy
  · have : (2 : ℤ) * Divisor.degree G₁ ≤ e := hdegG₁.trans hdegG
    have h2 : ((e / 2 : ℕ) : ℤ) = (e : ℤ) / 2 := by push_cast; rfl
    rw [h2]
    omega

end Castelnuovo.VeronesePull
