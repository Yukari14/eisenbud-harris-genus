import Castelnuovo.GThreeMain

/-!
# §4 of the genus paper: Proposition `three-U` and the dichotomy of §4.3

`enlarge`: either a symmetric `U ⊋ W` with `dim U² - dim U ≤ s`, `U² ⊆ Y^{⊥_μ}` (so `dim U² < d`),
or the equality case (eq:three-eq) together with (eq:three-ge).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.GThree

open Module Castelnuovo.Q

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- **§4, Proposition `three-U` with the end of §4.3.** -/
theorem enlarge {W : Submodule L (Γ → L)} {r s : ℕ} {μ : Γ → L} (H : Hyp W r s μ) :
    (∃ U : Submodule L (Γ → L), W < U ∧
        finrank L ↥(U ^ 2) ≤ finrank L U + s ∧
        finrank L ↥(U ^ 2) < Fintype.card Γ ∧
        U ^ 2 ≤ orth μ (W ^ 2) ∧
        ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.mapS U = U) ∨
    (finrank L ↥(W ^ 2) = 3 * r ∧ s + 1 = 2 * r ∧ 6 * r + 1 ≤ Fintype.card Γ ∧
      ∀ P : Submodule L (Γ → L), W ≤ P → P ≤ V W μ →
        finrank L P + finrank L ↥(W ^ 2) ≤ finrank L ↥(W * P) + (r + 1)) := by
  classical
  obtain ⟨U₀, ⟨h1, h2⟩, hmax, hmin⟩ := exists_min_max W (V W μ) (W_le_V H.hμ)
  have hU : IsMinMax W (V W μ) U₀ := ⟨h1, h2, hmax, hmin⟩
  have hVd : finrank L (V W μ) + finrank L ↥(W ^ 3) = Fintype.card Γ := finrank_orth H.hμ0 _
  have hs := H.hs
  have hr := H.two_le_r
  have hy := H.h2
  have hs2 := H.hs2
  have hd := H.hd
  by_cases hUW : U₀ = W
  · right
    rw [hUW] at hmax
    have hP : ∀ P : Submodule L (Γ → L), W ≤ P → P ≤ V W μ →
        finrank L P + finrank L ↥(W ^ 2) ≤ finrank L ↥(W * P) + (r + 1) := by
      intro P hWP hPV
      have := hmax P hWP hPV
      simp only [fval] at this
      rw [← sq, H.finrank_W] at this
      omega
    have hV := hP _ (W_le_V H.hμ) le_rfl
    have hWV := Submodule.finrank_mono (WV_le (W := W) (μ := μ))
    have ho := finrank_orth H.hμ0 (W ^ 2)
    refine ⟨by omega, by omega, by omega, hP⟩
  · left
    obtain ⟨S, hS⟩ : W.FG := IsNoetherian.noetherian W
    have hSW : ∀ x ∈ S, x ∈ W := fun x hx => hS ▸ Submodule.subset_span hx
    set V1 := Pset (W := W) (μ := μ) (U₀ := U₀) S with hV1def
    have hcount := step2 hU S hSW
    rw [← hV1def] at hcount
    have hDle := Submodule.finrank_mono (Dset_le hU S hSW)
    have hV1 : ∀ v ∈ V1, ∀ x ∈ W, ∀ c ∈ W * U₀, tr (μ * (x * v) * c) = 0 := by
      intro v hv
      obtain ⟨_, hvK⟩ := mem_Pset.1 hv
      have hle : Submodule.span L (S : Set (Γ → L)) ≤ Kx μ v (W * U₀) := by
        refine Submodule.span_le.2 fun x hx => mem_Kx.2 fun c hc => ?_
        have := mem_Kx.1 (hvK x hx) c hc
        rw [← this]; congr 1; ring
      rw [hS] at hle
      intro x hx c hc
      have := mem_Kx.1 (hle hx) c hc
      rw [← this]; congr 1; ring
    have hWV1 : W ≤ V1 := fun w hw => mem_Pset.2 ⟨W_le_V H.hμ hw, fun x hx =>
      mem_Kx.2 fun c hc => tr_W2 hU.leV (hSW x hx) hw hc⟩
    have hV1V : V1 ≤ V W μ := fun v hv => (mem_Pset.1 hv).1
    -- Step 3
    have step3 : ∀ v ∈ V1, ∀ u ∈ U₀, ∀ c ∈ W * U₀, tr (μ * (v * u) * c) = 0 := fun v hv =>
      key hU v fun w hw c hc => by
        have := hV1 v hv w hw c hc
        rw [← this]; congr 1; ring
    -- Step 4
    have hsq : U₀ ^ 2 ≤ orth μ (W * V1) := by
      rw [sq]
      refine Submodule.mul_le.2 fun u hu u' hu' => mem_orth.2 fun b hb => ?_
      have hle : W * V1 ≤ LinearMap.ker (dotL (μ * (u * u'))) :=
        Submodule.mul_le.2 fun x hx v hv => by
          rw [LinearMap.mem_ker, dotL_apply]
          have := step3 v hv u hu (x * u') (Submodule.mul_mem_mul hx hu')
          simp only [tr, Pi.mul_apply] at this
          rw [← this]
          exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring
      have := LinearMap.mem_ker.1 (hle hb)
      simpa [tr, dotL_apply, Pi.mul_apply] using this
    have hW2V1 : W ^ 2 ≤ W * V1 := by
      rw [sq]; exact Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (hWV1 hb)
    have hfo := finrank_orth H.hμ0 (W * V1)
    have hfm := Submodule.finrank_mono hsq
    have hfy := Submodule.finrank_mono hW2V1
    have hmV1 := hU.max V1 hWV1 hV1V
    simp only [fval] at hmV1
    refine ⟨U₀, lt_of_le_of_ne h1 (Ne.symm hUW), by omega, by omega,
      hsq.trans (orth_anti μ hW2V1), fun π hπ => ?_⟩
    obtain ⟨g, hgπ, hgW, hgμ⟩ := H.hfull π hπ
    exact ⟨g, hgπ, invariant hU g hgW hgμ⟩

end Castelnuovo.GThree
