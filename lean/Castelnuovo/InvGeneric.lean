import Castelnuovo.InvOmega
import Castelnuovo.InvGenK0
import Castelnuovo.InvFlag
import Castelnuovo.InvMain

/-!
# The quadratic inverse theorem

`exists_inverse_dichotomy`: the dichotomy `InverseDichotomy` holds for symmetric `F/k` in
characteristic `0`. Generic pencil over `K₀ = Frac k[X]`; if it does not fill `W₀³`, the left
kernel `S` of a functional is base-changed to `Ω = K₀^alg`, where the rank flag
(`goodChain_of_flag`) gives a good chain; it specializes at a `k`-point together with the
inequalities of `case_two` (`case_two_chain`).

`quadratic_inverse`: the final statement.
-/

namespace Castelnuovo.Inverse

open Module Castelnuovo.GenericPencil
open scoped TensorProduct

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem jΩ_eq {σ : Type} (x : MvPolynomial σ k ⊗[k] F) : jΩ k F σ x = ι₂ (toGen x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p m =>
    rw [toGen_tmul, ι₂_tmul, jΩ, Algebra.TensorProduct.map_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem span_jΩ {σ ι : Type} (f : ι → MvPolynomial σ k ⊗[k] F) :
    Submodule.span (AlgebraicClosure (K0 σ k)) (Set.range fun p => jΩ k F σ (f p)) =
      Submodule.span _ (ι₂ '' (Submodule.span (K0 σ k)
        (Set.range fun p => toGen (f p)) : Set (K0 σ k ⊗[k] F))) := by
  rw [span_ι₂_span, ← Set.range_comp]
  simp only [Function.comp_def, jΩ_eq]

/-- **The dichotomy** behind the quadratic inverse theorem. -/
theorem exists_inverse_dichotomy [CharZero k] [FiniteDimensional k F]
    (hsym : Castelnuovo.Sym.IsSymmetric k F) : InverseDichotomy k F := by
  classical
  intro W h1 r hW hN hW2
  let wb : Basis (Fin (r + 1)) k W := Module.finBasisOfFinrankEq k W hW
  let w : Fin (r + 1) → F := fun i => (wb i : F)
  have hwW : ∀ i, w i ∈ W := fun i => (wb i).property
  have hspanW : Submodule.span k (Set.range w) = W := Castelnuovo.Sym.span_basis_eq wb
  by_cases hcase : finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
      ↥(Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) {toGen (genA k w), toGen (genB k w)} *
        (genW k w * genW k w)) =
      finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(genW k w * (genW k w * genW k w))
  · exact Or.inl (case_one W w hwW hspanW hcase)
  right
  obtain ⟨φ, haS, hbS, hSne, ha0, hcod, hex, hρ⟩ :=
    gen_flag_K0 hsym W h1 hW hN hW2 w hspanW hcase
  set S := leftKer (genW k w) (genW k w * genW k w) φ with hS
  obtain ⟨-, hpen⟩ := gen_pencil hsym W h1 hW hN w hspanW
  rw [range_pencil_eq] at hpen
  have hpenS : 2 * r + 1 ≤ finrank (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k) ↥(S * genW k w) := by
    refine le_trans hpen (Submodule.finrank_mono (mul_le_mul' ?_ le_rfl))
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨haS, hbS⟩
  refine case_two_chain W hW w hwW hspanW S (leftKer_le _ _ _) haS hSne ha0 hcod hex hpenS ?_
  intro m sf gS
  have hWΩ : Submodule.span (AlgebraicClosure (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k))
      (Set.range fun l => jΩ k F (Fin (r + 1) ⊕ Fin (r + 1))
        ((1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ⊗ₜ[k] w l)) =
      Submodule.span _ (ι₂ '' (genW k w : Set (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k ⊗[k] F))) := by
    rw [span_jΩ]
    simp only [toGen_one_tmul]
    rfl
  rw [span_jΩ, gS, hWΩ]
  obtain ⟨φ', -, hφ'⟩ := exists_φΩ φ
  have hpair : Submodule.span (AlgebraicClosure (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k))
      {ι₂ (toGen (genA k w)), ι₂ (toGen (genB k w))} =
      Submodule.span _ (ι₂ '' (Submodule.span (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k)
        {toGen (genA k w), toGen (genB k w)} : Set (K0 (Fin (r + 1) ⊕ Fin (r + 1)) k ⊗[k] F))) := by
    rw [span_ι₂_span, Set.image_pair]
  refine goodChain_of_flag (Submodule.span_mono (Set.image_mono (leftKer_le _ _ _)))
    (Submodule.subset_span ⟨_, haS, rfl⟩) (Submodule.subset_span ⟨_, hbS, rfl⟩)
    (φ := φ') (hφ' (genW k w)) (fun e he => exists_derivΩ_A w he)
    (fun e he => exists_derivΩ_B w he) ?_
  rw [hpair, ← span_ι₂_mul, ← span_ι₂_mul, ← span_ι₂_mul, ← span_ι₂_sup, finrank_span_ι₂,
    finrank_span_ι₂, finrank_span_ι₂]
  exact hρ

/-- **The quadratic inverse theorem** (`eh_large_ranges.tex`, §4). Let `F/k` be finite,
symmetric, of characteristic `0`, `1 ∈ W`, `dim W = r + 1`, `r ≥ 2`, `dim W² = 2r + 1 + γ` with
`γ ≤ r - 2`, and `[F : k] ≥ 7(r + γ) + 2`. Then `W` lies on a curve of degree `≤ r + γ`
(`CurveThrough W h1 (r + γ)`). The uniform position theorem enters as the hypothesis `hupt`. -/
theorem quadratic_inverse [CharZero k] [FiniteDimensional k F]
    (hsym : Castelnuovo.Sym.IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ)
    (hγ : γ ≤ r - 2) (hd : 7 * (r + γ) + 2 ≤ finrank k F) :
    Castelnuovo.PtsA.CurveThrough W h1 (r + γ) :=
  quadratic_inverse_of_dich hsym hupt (exists_inverse_dichotomy hsym) W h1 hr hW hW2
    (by omega) hd

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.quadratic_inverse
