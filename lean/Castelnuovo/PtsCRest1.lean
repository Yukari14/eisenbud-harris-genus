import Castelnuovo.PtsCIso
import Castelnuovo.PtsCPts

/-!
# Theorem `pts`, case (C): level curves as data, projections and relations

* `LevelCurve`: the level curves of `exists_amb_level`, bundled;
* projections of level curves, Bézout for them, the relation coming from `exists_rel`;
* generation of the function field by a projection (`closure_deh_top`).
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Generic

variable {Ω : Type*} [Field Ω] {n : ℕ} {K : Type*} [Field K] {ι : Ω →+* K}

theorem deh_self {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K} (hC : ∀ c, Φ (C c) = ι c)
    {ν : Fin (n + 1) → Ω} (h1 : Φ (linPoly ν) = 1) : deh ι Φ ν = Φ := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [deh_C, hC]
  · intro m; rw [deh_X, h1, div_one]

theorem closure_deh_top {Φ Ψ : MvPolynomial (Fin (n + 1)) Ω →+* K} (hC : ∀ c, Φ (C c) = ι c)
    (hΨC : ∀ c, Ψ (C c) = ι c) (hgen : Subfield.closure (Set.range Φ) = ⊤)
    {ν₁ : Fin (n + 1) → Ω} (h1 : Φ (linPoly ν₁) = 1) {ν₀ : Fin (n + 1) → Ω}
    (hν₀ : Ψ (linPoly ν₀) ≠ 0)
    (hX : ∀ c, Φ (linPoly c) / Ψ (linPoly ν₀) ∈ Subfield.closure (Set.range (deh ι Ψ ν₀))) :
    Subfield.closure (Set.range (deh ι Ψ ν₀)) = ⊤ := by
  set S := Subfield.closure (Set.range (deh ι Ψ ν₀))
  have hinv : (Ψ (linPoly ν₀))⁻¹ ∈ S := by
    have := hX ν₁; rwa [h1, one_div] at this
  have hΨ : Ψ (linPoly ν₀) ∈ S := by
    have := S.inv_mem hinv; rwa [inv_inv] at this
  refine closure_eq_top_of_le Φ _ hgen (fun c => ?_) (fun m => ?_)
  · rw [hC, ← deh_C (Φ := Ψ) ν₀ c]
    exact Subfield.subset_closure ⟨C c, rfl⟩
  · have := S.mul_mem (hX (Pi.single m 1)) hΨ
    rwa [div_mul_cancel₀ _ hν₀, linPoly_single] at this

end Generic

section Pts

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

theorem piJ_piJ {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J J' : Finset (F →ₐ[k] Ω)} (hJ' : J' ⊆ J₀) (hJJ' : J ⊆ J') (v : Fin (r + 1) → Ω) :
    piJ w lm J' (piJ w lm J v) = piJ w lm J' v := by
  have e : piJ w lm J v = v - ∑ p ∈ J, lc (lm p) v • pts k w p := rfl
  rw [← piL_apply, e, map_sub, map_sum, piL_apply, sub_eq_self]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [map_smul, piL_apply, piJ_pts hlam hJ' (hJJ' hp), smul_zero]

theorem lc_projF_eq (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (m : Fin (r + 1)) (y : Fin (r + 1) → Ω) :
    lc (projF w lm J (Pi.single m 1)) y = piJ w lm J y m := by
  rw [lc_projF, lc_single_left]

theorem eval_substL_projF (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (y : Fin (r + 1) → Ω) (f : MvPolynomial (Fin (r + 1)) Ω) :
    eval y (substL (projF w lm J) f) = eval (piJ w lm J y) f := by
  have e : (fun m => lc (projF w lm J (Pi.single m 1)) y) = piJ w lm J y :=
    funext fun m => lc_projF_eq w lm J m y
  rw [eval_substL, e]

theorem substL_projF_quadPoly (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (q : QuadraticForm Ω (Fin (r + 1) → Ω)) :
    substL (projF w lm J) (quadPoly q) = quadPoly (q.comp (piL w lm J)) :=
  substL_quadPoly two_ne_zero _ _ (fun c x => lc_projF J c x) q

theorem linPoly_decomp (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (c : Fin (r + 1) → Ω) :
    linPoly c = linPoly (projF w lm J c) +
      ∑ p ∈ J, C (lc c (pts k w p)) * linPoly (lm p) := by
  rw [projF, sub_eq_add_neg, linPoly_add, ← Finset.sum_neg_distrib, linPoly_sum]
  simp only [← neg_smul, linPoly_smul, map_neg, neg_mul]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp

/-- The polynomial identity behind the relation `λ_p ℓ_p + Q_p`. -/
theorem rel_poly {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) {p : F →ₐ[k] Ω} (hp : p ∈ J)
    (q : QuadraticForm Ω (Fin (r + 1) → Ω)) (hqp : q (pts k w p) = 0)
    {c : Fin (r + 1) → Ω} (hc : ∀ y, lc c y = QuadraticMap.polar q (pts k w p) (piJ w lm J y)) :
    substL (projF w lm (J.erase p)) (quadPoly q) =
      substL (projF w lm J) (quadPoly q) + linPoly (lm p) * linPoly c := by
  apply MvPolynomial.funext
  intro y
  rw [map_add, map_mul, eval_substL_projF, eval_substL_projF, eval_quadPoly two_ne_zero,
    eval_quadPoly two_ne_zero, eval_linPoly, eval_linPoly, hc]
  have e : piJ w lm (J.erase p) y = piJ w lm J y + lc (lm p) y • pts k w p := by
    rw [piJ, piJ, ← Finset.add_sum_erase J _ hp]
    abel
  rw [e, QuadraticMap.map_add q, QuadraticMap.map_smul, hqp, smul_zero, add_zero,
    QuadraticMap.polar_smul_right, smul_eq_mul, QuadraticMap.polar_comm q (pts k w p)]

end Pts

end Castelnuovo.PtsC
