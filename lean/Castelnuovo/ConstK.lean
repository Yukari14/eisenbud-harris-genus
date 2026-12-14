import Castelnuovo.ConstantField
import Castelnuovo.LocalPole

/-!
# Section 3: the exact constant field (general lemmas)

Source: `linear_ranges.tex`, §3: "Let `E` be the exact constant field of `K`. ... Here
`[E:k] ≤ b < N`, so `F` and `E` are linearly disjoint. ... Evaluation now gives
`s ≤ dim_E H^0((z)_∞) ≤ 1 + b/[E:k]`."

We avoid function fields over `E`: all dimensions are over `k`.
* `finrank_algebraicClosure_le`: `[E:k] ≤ [K:k(z)]`, from `ℓ(0) ≤ ℓ(-(z)_∞) + deg (z)_∞`.
* `dim_poles_le`: `ℓ((z)_∞) ≤ [K:k(z)] + [E:k]` (Riemann's inequality with constants).
* `eq_zero_of_sum_mul_eq_zero`: the linear disjointness of `E` and `F = k(x)` inside any field
  receiving both, when the minimal polynomial of `x` stays irreducible over `E`.
-/

namespace Castelnuovo.ConstK

open Module TauCeti Polynomial IntermediateField

section FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `[E : k] ≤ [K : k(z)]` for the constant field `E`. -/
theorem finrank_algebraicClosure_le (hK : IsFunctionField k K) (z : Kˣ)
    (hz : Transcendental k (z : K)) :
    finrank k (algebraicClosure k K) ≤ finrank k⟮(z : K)⟯ K := by
  have hdeg : Divisor.degree (Divisor.poles hK z) = (finrank k⟮(z : K)⟯ K : ℤ) :=
    Divisor.degree_poles hK z hz
  haveI : FiniteDimensional k⟮(z : K)⟯ K := hK.finiteDimensional_adjoin hz
  have hpos : 0 < finrank k⟮(z : K)⟯ K := Module.finrank_pos
  have hH0 : 0 ≤ Divisor.poles hK z := Divisor.poles_nonneg hK z
  have hHne : Divisor.poles hK z ≠ 0 := by
    intro h; rw [h, Divisor.degree_zero] at hdeg; omega
  have hneg : -Divisor.poles hK z < 0 :=
    lt_of_le_of_ne (neg_nonpos.mpr hH0) fun h => hHne (neg_eq_zero.mp h)
  have h1 := Divisor.dim_le_dim_add_degree_sub hK (neg_nonpos.mpr hH0)
  rw [Divisor.dim_eq_zero_of_lt_zero hK hneg, Divisor.dim_zero hK, Divisor.degree_zero,
    Divisor.degree_neg, hdeg] at h1
  omega

/-- Constants multiply Riemann–Roch spaces into themselves. -/
theorem mul_mem_of_mem_algebraicClosure (hK : IsFunctionField k K) {H : Divisor k K} {c f : K}
    (hc : c ∈ algebraicClosure k K) (hf : f ∈ riemannRochSpace H) :
    c * f ∈ riemannRochSpace H := by
  have := mul_mem_riemannRochSpace_add ((mem_riemannRochSpace_zero_iff hK).mpr hc) hf
  rwa [zero_add] at this

/-- Riemann's inequality for `(z)_∞` with an arbitrary constant field. -/
theorem dim_poles_le (hK : IsFunctionField k K) (z : Kˣ) (hz : Transcendental k (z : K)) :
    Divisor.dim (Divisor.poles hK z) ≤
      finrank k⟮(z : K)⟯ K + finrank k (algebraicClosure k K) := by
  have h := Divisor.dim_le_degree_posPart_add_finrank hK (Divisor.poles hK z)
  rw [posPart_eq_self.mpr (Divisor.poles_nonneg hK z), Divisor.degree_poles hK z hz] at h
  omega

end FunctionField

section Disjoint

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Linear disjointness.** Let `F = k(x)` and let `E / k` be a field over which the minimal
polynomial of `x` stays irreducible. If `E` and `F` map compatibly into a field `κ`, then
`∑ ρ(cᵢ) ι(wᵢ) = 0` with `k`-independent `cᵢ ∈ E` forces all `wᵢ = 0`. -/
theorem eq_zero_of_sum_mul_eq_zero {E κ : Type*} [Field E] [Algebra k E] [Field κ]
    [FiniteDimensional k F] {x : F} (hxF : IntermediateField.adjoin k {x} = ⊤)
    (hirr : Irreducible ((minpoly k x).map (algebraMap k E)))
    (ρE : E →+* κ) (ι : F →+* κ)
    (hcomp : ∀ c : k, ρE (algebraMap k E c) = ι (algebraMap k F c))
    {m : ℕ} (c : Fin m → E) (hc : LinearIndependent k c)
    (w : Fin m → F) (hw : ∑ i, ρE (c i) * ι (w i) = 0) : ∀ i, w i = 0 := by
  classical
  letI : Algebra E κ := ρE.toAlgebra
  have hxint : IsIntegral k x := IsIntegral.of_finite k x
  have hμ : (minpoly k x).Monic := minpoly.monic hxint
  have hNpos : 0 < (minpoly k x).natDegree := minpoly.natDegree_pos hxint
  -- every element of `F` is a polynomial in `x` of degree `< N`
  have hrep : ∀ v : F, ∃ q : k[X], q.natDegree < (minpoly k x).natDegree ∧ aeval x q = v := by
    intro v
    have hv : v ∈ (IntermediateField.adjoin k {x}).toSubalgebra := by
      rw [hxF]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hv
    obtain ⟨q, rfl⟩ := hv
    refine ⟨q %ₘ minpoly k x, natDegree_modByMonic_lt q hμ ?_, ?_⟩
    · intro h1; rw [h1, natDegree_one] at hNpos; exact lt_irrefl 0 hNpos
    · exact aeval_modByMonic_eq_self_of_root (minpoly.aeval k x)
  choose q hqdeg hq using hrep
  -- the transported polynomial over `E`
  have hmapev : ∀ p : k[X], aeval (ι x) (p.map (algebraMap k E)) = ι (aeval x p) := by
    intro p
    have hρ : ρE.comp (algebraMap k E) = ι.comp (algebraMap k F) := RingHom.ext hcomp
    rw [aeval_def, eval₂_map, aeval_def, Polynomial.hom_eval₂]
    change eval₂ (ρE.comp (algebraMap k E)) (ι x) p = _
    rw [hρ]
  set Q : E[X] := ∑ i, C (c i) * (q (w i)).map (algebraMap k E) with hQ
  have hQroot : aeval (ι x) Q = 0 := by
    rw [hQ, map_sum]
    simp only [map_mul, aeval_C, hmapev, hq]
    exact hw
  have hQdeg : Q.natDegree < (minpoly k x).natDegree := by
    have hle : Q.natDegree ≤ (minpoly k x).natDegree - 1 := by
      rw [hQ]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_map]
      have := hqdeg (w i)
      omega
    omega
  have hmin : (minpoly k x).map (algebraMap k E) = minpoly E (ι x) := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (hμ.map _)
    rw [hmapev, minpoly.aeval, map_zero]
  have hQ0 : Q = 0 := by
    by_contra hne
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (ι x) hne hQroot)
    rw [← hmin, natDegree_map] at h1
    omega
  -- read off coefficients
  have hcoef : ∀ n i, (q (w i)).coeff n = 0 := by
    intro n
    have hn : ∑ i, (q (w i)).coeff n • c i = 0 := by
      have := congrArg (fun p : E[X] => p.coeff n) hQ0
      simp only [hQ, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
    exact Fintype.linearIndependent_iff.mp hc _ hn
  intro i
  have hqi : q (w i) = 0 := Polynomial.ext_iff.mpr fun n => by rw [hcoef n i, coeff_zero]
  rw [← hq (w i), hqi, map_zero]

end Disjoint

end Castelnuovo.ConstK
