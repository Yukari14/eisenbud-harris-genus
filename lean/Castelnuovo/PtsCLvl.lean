import Castelnuovo.PtsCRep
import Castelnuovo.PtsCAmb

/-!
# Theorem `pts`, case (C): level curves

* `IsLvl`: the curve at level `J` (projection from the points `x_p`, `p ∈ J`), bundled;
* `exists_lvl`: level curves exist (from `exists_amb_level`);
* Bézout for level curves and their projections, uniqueness of places;
* `step`: the curve at level `J.erase p` is the curve at level `J` with one restored coordinate.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Lvl

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

/-- The excess bound `B`. -/
noncomputable def BB (k F : Type) [Field k] [Field F] [Algebra k F] (r γ : ℕ) : ℕ :=
  2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)

/-- **The curve at level `J`**, of degree at most `e`. -/
structure IsLvl (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω)
    (J : Finset (F →ₐ[k] Ω)) (e : ℕ) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K']
    (ε : Ω →+* k') (Φ : MvPolynomial (Fin (r + 1)) Ω →+* K') (G : Divisor k' K')
    (P : (F →ₐ[k] Ω) → Place k' K') : Prop where
  hK : IsFunctionField k' K'
  hdeg : ∀ Q : Place k' K', Q.degree = 1
  surj : Function.Surjective ε
  curve : IsCurve ε Φ G P {σ | σ ∉ J} (fun σ => piJ w lm J (pts k w σ))
  degG : Divisor.degree G ≤ (e : ℤ)
  lam : ∀ p ∈ J, Φ (linPoly (lm p)) = 0
  gen : Subfield.closure (Set.range Φ) = ⊤
  one : ∃ ν₁, Φ (linPoly ν₁) = 1

theorem card_emb : Fintype.card (F →ₐ[k] Ω) = finrank k F := AlgHom.card k F Ω

theorem exists_notMem_of_card {J : Finset (F →ₐ[k] Ω)} (hJ : J.card < finrank k F) :
    ∃ σ, σ ∉ J := by
  by_contra h
  push_neg at h
  have : (Finset.univ : Finset (F →ₐ[k] Ω)).card ≤ J.card :=
    Finset.card_le_card (fun x _ => h x)
  rw [Finset.card_univ, card_emb] at this
  omega

theorem exists_two_notMem {J : Finset (F →ₐ[k] Ω)} (hJ : J.card + 2 ≤ finrank k F)
    (i : F →ₐ[k] Ω) : ∃ σ, σ ∉ J ∧ σ ≠ i := by
  obtain ⟨σ, hσ⟩ := exists_notMem_of_card (J := insert i J)
    (by have := Finset.card_insert_le i J; omega)
  exact ⟨σ, fun h => hσ (Finset.mem_insert_of_mem h), fun h => hσ (h ▸ Finset.mem_insert_self _ _)⟩

theorem projF_eq_self {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J : Finset (F →ₐ[k] Ω)} {c : Fin (r + 1) → Ω} (h : ∀ q ∈ J, lc c (pts k w q) = 0) :
    projF w lm J c = c := by
  rw [projF, Finset.sum_eq_zero, sub_zero]
  intro q hq
  rw [h q hq, zero_smul]

theorem piJ_pts_self {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) {p : F →ₐ[k] Ω} (hp : p ∈ J₀) (hpJ : p ∉ J) :
    piJ w lm J (pts k w p) = pts k w p := by
  rw [piJ, Finset.sum_eq_zero, sub_zero]
  intro q hq
  rw [hlam q (hJ hq) p hp, if_neg (fun (h : q = p) => hpJ (h ▸ hq)), zero_smul]

theorem proj_eq {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J : Finset (F →ₐ[k] Ω)} {K' : Type*} [Field K'] {ι : Ω →+* K'}
    {Φ : MvPolynomial (Fin (r + 1)) Ω →+* K'} (hC : ∀ c, Φ (C c) = ι c)
    (hlam0 : ∀ p ∈ J, Φ (linPoly (lm p)) = 0) (c : Fin (r + 1) → Ω) :
    Φ (linPoly (projF w lm J c)) = Φ (linPoly c) := by
  conv_rhs => rw [linPoly_decomp w lm J c]
  rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro p hp
  rw [map_mul, hlam0 p hp, mul_zero]

theorem comp_proj {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J : Finset (F →ₐ[k] Ω)} {K' : Type*} [Field K'] {ι : Ω →+* K'}
    {Φ : MvPolynomial (Fin (r + 1)) Ω →+* K'} (hC : ∀ c, Φ (C c) = ι c)
    (hlam0 : ∀ p ∈ J, Φ (linPoly (lm p)) = 0) :
    Φ.comp (substL (projF w lm J)) = Φ := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [RingHom.comp_apply, substL_C]
  · intro m
    rw [RingHom.comp_apply, substL_X, proj_eq hC hlam0, linPoly_single]

/-- Level curves exist. -/
theorem exists_lvl (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    {w : Fin (r + 1) → F} (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : BB k F r γ < r) {u : ℕ} (hu : γ + 1 ≤ u) (hu2 : 2 ≤ u) (hA : 4 * BB k F r γ < u)
    (hdu : 3 * u + 1 + (3 * BB k F r γ + 1) / 2 ≤ finrank k F - r)
    {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω} {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    (J : Finset (F →ₐ[k] Ω)) (hJJ : J ⊆ J₀) (hJ : J.card + u = r) :
    ∃ (K' : Type) (_ : Field K') (k' : Type) (_ : Field k') (_ : Algebra k' K')
      (ε : Ω →+* k') (Φ : MvPolynomial (Fin (r + 1)) Ω →+* K') (G : Divisor k' K')
      (P : (F →ₐ[k] Ω) → Place k' K'), IsLvl w lm J (u + BB k F r γ) ε Φ G P := by
  obtain ⟨τ, hτ⟩ := exists_notMem_of_card (J := J) (by omega)
  obtain ⟨K', iK, k', ik, ia, hK', hdeg, ε, Φ, G, P, s, hεs, hΦC, hdegG, hmem, hnear, hlam0,
    hgen, hone⟩ := exists_amb_level hsym hupt hw hwW hW2 hd hr hu hu2 hA hdu hlam J hJJ hJ hτ
  refine ⟨K', iK, k', ik, ia, ε, Φ, G, P, ⟨hK', hdeg, hεs, ⟨hΦC, hmem, fun σ hσ => ?_,
    fun σ hσ => ?_⟩, hdegG, hlam0, closure_eq_top_of_ratio Φ hgen, hone⟩⟩
  · exact piJ_ne_zero hsym hw lm (by omega) hσ
  · obtain ⟨hs0, hs⟩ := hnear σ hσ
    refine ⟨(algebraMap k' K').comp ε (s σ)⁻¹, fun m => ?_⟩
    have := (near_const (Q := P σ) (ι := (algebraMap k' K').comp ε) (s σ)⁻¹).mul
      (triv_algebraMap (P σ) ε) (hs m)
    rwa [inv_mul_cancel_left₀ hs0] at this

variable (hsym : IsSymmetric k F) {w : Fin (r + 1) → F} (hw : LinearIndependent k w)
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
variable {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] {ε : AlgebraicClosure k →+* k'}
  {Φ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K'} {G : Divisor k' K'}
  {P : (F →ₐ[k] AlgebraicClosure k) → Place k' K'}

include hsym hw hlam in
/-- **Bézout for (projections of) level curves.** -/
theorem IsLvl.bezout {J J' : Finset (F →ₐ[k] Ω)} {e : ℕ} (c : IsLvl w lm J e ε Φ G P)
    (hJJ' : J ⊆ J') (hJ' : J' ⊆ J₀) (hu1 : J.card + 2 ≤ r + 1)
    (hnum : 2 * e < finrank k F - J'.card + 2 * (J'.card - J.card))
    (q : QuadraticForm Ω (Fin (r + 1) → Ω)) (hq : ∀ s, q (piJ w lm J' (pts k w s)) = 0) :
    Φ (substL (projF w lm J') (quadPoly q)) = 0 := by
  have hcard : J'.card ≤ finrank k F := by
    rw [← card_emb (k := k)]; exact Finset.card_le_univ J'
  have hJJc : J.card ≤ J'.card := Finset.card_le_card hJJ'
  have hinjS : Set.InjOn P {σ | σ ∉ J} := c.curve.injOn (fun σ hσ τ hτ a h => by
    by_contra hne
    exact piJ_nonprop hsym hw lm hu1 hσ hτ hne a h)
  refine c.curve.bezout_proj c.hK c.hdeg two_ne_zero (projF w lm J') (piJ w lm J')
    (fun c x => lc_projF J' c x) J'ᶜ (J' \ J) (fun σ hσ h => Finset.mem_compl.mp hσ (hJJ' h))
    (fun σ hσ h => (Finset.mem_sdiff.mp hσ).2 h) ?_ ?_ ?_ q ?_ ?_
  · rw [Finset.disjoint_left]
    intro σ h1 h2
    exact Finset.mem_compl.mp h1 (Finset.mem_sdiff.mp h2).1
  · refine hinjS.mono ?_
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact fun hJ => Finset.mem_compl.mp h (hJJ' hJ)
    · exact (Finset.mem_sdiff.mp h).2
  · rw [Finset.card_compl, card_emb, Finset.card_sdiff_of_subset hJJ']
    have := c.degG
    push_cast [hcard, hJJc]
    omega
  · intro σ _
    rw [piJ_piJ hlam hJ' hJJ']
    exact hq σ
  · intro σ hσ
    rw [piJ_piJ hlam hJ' hJJ']
    exact piJ_pts hlam hJ' (Finset.mem_sdiff.mp hσ).1

include hsym hw hlam in
theorem IsLvl.quad {J : Finset (F →ₐ[k] Ω)} {e : ℕ} (c : IsLvl w lm J e ε Φ G P)
    (hJ : J ⊆ J₀) (hu1 : J.card + 2 ≤ r + 1) (hnum : 2 * e < finrank k F - J.card)
    (q : QuadraticForm Ω (Fin (r + 1) → Ω)) (hq : ∀ s, q (piJ w lm J (pts k w s)) = 0) :
    Φ (quadPoly q) = 0 := by
  have h := c.bezout hsym hw hlam subset_rfl hJ hu1 (by rw [Nat.sub_self]; omega) q hq
  rwa [← RingHom.comp_apply, comp_proj c.curve.hC' c.lam] at h

theorem IsLvl.gen_deh {J : Finset (F →ₐ[k] Ω)} {e : ℕ} (c : IsLvl w lm J e ε Φ G P)
    {ν : Fin (r + 1) → Ω} (hν : Φ (linPoly ν) ≠ 0) :
    Subfield.closure (Set.range (deh ((algebraMap k' K').comp ε) Φ ν)) = ⊤ := by
  obtain ⟨ν₁, hν₁⟩ := c.one
  exact gen_of_gen c.curve.hC' hν (by rw [deh_self c.curve.hC' hν₁]; exact c.gen)

include hsym hw hlam in
/-- **Uniqueness of places on level curves.** -/
theorem IsLvl.uniq {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    {J : Finset (F →ₐ[k] Ω)} {e u : ℕ} (c : IsLvl w lm J e ε Φ G P) (hJJ : J ⊆ J₀)
    (hJ : J.card + u = r) (hu : γ + 2 ≤ u) (hnum : 2 * e < finrank k F - J.card)
    {i : F →ₐ[k] Ω} (hi : i ∉ J) :
    ∃ (ν : Fin (r + 1) → Ω) (t : MvPolynomial (Fin (r + 1)) Ω),
      lc ν (piJ w lm J (pts k w i)) = 1 ∧ eval (piJ w lm J (pts k w i)) t = 0 ∧
      ∀ Q : Place k' K', NearPt Q ((algebraMap k' K').comp ε) Φ (piJ w lm J (pts k w i)) →
        Q = P i ∧ Q.ord (deh ((algebraMap k' K').comp ε) Φ ν t) = 1 := by
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by
    rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  obtain ⟨σ₂, hσ₂, hσ₂i⟩ := exists_two_notMem (J := J) (by omega) i
  obtain ⟨ν₁, hν₁⟩ := c.one
  have hν₁0 : Φ (linPoly ν₁) ≠ 0 := by rw [hν₁]; exact one_ne_zero
  exact c.curve.uniq two_ne_zero (fun σ h hσ => h (piJ_pts hlam hJJ hσ))
    (c.quad hsym hw hlam hJJ (by omega) hnum) hi
    (finrank_tang_piJ hsym hw hh2 hd hlam hJJ hJ hu hi)
    (piJ_li2 hsym hw lm (by omega) hi hσ₂ (Ne.symm hσ₂i)) hν₁0 (c.gen_deh hν₁0)

end Lvl

end Castelnuovo.PtsC
