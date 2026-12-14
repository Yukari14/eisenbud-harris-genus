import Castelnuovo.PtsCStep
import Castelnuovo.PtsCGood

/-!
# Theorem `pts`, case (C): the restored coordinates inside the base function field

Inside the function field `K` of the base level curve `Φ` (level `J₀`):

* `goodY_step`: for `p ∈ J₀` there is `y` with `Φ + x_p y` a good curve at level `J₀.erase p`;
* `goodY_unique`: such a `y` is unique (Tool T at level `J₀.erase p`);
* `gen_AY`: the dehomogenizations of `Φ + x_p y` generate `K`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Rest

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

variable {w : Fin (r + 1) → F}
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)

include hlam in
theorem lc_projF_pts {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) {p : F →ₐ[k] Ω} (hp : p ∈ J)
    (c : Fin (r + 1) → Ω) : lc (projF w lm J c) (pts k w p) = 0 := by
  rw [lc_projF, piJ_pts hlam hJ hp, map_zero]

include hlam in
theorem exists_nu (hsymw : ∀ J : Finset (F →ₐ[k] Ω), J.card + 1 ≤ r + 1 → ∀ σ, σ ∉ J →
      piJ w lm J (pts k w σ) ≠ 0)
    (hJ₀ : J₀.card + 1 ≤ r + 1) {i₀ : F →ₐ[k] Ω} (hi₀ : i₀ ∉ J₀) :
    ∃ ν : Fin (r + 1) → Ω, (∀ q ∈ J₀, lc ν (pts k w q) = 0) ∧
      ∀ J ⊆ J₀, lc ν (piJ w lm J (pts k w i₀)) = 1 := by
  obtain ⟨ν₀, hν₀⟩ := exists_norm (hsymw J₀ hJ₀ i₀ hi₀)
  refine ⟨projF w lm J₀ ν₀, fun q hq => lc_projF_pts hlam subset_rfl hq ν₀, fun J hJ => ?_⟩
  rw [lc_projF, piJ_piJ hlam subset_rfl hJ]
  exact hν₀

variable {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] {ε : AlgebraicClosure k →+* k'}
  {Φ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K'} {G : Divisor k' K'}
  {P : (F →ₐ[k] AlgebraicClosure k) → Place k' K'}

include hlam in
theorem AY_proj (hC : ∀ c, Φ (C c) = ((algebraMap k' K').comp ε) c)
    (hlamb : ∀ q ∈ J₀, Φ (linPoly (lm q)) = 0) {p : F →ₐ[k] Ω} (hp : p ∈ J₀) (y : K')
    (c : Fin (r + 1) → Ω) :
    AY ((algebraMap k' K').comp ε) Φ (pts k w p) y (linPoly (projF w lm J₀ c)) =
      Φ (linPoly c) := by
  rw [AY_lin hC, lc_projF_pts hlam subset_rfl hp, map_zero, zero_mul, add_zero,
    proj_eq hC hlamb]

include hlam in
theorem AY_comp_proj (hC : ∀ c, Φ (C c) = ((algebraMap k' K').comp ε) c)
    (hlamb : ∀ q ∈ J₀, Φ (linPoly (lm q)) = 0) {p : F →ₐ[k] Ω} (hp : p ∈ J₀) (y : K') :
    (AY ((algebraMap k' K').comp ε) Φ (pts k w p) y).comp (substL (projF w lm J₀)) = Φ := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [RingHom.comp_apply, substL_C, AY_C, hC]
  · intro m
    rw [RingHom.comp_apply, substL_X, AY_proj hlam hC hlamb hp, linPoly_single]

include hlam in
theorem AY_nu (hC : ∀ c, Φ (C c) = ((algebraMap k' K').comp ε) c) {p : F →ₐ[k] Ω}
    (hp : p ∈ J₀) (y : K') {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0) :
    AY ((algebraMap k' K').comp ε) Φ (pts k w p) y (linPoly ν) = Φ (linPoly ν) := by
  rw [AY_lin hC, hνJ p hp, map_zero, zero_mul, add_zero]

include hlam in
/-- The restored maps generate the base field. -/
theorem gen_AY (hC : ∀ c, Φ (C c) = ((algebraMap k' K').comp ε) c)
    (hlamb : ∀ q ∈ J₀, Φ (linPoly (lm q)) = 0) (hgen : Subfield.closure (Set.range Φ) = ⊤)
    (hone : ∃ ν₁, Φ (linPoly ν₁) = 1) {p : F →ₐ[k] Ω} (hp : p ∈ J₀) (y : K')
    {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0) (hν : Φ (linPoly ν) ≠ 0) :
    Subfield.closure (Set.range (deh ((algebraMap k' K').comp ε)
      (AY ((algebraMap k' K').comp ε) Φ (pts k w p) y) ν)) = ⊤ := by
  obtain ⟨ν₁, hν₁⟩ := hone
  have hAν := AY_nu hlam (y := y) hC hp hνJ
  refine closure_deh_top hC (AY_C _ y) hgen hν₁ (by rw [hAν]; exact hν) (fun c => ?_)
  have e : Φ (linPoly c) / AY ((algebraMap k' K').comp ε) Φ (pts k w p) y (linPoly ν) =
      deh ((algebraMap k' K').comp ε) (AY ((algebraMap k' K').comp ε) Φ (pts k w p) y) ν
        (linPoly (projF w lm J₀ c)) := by
    rw [deh_linPoly (AY_C _ y), AY_proj hlam hC hlamb hp]
  rw [e]
  exact Subfield.subset_closure ⟨_, rfl⟩

theorem deh_comp_proj {ι : Ω →+* K'} {A Φ : MvPolynomial (Fin (r + 1)) Ω →+* K'}
    {pr : (Fin (r + 1) → Ω) → Fin (r + 1) → Ω} (hAC : ∀ c, A (C c) = ι c)
    (hcomp : A.comp (substL pr) = Φ) {ν : Fin (r + 1) → Ω} (hν : A (linPoly ν) = Φ (linPoly ν)) :
    (deh ι A ν).comp (substL pr) = deh ι Φ ν := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [RingHom.comp_apply, substL_C, deh_C, deh_C]
  · intro m
    rw [RingHom.comp_apply, substL_X, deh_linPoly hAC, deh_X, hν]
    congr 1
    rw [← hcomp, RingHom.comp_apply, substL_X]

include hlam in
/-- **The restored coordinate is unique.** -/
theorem goodY_unique (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {e : ℕ} (C₀ : IsLvl w lm J₀ e ε Φ G P) (hJ₀ : J₀.card + 2 ≤ r + 1)
    (hJ₀d : J₀.card < finrank k F) {p : F →ₐ[k] Ω} (hp : p ∈ J₀) {y y' : K'}
    (g : GoodCurve ε (AY ((algebraMap k' K').comp ε) Φ (pts k w p) y) {σ | σ ∉ J₀.erase p}
      (fun σ => piJ w lm (J₀.erase p) (pts k w σ)))
    (g' : GoodCurve ε (AY ((algebraMap k' K').comp ε) Φ (pts k w p) y') {σ | σ ∉ J₀.erase p}
      (fun σ => piJ w lm (J₀.erase p) (pts k w σ))) : y = y' := by
  set ι := (algebraMap k' K').comp ε with hι
  have hC := C₀.curve.hC'
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card hJ₀d
  obtain ⟨ν, hνJ, hν⟩ := exists_nu hlam (fun J hJ σ hσ => piJ_ne_zero hsym hw lm hJ hσ)
    (by omega) hi₀
  have hi₀' : i₀ ∈ {σ | σ ∉ J₀.erase p} := fun h => hi₀ (Finset.mem_of_mem_erase h)
  have hΦν : Φ (linPoly ν) ≠ 0 :=
    C₀.curve.linPoly_ne hi₀ (by rw [hν J₀ subset_rfl]; exact one_ne_zero)
  have hker := g.ker_eq g' hi₀' (hν _ (Finset.erase_subset p J₀))
  have hgen := gen_AY hlam hC C₀.lam C₀.gen C₀.one hp y hνJ hΦν
  obtain ⟨f, hf⟩ := exists_hom_of_ker_eq _ _ hker (ratio_of_closure_eq_top _ hgen)
  have hcomp : ∀ y₀ : K', (deh ι (AY ι Φ (pts k w p) y₀) ν).comp (substL (projF w lm J₀)) =
      deh ι Φ ν := fun y₀ =>
    deh_comp_proj (AY_C _ y₀) (AY_comp_proj hlam hC C₀.lam hp y₀) (AY_nu hlam hC hp y₀ hνJ)
  have hid : f = RingHom.id K' := by
    refine ringHom_eq_of_closure (C₀.gen_deh hΦν) f (RingHom.id K') ?_
    rintro _ ⟨z, rfl⟩
    have e1 : deh ι Φ ν z = deh ι (AY ι Φ (pts k w p) y) ν (substL (projF w lm J₀) z) := by
      rw [← RingHom.comp_apply, hcomp y]
    have e2 : deh ι Φ ν z = deh ι (AY ι Φ (pts k w p) y') ν (substL (projF w lm J₀) z) := by
      rw [← RingHom.comp_apply, hcomp y']
    rw [RingHom.id_apply]
    conv_lhs => rw [e1]
    rw [hf, ← e2]
  have h1 := hf (linPoly (lm p))
  rw [hid, RingHom.id_apply, deh_linPoly (AY_C _ y), deh_linPoly (AY_C _ y'),
    AY_nu hlam hC hp y hνJ, AY_nu hlam hC hp y' hνJ, AY_lin hC, AY_lin hC,
    C₀.lam p hp, hlam p hp p hp, if_pos rfl, map_one] at h1
  simp only [zero_add, one_mul] at h1
  exact (div_left_inj' hΦν).mp h1

include hlam in
/-- **A restored coordinate from the next level.** -/
theorem goodY_step (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : BB k F r γ < r)
    {J : Finset (F →ₐ[k] Ω)} (hJJ : J ⊆ J₀) {u : ℕ} (hJ : J.card + u = r) (hu : γ + 2 ≤ u)
    (huB : BB k F r γ < u) {p : F →ₐ[k] Ω} (hp : p ∈ J) {e₁ e₂ : ℕ}
    (hn₁ : 2 * e₁ < finrank k F - J.card) (hn₂ : 2 * e₂ < finrank k F - J.card + 1)
    {k₁ K₁ : Type} [Field k₁] [Field K₁] [Algebra k₁ K₁] {ε₁ : Ω →+* k₁}
    {Φ₁ : MvPolynomial (Fin (r + 1)) Ω →+* K₁} {G₁ : Divisor k₁ K₁}
    {P₁ : (F →ₐ[k] Ω) → Place k₁ K₁} (C₁ : IsLvl w lm J e₁ ε₁ Φ₁ G₁ P₁)
    {k₂ K₂ : Type} [Field k₂] [Field K₂] [Algebra k₂ K₂] {ε₂ : Ω →+* k₂}
    {Φ₂ : MvPolynomial (Fin (r + 1)) Ω →+* K₂} {G₂ : Divisor k₂ K₂}
    {P₂ : (F →ₐ[k] Ω) → Place k₂ K₂} (C₂ : IsLvl w lm (J.erase p) e₂ ε₂ Φ₂ G₂ P₂) :
    ∃ y : K₁, GoodCurve ε₁ (AY ((algebraMap k₁ K₁).comp ε₁) Φ₁ (pts k w p) y)
      {σ | σ ∉ J.erase p} (fun σ => piJ w lm (J.erase p) (pts k w σ)) := by
  obtain ⟨e, h, y, hh, he, hrep⟩ :=
    step hsym hw hlam hwW hW2 hd hr hJJ hJ hu huB hp hn₁ hn₂ C₁ C₂
  have hJe : J.erase p ⊆ J₀ := (Finset.erase_subset p J).trans hJJ
  have hJcard : (J.erase p).card + 1 = J.card := Finset.card_erase_add_one hp
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by
    rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card (J := J.erase p) (by omega)
  obtain ⟨σ₂, hσ₂, hσ₂i⟩ := exists_two_notMem (J := J.erase p) (by omega) i₀
  refine ⟨y, GoodCurve.of_rep two_ne_zero C₁.surj C₂.curve hh he (AY_C _ y) (fun c => ?_)
    (fun σ h hσ => h (piJ_pts hlam hJe hσ))
    (C₂.quad hsym hw hlam hJe (by omega) (by omega))
    (fun i hi => finrank_tang_piJ hsym hw hh2 hd hlam hJe (u := u + 1) (by omega) (by omega) hi)
    (piJ_li2 hsym hw lm (J := J.erase p) (by omega) hi₀ hσ₂ (Ne.symm hσ₂i))⟩
  rw [AY_lin C₁.curve.hC', RingHom.comp_apply]
  exact hrep c

end Rest

end Castelnuovo.PtsC
