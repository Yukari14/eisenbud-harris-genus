import Castelnuovo.PtsCRest4

/-!
# Theorem `pts`, case (C): uniqueness of the restored curve, and its Galois twists

* `lvl_uniq`: on a curve through all the points whose projection from `J₀` generates the field,
  the place through each point is unique;
* `lvl_equiv`: two curves through all the points are isomorphic (Tool T for the projections
  from `J₀ ∖ {p}`, glued over `p ∈ J₀`);
* `IsLvl.twist`: the Galois conjugate of a curve through all the points;
* `exists_aut`: hence every `g ∈ Aut(Ω/k)` acts on the function field, semilinearly over `g⁻¹`,
  fixing the ratios of `k`-rational coordinates, and preserving the places over the points
  fixed by `g`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Full

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

variable {w : Fin (r + 1) → F}
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)

include hlam in
theorem substL_projF_comp {A : Finset (F →ₐ[k] Ω)} (hA : A ⊆ J₀) :
    (substL (projF w lm A)).comp (substL (projF w lm J₀)) = substL (projF w lm J₀) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp only [RingHom.comp_apply, substL_C]
  · intro m
    rw [RingHom.comp_apply, substL_X, substL_linPoly _ (piJ w lm A) (fun c x => lc_projF A c x),
      projF_eq_self]
    intro q hq
    exact lc_projF_pts hlam subset_rfl (hA hq) _

theorem deh_substL {K : Type} [Field K] {ι : Ω →+* K} {Φ : MvPolynomial (Fin (r + 1)) Ω →+* K}
    (hC : ∀ c, Φ (C c) = ι c) (A : Finset (F →ₐ[k] Ω)) {ν : Fin (r + 1) → Ω}
    (hν : projF w lm A ν = ν) (z : MvPolynomial (Fin (r + 1)) Ω) :
    deh ι Φ ν (substL (projF w lm A) z) = deh ι (Φ.comp (substL (projF w lm A))) ν z := by
  rw [← RingHom.comp_apply]
  congr 1
  exact deh_comp_proj hC rfl (by
    rw [RingHom.comp_apply, substL_linPoly _ (piJ w lm A) (fun c x => lc_projF A c x), hν])

include hlam in
theorem deh_proj_proj {K : Type} [Field K] {ι : Ω →+* K}
    {Φ : MvPolynomial (Fin (r + 1)) Ω →+* K} (hC : ∀ c, Φ (C c) = ι c) {A : Finset (F →ₐ[k] Ω)}
    (hA : A ⊆ J₀) {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0)
    (z : MvPolynomial (Fin (r + 1)) Ω) :
    deh ι (Φ.comp (substL (projF w lm J₀))) ν z =
      deh ι (Φ.comp (substL (projF w lm A))) ν (substL (projF w lm J₀) z) := by
  have hpA : projF w lm A ν = ν := projF_eq_self fun q hq => hνJ q (hA hq)
  have hpJ : projF w lm J₀ ν = ν := projF_eq_self hνJ
  have hC' : ∀ c, (Φ.comp (substL (projF w lm A))) (C c) = ι c := fun c => by
    rw [RingHom.comp_apply, substL_C, hC]
  rw [deh_substL hC' J₀ hpJ, RingHom.comp_assoc, substL_projF_comp hlam hA]

variable {k₁ K₁ : Type} [Field k₁] [Field K₁] [Algebra k₁ K₁] {ε₁ : AlgebraicClosure k →+* k₁}
  {Φ₁ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K₁} {G₁ : Divisor k₁ K₁}
  {P₁ : (F →ₐ[k] AlgebraicClosure k) → Place k₁ K₁}

/-- The projection of a curve through all the points. -/
theorem IsLvl.proj (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {e : ℕ}
    (c : IsLvl w lm ∅ e ε₁ Φ₁ G₁ P₁) {A : Finset (F →ₐ[k] Ω)} (hAr : A.card + 1 ≤ r + 1) :
    IsCurve ε₁ (Φ₁.comp (substL (projF w lm A))) G₁ P₁ {σ | σ ∉ A}
      (fun σ => piJ w lm A (pts k w σ)) := by
  have := c.curve.subst (projF w lm A) (piJ w lm A) (fun c x => lc_projF A c x)
    (S' := {σ | σ ∉ A}) (fun σ _ => Finset.notMem_empty σ) (fun σ hσ => by
      rw [piJ_empty]; exact piJ_ne_zero hsym hw lm hAr hσ)
  have hv : (fun σ => piJ w lm A ((fun σ => piJ w lm ∅ (pts k w σ)) σ)) =
      fun σ => piJ w lm A (pts k w σ) := funext fun σ => by beta_reduce; rw [piJ_empty]
  rwa [hv] at this

include hlam in
theorem IsLvl.proj_quad (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {e : ℕ}
    (c : IsLvl w lm ∅ e ε₁ Φ₁ G₁ P₁) {A : Finset (F →ₐ[k] Ω)} (hA : A ⊆ J₀) (hr1 : 1 ≤ r)
    (hnum : 2 * e < finrank k F - A.card + 2 * A.card)
    (q : QuadraticForm Ω (Fin (r + 1) → Ω)) (hq : ∀ s, q (piJ w lm A (pts k w s)) = 0) :
    (Φ₁.comp (substL (projF w lm A))) (quadPoly q) = 0 :=
  c.bezout hsym hw hlam (Finset.empty_subset A) hA (by rw [Finset.card_empty]; omega)
    (by rw [Finset.card_empty, Nat.sub_zero]; exact hnum) q hq

include hlam in
theorem gen_proj {K : Type} [Field K] {ι : Ω →+* K} {Φ : MvPolynomial (Fin (r + 1)) Ω →+* K}
    (hC : ∀ c, Φ (C c) = ι c) {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0)
    (hgen : Subfield.closure (Set.range (deh ι (Φ.comp (substL (projF w lm J₀))) ν)) = ⊤)
    {A : Finset (F →ₐ[k] Ω)} (hA : A ⊆ J₀) :
    Subfield.closure (Set.range (deh ι (Φ.comp (substL (projF w lm A))) ν)) = ⊤ := by
  rw [eq_top_iff, ← hgen]
  apply Subfield.closure_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨_, (deh_proj_proj hlam hC hA hνJ z).symm⟩

include hlam in
/-- The projection from `A ⊆ J₀` of a curve through all the points is a good curve. -/
theorem IsLvl.good (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    {e u : ℕ} (c : IsLvl w lm ∅ e ε₁ Φ₁ G₁ P₁) {A : Finset (F →ₐ[k] Ω)} (hA : A ⊆ J₀)
    (hAu : A.card + u = r) (hu : γ + 2 ≤ u)
    (hnum : 2 * e < finrank k F - A.card + 2 * A.card) :
    GoodCurve ε₁ (Φ₁.comp (substL (projF w lm A))) {σ | σ ∉ A}
      (fun σ => piJ w lm A (pts k w σ)) := by
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by
    rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  have hdF : r < finrank k F := by omega
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card (J := A) (by omega)
  obtain ⟨σ₂, hσ₂, hσ₂i⟩ := exists_two_notMem (J := A) (by omega) i₀
  refine GoodCurve.of_rep two_ne_zero c.surj (c.proj hsym hw (by omega)) one_ne_zero
    (e := RingEquiv.refl K₁) (fun _ => rfl) (fun a => ?_) (fun a => by simp)
    (fun σ h hσ => h (piJ_pts hlam hA hσ))
    (c.proj_quad hlam hsym hw hA (by omega) hnum)
    (fun i hi => finrank_tang_piJ hsym hw hh2 hd hlam hA hAu hu hi)
    (piJ_li2 hsym hw lm (J := A) (by omega) hi₀ hσ₂ (Ne.symm hσ₂i))
  rw [RingHom.comp_apply, substL_C, c.curve.hC]

include hlam in
/-- **Uniqueness of the place through each point** of a curve through all the points. -/
theorem lvl_uniq (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    {b e : ℕ} (hJ₀ : J₀.card + b = r) (hb : γ + 1 ≤ b) (hJne : J₀.Nonempty)
    (hnum : 2 * e < finrank k F + J₀.card - 1)
    {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0) {i₀ : F →ₐ[k] Ω}
    (hν : lc ν (pts k w i₀) = 1)
    (c : IsLvl w lm ∅ e ε₁ Φ₁ G₁ P₁)
    (hgen : Subfield.closure (Set.range
      (deh ((algebraMap k₁ K₁).comp ε₁) (Φ₁.comp (substL (projF w lm J₀))) ν)) = ⊤)
    (σ : F →ₐ[k] Ω) {Q : Place k₁ K₁}
    (hQ : NearPt Q ((algebraMap k₁ K₁).comp ε₁) Φ₁ (pts k w σ)) : Q = P₁ σ := by
  have hC := c.curve.hC'
  obtain ⟨p, hp, hσp⟩ : ∃ p ∈ J₀, σ ∉ J₀.erase p := by
    by_cases hσ : σ ∈ J₀
    · exact ⟨σ, hσ, Finset.notMem_erase σ J₀⟩
    · obtain ⟨p, hp⟩ := hJne
      exact ⟨p, hp, fun h => hσ (Finset.mem_of_mem_erase h)⟩
  set A := J₀.erase p with hAdef
  have hA : A ⊆ J₀ := Finset.erase_subset p J₀
  have hAc : A.card + 1 = J₀.card := Finset.card_erase_add_one hp
  have g := c.good hlam hsym hw hwW hW2 hd hA (u := b + 1) (by omega) (by omega) (by omega)
  have hpA : projF w lm A ν = ν := projF_eq_self fun q hq => hνJ q (hA hq)
  have hΦν : Φ₁ (linPoly ν) ≠ 0 :=
    c.curve.linPoly_ne (Finset.notMem_empty i₀) (by rw [piJ_empty, hν]; exact one_ne_zero)
  have hΨν : (Φ₁.comp (substL (projF w lm A))) (linPoly ν) ≠ 0 := by
    rw [RingHom.comp_apply, substL_linPoly _ (piJ w lm A) (fun c x => lc_projF A c x), hpA]
    exact hΦν
  obtain ⟨_, _, _, _, _, P₀, _, hu⟩ := g.uniq hσp hΨν (gen_proj hlam hC hνJ hgen hA)
  have h1 := hQ.subst hC (projF w lm A) (piJ w lm A) (fun c x => lc_projF A c x)
  have hP : NearPt (P₁ σ) ((algebraMap k₁ K₁).comp ε₁) Φ₁ (pts k w σ) := by
    obtain ⟨h, hh⟩ := c.curve.near σ (Finset.notMem_empty σ)
    refine ⟨h, fun m => ?_⟩
    have := hh m
    rwa [piJ_empty] at this
  have h2 := hP.subst hC (projF w lm A) (piJ w lm A) (fun c x => lc_projF A c x)
  rw [(hu Q h1).1, (hu _ h2).1]

variable {k₂ K₂ : Type} [Field k₂] [Field K₂] [Algebra k₂ K₂] {ε₂ : AlgebraicClosure k →+* k₂}
  {Φ₂ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K₂} {G₂ : Divisor k₂ K₂}
  {P₂ : (F →ₐ[k] AlgebraicClosure k) → Place k₂ K₂}

include hlam in
/-- **Two curves through all the points are isomorphic.** -/
theorem lvl_equiv (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    {b e : ℕ} (hJ₀ : J₀.card + b = r) (hb : γ + 1 ≤ b) (hJne : J₀.Nonempty)
    (hnum : 2 * e < finrank k F + J₀.card - 1)
    {ν : Fin (r + 1) → Ω} (hνJ : ∀ q ∈ J₀, lc ν (pts k w q) = 0) {i₀ : F →ₐ[k] Ω}
    (hi₀ : i₀ ∉ J₀) (hν : lc ν (pts k w i₀) = 1)
    (c₁ : IsLvl w lm ∅ e ε₁ Φ₁ G₁ P₁)
    (hgen : Subfield.closure (Set.range
      (deh ((algebraMap k₁ K₁).comp ε₁) (Φ₁.comp (substL (projF w lm J₀))) ν)) = ⊤)
    (c₂ : IsLvl w lm ∅ e ε₂ Φ₂ G₂ P₂) :
    ∃ E : K₁ ≃+* K₂, ∀ z, E (deh ((algebraMap k₁ K₁).comp ε₁) Φ₁ ν z) =
      deh ((algebraMap k₂ K₂).comp ε₂) Φ₂ ν z := by
  set ι₁ := (algebraMap k₁ K₁).comp ε₁ with hι₁
  set ι₂ := (algebraMap k₂ K₂).comp ε₂ with hι₂
  have hC₁ := c₁.curve.hC'
  have hC₂ := c₂.curve.hC'
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by
    rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  have hdF : r < finrank k F := by omega
  have hΦ₂ν : Φ₂ (linPoly ν) ≠ 0 :=
    c₂.curve.linPoly_ne (Finset.notMem_empty i₀) (by rw [piJ_empty, hν]; exact one_ne_zero)
  have hpν : ∀ A ⊆ J₀, projF w lm A ν = ν := fun A hA =>
    projF_eq_self fun q hq => hνJ q (hA hq)
  -- a map for each `p ∈ J₀`
  have hf : ∀ p ∈ J₀, ∃ f : K₁ →+* K₂, ∀ z,
      f (deh ι₁ (Φ₁.comp (substL (projF w lm (J₀.erase p)))) ν z) =
        deh ι₂ (Φ₂.comp (substL (projF w lm (J₀.erase p)))) ν z := by
    intro p hp
    set A := J₀.erase p with hAdef
    have hA : A ⊆ J₀ := Finset.erase_subset p J₀
    have hAc : A.card + 1 = J₀.card := Finset.card_erase_add_one hp
    have hi₀A : i₀ ∉ A := fun h => hi₀ (hA h)
    obtain ⟨σ₂, hσ₂, hσ₂i⟩ := exists_two_notMem (J := A) (by omega) i₀
    have hνA : lc ν (piJ w lm A (pts k w i₀)) = 1 := by
      rw [← lc_projF, hpν A hA, hν]
    have hker := ker_deh_eq two_ne_zero (c₁.proj hsym hw (by omega))
      (c₂.proj hsym hw (by omega)) (fun σ h hσ => h (piJ_pts hlam hA hσ))
      (fun σ h hσ => h (piJ_pts hlam hA hσ))
      (c₁.proj_quad hlam hsym hw hA (by omega) (by omega))
      (c₂.proj_quad hlam hsym hw hA (by omega) (by omega)) hi₀A hi₀A hνA
      (finrank_tang_piJ hsym hw hh2 hd hlam hA (u := b + 1) (by omega) (by omega) hi₀A)
      (piJ_li2 hsym hw lm (J := A) (by omega) hi₀A hσ₂ (Ne.symm hσ₂i))
    exact exists_hom_of_ker_eq _ _ hker
      (ratio_of_closure_eq_top _ (gen_proj hlam hC₁ hνJ hgen hA))
  choose f hf using hf
  obtain ⟨p₀, hp₀⟩ := hJne
  set E₀ := f p₀ hp₀ with hE₀
  have hbase : ∀ p (hp : p ∈ J₀) z,
      f p hp (deh ι₁ (Φ₁.comp (substL (projF w lm J₀))) ν z) =
        deh ι₂ (Φ₂.comp (substL (projF w lm J₀))) ν z := by
    intro p hp z
    rw [deh_proj_proj hlam hC₁ (Finset.erase_subset p J₀) hνJ, hf p hp,
      ← deh_proj_proj hlam hC₂ (Finset.erase_subset p J₀) hνJ]
  have hagree : ∀ p (hp : p ∈ J₀), f p hp = E₀ := fun p hp =>
    ringHom_eq_of_closure hgen _ _ (by
      rintro _ ⟨z, rfl⟩
      rw [hbase p hp z]
      exact (hbase p₀ hp₀ z).symm)
  have hconst : ∀ a, E₀ (ι₁ a) = ι₂ a := by
    intro a
    have := hf p₀ hp₀ (C a)
    rwa [deh_C, deh_C] at this
  have hlin : ∀ c, E₀ (deh ι₁ Φ₁ ν (linPoly c)) = deh ι₂ Φ₂ ν (linPoly c) := by
    intro c
    rw [linPoly_decomp w lm J₀ c]
    simp only [map_add, map_sum, map_mul, deh_C, hconst]
    congr 1
    · rw [← substL_linPoly (projF w lm J₀) (piJ w lm J₀) (fun c x => lc_projF J₀ c x),
        deh_substL hC₁ J₀ (hpν J₀ subset_rfl), deh_substL hC₂ J₀ (hpν J₀ subset_rfl)]
      exact hbase p₀ hp₀ _
    · refine Finset.sum_congr rfl fun p hp => ?_
      congr 1
      have hl : projF w lm (J₀.erase p) (lm p) = lm p := projF_eq_self fun q hq => by
        rw [hlam p hp q (Finset.mem_of_mem_erase hq),
          if_neg (Ne.symm (Finset.ne_of_mem_erase hq))]
      rw [← hl, ← substL_linPoly (projF w lm (J₀.erase p)) (piJ w lm (J₀.erase p))
          (fun c x => lc_projF _ c x),
        deh_substL hC₁ _ (hpν _ (Finset.erase_subset p J₀)),
        deh_substL hC₂ _ (hpν _ (Finset.erase_subset p J₀)), ← hagree p hp, hf p hp]
  have hmain : E₀.comp (deh ι₁ Φ₁ ν) = deh ι₂ Φ₂ ν := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [RingHom.comp_apply, deh_C, deh_C, hconst]
    · intro m; rw [RingHom.comp_apply, ← linPoly_single, hlin]
  have hsurj : Function.Surjective E₀ := by
    intro y
    have hy : y ∈ Subfield.closure (Set.range (deh ι₂ Φ₂ ν)) := by
      rw [c₂.gen_deh hΦ₂ν]; exact Subfield.mem_top y
    have hle : Subfield.closure (Set.range (deh ι₂ Φ₂ ν)) ≤ E₀.fieldRange := by
      rw [Subfield.closure_le]
      rintro _ ⟨z, rfl⟩
      exact RingHom.mem_fieldRange.mpr ⟨deh ι₁ Φ₁ ν z, by rw [← RingHom.comp_apply, hmain]⟩
    exact RingHom.mem_fieldRange.mp (hle hy)
  exact ⟨RingEquiv.ofBijective E₀ ⟨E₀.injective, hsurj⟩, fun z => by
    show E₀ _ = _
    rw [← RingHom.comp_apply, hmain]⟩

end Full

end Castelnuovo.PtsC
