import Castelnuovo.PtsCRest2

/-!
# Theorem `pts`, case (C): two restored coordinates

`pair_near`: at the place over `x_p` of the curve with the restored coordinate `y_p`, the
restored coordinate `y_q` (`q ≠ p`) is small compared with `y_p`. This uses the curve at level
`J₀ ∖ {p, q}`, identified (`step`, twice) with `Φ + x_q y_q + x_p y_p`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section Pair

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

variable {w : Fin (r + 1) → F}
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)

variable {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] {ε : AlgebraicClosure k →+* k'}
  {Φ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K'} {G : Divisor k' K'}
  {P : (F →ₐ[k] AlgebraicClosure k) → Place k' K'}

include hlam in
theorem lc_lam_piJ {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) {p : F →ₐ[k] Ω} (hp : p ∈ J₀)
    (hpJ : p ∉ J) (v : Fin (r + 1) → Ω) : lc (lm p) (piJ w lm J v) = lc (lm p) v := by
  rw [← lc_projF, projF_eq_self]
  intro q hq
  rw [hlam p hp q (hJ hq), if_neg (fun (h : p = q) => hpJ (h ▸ hq))]

include hlam in
/-- **Two restored coordinates.** -/
theorem pair_near (hsym : IsSymmetric k F) (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : BB k F r γ < r) {b : ℕ} (hJ₀ : J₀.card + b = r) (hb : γ + 2 ≤ b)
    (hbB : BB k F r γ < b) (hnum : b + 2 * BB k F r γ + 3 < finrank k F - r)
    (C₀ : IsLvl w lm J₀ (b + BB k F r γ) ε Φ G P)
    {p q : F →ₐ[k] Ω} (hp : p ∈ J₀) (hq : q ∈ J₀) (hpq : p ≠ q) {yp yq : K'}
    (gp : GoodCurve ε (AY ((algebraMap k' K').comp ε) Φ (pts k w p) yp) {σ | σ ∉ J₀.erase p}
      (fun σ => piJ w lm (J₀.erase p) (pts k w σ)))
    (gq : GoodCurve ε (AY ((algebraMap k' K').comp ε) Φ (pts k w q) yq) {σ | σ ∉ J₀.erase q}
      (fun σ => piJ w lm (J₀.erase q) (pts k w σ)))
    {kq Kq : Type} [Field kq] [Field Kq] [Algebra kq Kq] {εq : Ω →+* kq}
    {Φq : MvPolynomial (Fin (r + 1)) Ω →+* Kq} {Gq : Divisor kq Kq}
    {Pq : (F →ₐ[k] Ω) → Place kq Kq}
    (Cq : IsLvl w lm (J₀.erase q) (b + 1 + BB k F r γ) εq Φq Gq Pq)
    {kpq Kpq : Type} [Field kpq] [Field Kpq] [Algebra kpq Kpq] {εpq : Ω →+* kpq}
    {Φpq : MvPolynomial (Fin (r + 1)) Ω →+* Kpq} {Gpq : Divisor kpq Kpq}
    {Ppq : (F →ₐ[k] Ω) → Place kpq Kpq}
    (Cpq : IsLvl w lm ((J₀.erase q).erase p) (b + 2 + BB k F r γ) εpq Φpq Gpq Ppq) :
    ∃ Q : Place k' K', NearPt Q ((algebraMap k' K').comp ε)
      (AY ((algebraMap k' K').comp ε) Φ (pts k w p) yp) (pts k w p) ∧
      ∃ g : K', Near Q ((algebraMap k' K').comp ε) (g * yq) 0 ∧
        Near Q ((algebraMap k' K').comp ε) (g * yp) 1 := by
  set ι := (algebraMap k' K').comp ε with hι
  set B := BB k F r γ with hB
  have hC := C₀.curve.hC'
  have hJq : J₀.erase q ⊆ J₀ := Finset.erase_subset q J₀
  have hJp : J₀.erase p ⊆ J₀ := Finset.erase_subset p J₀
  have hpJq : p ∈ J₀.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hqJp : q ∈ J₀.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
  have hJqc : (J₀.erase q).card + 1 = J₀.card := Finset.card_erase_add_one hq
  have hJpc : (J₀.erase p).card + 1 = J₀.card := Finset.card_erase_add_one hp
  have hJpqc : ((J₀.erase q).erase p).card + 1 = (J₀.erase q).card :=
    Finset.card_erase_add_one hpJq
  have hJpq : (J₀.erase q).erase p ⊆ J₀.erase p := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, (Finset.mem_erase.mp hx.2).2⟩
  have hdF : r < finrank k F := by omega
  have hh2 : h2 Ω (pts k w) ≤ 2 * r + 1 + γ := by
    rw [h2_pts_eq_finrank hsym hw hwW, hW2]
  -- the first step: level `J₀.erase q`
  obtain ⟨eq', hq', y₁, hhq, heq, hrepq⟩ :=
    step hsym hw hlam hwW hW2 hd hr subset_rfl hJ₀ hb hbB hq (by omega) (by omega) C₀ Cq
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card (J := J₀.erase q) (by omega)
  obtain ⟨σ₂, hσ₂, hσ₂i⟩ := exists_two_notMem (J := J₀.erase q) (by omega) i₀
  have g₁ : GoodCurve ε (AY ι Φ (pts k w q) y₁) {σ | σ ∉ J₀.erase q}
      (fun σ => piJ w lm (J₀.erase q) (pts k w σ)) :=
    GoodCurve.of_rep two_ne_zero C₀.surj Cq.curve hhq heq (AY_C _ y₁)
      (fun c => by rw [AY_lin hC, RingHom.comp_apply]; exact hrepq c)
      (fun σ h hσ => h (piJ_pts hlam hJq hσ))
      (Cq.quad hsym hw hlam hJq (by omega) (by omega))
      (fun i hi => finrank_tang_piJ hsym hw hh2 hd hlam hJq (u := b + 1) (by omega) (by omega) hi)
      (piJ_li2 hsym hw lm (J := J₀.erase q) (by omega) hi₀ hσ₂ (Ne.symm hσ₂i))
  have hy₁ : y₁ = yq := goodY_unique hlam hsym hw C₀ (by omega) (by omega) hq g₁ gq
  subst hy₁
  -- the second step: level `(J₀.erase q).erase p`
  obtain ⟨e', h', y', hh', he', hrep'⟩ :=
    step hsym hw hlam hwW hW2 hd hr hJq (u := b + 1) (by omega) (by omega) (by omega) hpJq
      (by omega) (by omega) Cq Cpq
  set y'' := hq' * eq' y' with hy''
  set Bm := AY ι (AY ι Φ (pts k w q) y₁) (pts k w p) y'' with hBm
  have hBC : ∀ c, Bm (C c) = algebraMap k' K' (ε c) := fun c => AY_C _ _ c
  have hBlin : ∀ c, Bm (linPoly c) =
      Φ (linPoly c) + ι (lc c (pts k w q)) * y₁ + ι (lc c (pts k w p)) * y'' := by
    intro c
    rw [hBm, AY_lin (AY_C _ _), AY_lin hC]
  set E := e'.trans eq' with hE
  have hE_C : ∀ a, E (algebraMap kpq Kpq (εpq a)) = algebraMap k' K' (ε a) := by
    intro a
    rw [hE, RingEquiv.trans_apply, he', heq]
  have hH : hq' * eq' h' ≠ 0 := mul_ne_zero hhq ((map_ne_zero _).mpr hh')
  have hBrep : ∀ c, Bm (linPoly c) = hq' * eq' h' * E (Φpq (linPoly c)) := by
    intro c
    have h1 := hrepq c
    have h2 := hrep' c
    have h3 : eq' h' * E (Φpq (linPoly c)) =
        eq' (Φq (linPoly c)) + algebraMap k' K' (ε (lc c (pts k w p))) * eq' y' := by
      rw [hE, RingEquiv.trans_apply, ← map_mul, ← h2, map_add, map_mul, heq]
    rw [hBlin, mul_assoc, h3, mul_add, ← h1, hy'']
    simp only [hι, RingHom.comp_apply]
    ring
  -- the projection from `x_q`
  have hBproj : Bm.comp (substL (projF w lm (J₀.erase p))) = AY ι Φ (pts k w p) y'' := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [RingHom.comp_apply, substL_C, hBC, AY_C]; rfl
    · intro m
      rw [RingHom.comp_apply, substL_X, hBlin, AY_X, lc_projF_pts hlam hJp hqJp, lc_projF,
        piJ_pts_self hlam hJp hp (Finset.notMem_erase p J₀), lc_single_left,
        proj_eq hC (fun r hr => C₀.lam r (hJp hr)), linPoly_single, map_zero, zero_mul,
        add_zero]
  have hcΨ := Cpq.curve.subst (projF w lm (J₀.erase p)) (piJ w lm (J₀.erase p))
    (fun c x => lc_projF _ c x) (S' := {σ | σ ∉ J₀.erase p})
    (fun σ hσ h => hσ (hJpq h)) (fun σ hσ => by
      show piJ w lm (J₀.erase p) (piJ w lm ((J₀.erase q).erase p) (pts k w σ)) ≠ 0
      rw [piJ_piJ hlam hJp hJpq]
      exact piJ_ne_zero hsym hw lm (by omega) hσ)
  have hv : (fun σ => piJ w lm (J₀.erase p) (piJ w lm ((J₀.erase q).erase p) (pts k w σ))) =
      fun σ => piJ w lm (J₀.erase p) (pts k w σ) :=
    funext fun σ => piJ_piJ hlam hJp hJpq _
  rw [hv] at hcΨ
  obtain ⟨j₀, hj₀⟩ := exists_notMem_of_card (J := J₀.erase p) (by omega)
  obtain ⟨σ₃, hσ₃, hσ₃j⟩ := exists_two_notMem (J := J₀.erase p) (by omega) j₀
  have g'' : GoodCurve ε (AY ι Φ (pts k w p) y'') {σ | σ ∉ J₀.erase p}
      (fun σ => piJ w lm (J₀.erase p) (pts k w σ)) := by
    refine GoodCurve.of_rep two_ne_zero C₀.surj hcΨ hH hE_C (AY_C _ y'') (fun c => ?_)
      (fun σ h hσ => h (piJ_pts hlam hJp hσ))
      (fun q₀ hq₀ => Cpq.bezout hsym hw hlam hJpq hJp (by omega) (by omega) q₀ hq₀)
      (fun i hi => finrank_tang_piJ hsym hw hh2 hd hlam hJp (u := b + 1) (by omega) (by omega) hi)
      (piJ_li2 hsym hw lm (J := J₀.erase p) (by omega) hj₀ hσ₃ (Ne.symm hσ₃j))
    rw [← hBproj, RingHom.comp_apply, RingHom.comp_apply,
      substL_linPoly _ (piJ w lm (J₀.erase p)) (fun c x => lc_projF _ c x), hBrep]
  have hy'' : y'' = yp := goodY_unique hlam hsym hw C₀ (by omega) (by omega) hp g'' gp
  -- the place over `x_p`
  have hpout : p ∉ (J₀.erase q).erase p := Finset.notMem_erase p _
  have hnear := Cpq.curve.near p hpout
  rw [piJ_pts_self hlam (hJpq.trans hJp) hp hpout] at hnear
  have hQB := nearPt_rep_symm C₀.surj hE_C hBrep hH hnear
  set Q := pullQ C₀.surj E.symm (he_symm E hE_C) (Ppq p)
  have hQA := hQB.subst hBC (projF w lm (J₀.erase p)) (piJ w lm (J₀.erase p))
    (fun c x => lc_projF _ c x)
  rw [hBproj, hy'', piJ_pts_self hlam hJp hp (Finset.notMem_erase p J₀)] at hQA
  refine ⟨Q, hQA, ?_⟩
  obtain ⟨g, hg⟩ := hQB.lin hBC
  refine ⟨g, ?_, ?_⟩
  · have := hg (lm q)
    rw [hBlin, C₀.lam q hq, hlam q hq q hq, if_pos rfl, hlam q hq p hp,
      if_neg (Ne.symm hpq), map_one, map_zero, zero_mul, add_zero, zero_add, one_mul] at this
    exact this
  · have := hg (lm p)
    rw [hBlin, C₀.lam p hp, hlam p hp q hq, if_neg hpq, hlam p hp p hp, if_pos rfl, map_one,
      map_zero, zero_mul, add_zero, zero_add, one_mul, hy''] at this
    exact this

end Pair

end Castelnuovo.PtsC
