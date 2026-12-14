import Castelnuovo.PtsCRest3
import Castelnuovo.TerminalDefect

/-!
# Theorem `pts`, case (C): the restored curve

Inside the function field of the base level curve `Φ` (level `J₀`), the restored coordinates
`y_p` (`p ∈ J₀`) give the map `Φ_r : X_m ↦ Φ(X_m) + ∑_p x_{p,m} y_p`, a curve through all the
points (`exists_restored`), of degree at most `deg G + |J₀|`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti AlgebraicGeometry MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.Enlarge
open scoped Classical

section AYs

variable {Ω : Type*} [Field Ω] {n : ℕ} {K : Type*} [Field K] {E : Type*}

/-- All restored coordinates: `X_m ↦ Φ(X_m) + ∑_{p ∈ J} x_{p,m} y_p`. -/
noncomputable def AYs (ι : Ω →+* K) (Φ : MvPolynomial (Fin (n + 1)) Ω →+* K) (J : Finset E)
    (x : E → Fin (n + 1) → Ω) (y : E → K) : MvPolynomial (Fin (n + 1)) Ω →+* K :=
  eval₂Hom ι (fun m => Φ (X m) + ∑ p ∈ J, ι (x p m) * y p)

variable {ι : Ω →+* K} {Φ : MvPolynomial (Fin (n + 1)) Ω →+* K}

theorem AYs_C (J : Finset E) (x : E → Fin (n + 1) → Ω) (y : E → K) (c : Ω) :
    AYs ι Φ J x y (C c) = ι c := by
  simp [AYs]

theorem AYs_X (J : Finset E) (x : E → Fin (n + 1) → Ω) (y : E → K) (m : Fin (n + 1)) :
    AYs ι Φ J x y (X m) = Φ (X m) + ∑ p ∈ J, ι (x p m) * y p := by
  simp [AYs]

theorem AYs_lin (hC : ∀ c, Φ (C c) = ι c) (J : Finset E) (x : E → Fin (n + 1) → Ω)
    (y : E → K) (c : Fin (n + 1) → Ω) :
    AYs ι Φ J x y (linPoly c) = Φ (linPoly c) + ∑ p ∈ J, ι (lc c (x p)) * y p := by
  rw [map_linPoly (AYs_C J x y), map_linPoly hC]
  simp_rw [AYs_X, mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lc_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul]; ring

end AYs

section Rescale

variable {Ω : Type*} [Field Ω] {K : Type*} [Field K] {k₀ : Type*} [Field k₀] [Algebra k₀ K]
  {Q : Place k₀ K} {ι : Ω →+* K}

/-- Two scalings agreeing at one nonzero value agree everywhere. -/
theorem near_rescale (hι : Triv Q ι) {h₁ h₂ f g : K} {a b : Ω} (ha : a ≠ 0)
    (h1 : Near Q ι (h₁ * f) a) (h2 : Near Q ι (h₂ * f) a) (hg : Near Q ι (h₁ * g) b) :
    Near Q ι (h₂ * g) b := by
  have h0 : h₁ * f ≠ 0 := h1.ne_zero hι ha
  have hq := (h2.div hι h1 ha).mul hι hg
  rw [div_self ha, one_mul] at hq
  have e : h₂ * f / (h₁ * f) * (h₁ * g) = h₂ * g := by
    have hf : f ≠ 0 := right_ne_zero_of_mul h0
    have hh : h₁ ≠ 0 := left_ne_zero_of_mul h0
    field_simp
  rwa [e] at hq

end Rescale

section Restored

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

variable {w : Fin (r + 1) → F}
variable {lm : (F →ₐ[k] AlgebraicClosure k) → Fin (r + 1) → AlgebraicClosure k}
  {J₀ : Finset (F →ₐ[k] AlgebraicClosure k)}
  (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)

theorem piJ_empty (v : Fin (r + 1) → Ω) : piJ w lm ∅ v = v := by
  simp [piJ]

theorem lc_piJ (J : Finset (F →ₐ[k] Ω)) (c v : Fin (r + 1) → Ω) :
    lc c (piJ w lm J v) = lc c v - ∑ p ∈ J, lc (lm p) v * lc c (pts k w p) := by
  rw [piJ, map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem near_X_of_lin {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K] {Q : Place k₀ K}
    {ι : Ω →+* K} {A : MvPolynomial (Fin (r + 1)) Ω →+* K} {h : K} {v : Fin (r + 1) → Ω}
    (hl : ∀ c, Near Q ι (h * A (linPoly c)) (lc c v)) (m : Fin (r + 1)) :
    Near Q ι (h * A (X m)) (v m) := by
  have := hl (Pi.single m 1)
  rwa [linPoly_single, lc_single_left] at this

variable {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] {ε : AlgebraicClosure k →+* k'}
  {Φ : MvPolynomial (Fin (r + 1)) (AlgebraicClosure k) →+* K'}

include hlam in
theorem AYs_comp_proj (hC : ∀ c, Φ (C c) = ((algebraMap k' K').comp ε) c)
    (hlamb : ∀ q ∈ J₀, Φ (linPoly (lm q)) = 0) (y : (F →ₐ[k] Ω) → K') :
    (AYs ((algebraMap k' K').comp ε) Φ J₀ (pts k w) y).comp (substL (projF w lm J₀)) = Φ := by
  apply MvPolynomial.ringHom_ext
  · intro c; rw [RingHom.comp_apply, substL_C, AYs_C, hC]
  · intro m
    rw [RingHom.comp_apply, substL_X, AYs_lin hC, proj_eq hC hlamb, linPoly_single,
      Finset.sum_eq_zero, add_zero]
    intro q hq
    rw [lc_projF_pts hlam subset_rfl hq, map_zero, zero_mul]

include hlam in
theorem AYs_comp_proj_erase (hC : ∀ c, Φ (C c) = ((algebraMap k' K').comp ε) c)
    (hlamb : ∀ q ∈ J₀, Φ (linPoly (lm q)) = 0) (y : (F →ₐ[k] Ω) → K') {p : F →ₐ[k] Ω}
    (hp : p ∈ J₀) :
    (AYs ((algebraMap k' K').comp ε) Φ J₀ (pts k w) y).comp (substL (projF w lm (J₀.erase p))) =
      AY ((algebraMap k' K').comp ε) Φ (pts k w p) (y p) := by
  have hA : J₀.erase p ⊆ J₀ := Finset.erase_subset p J₀
  apply MvPolynomial.ringHom_ext
  · intro c; rw [RingHom.comp_apply, substL_C, AYs_C, AY_C]
  · intro m
    rw [RingHom.comp_apply, substL_X, AYs_lin hC, AY_X,
      proj_eq hC (fun q hq => hlamb q (hA hq)), linPoly_single, Finset.sum_eq_single p]
    · rw [lc_projF, piJ_pts_self hlam hA hp (Finset.notMem_erase p J₀), lc_single_left]
    · intro q hq hqp
      rw [lc_projF_pts hlam hA (Finset.mem_erase.mpr ⟨hqp, hq⟩), map_zero, zero_mul]
    · intro h; exact absurd hp h

include hlam in
/-- **The restored curve.** -/
theorem exists_restored (hsym : IsSymmetric k F) (hw : LinearIndependent k w)
    {W : Submodule k F} (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : BB k F r γ < r) {b : ℕ} (hJ₀ : J₀.card + b = r) (hb : γ + 2 ≤ b)
    (hbB : BB k F r γ < b) (hnum : b + 2 * BB k F r γ + 3 < finrank k F - r)
    (hlvl : ∀ J ⊆ J₀, ∀ u, J.card + u = r → b + 1 ≤ u → u ≤ b + 2 →
      ∃ (K₁ : Type) (_ : Field K₁) (k₁ : Type) (_ : Field k₁) (_ : Algebra k₁ K₁)
        (ε₁ : Ω →+* k₁) (Φ₁ : MvPolynomial (Fin (r + 1)) Ω →+* K₁) (G₁ : Divisor k₁ K₁)
        (P₁ : (F →ₐ[k] Ω) → Place k₁ K₁), IsLvl w lm J (u + BB k F r γ) ε₁ Φ₁ G₁ P₁)
    {G : Divisor k' K'} {P : (F →ₐ[k] Ω) → Place k' K'}
    (C₀ : IsLvl w lm J₀ (b + BB k F r γ) ε Φ G P) :
    ∃ (Φr : MvPolynomial (Fin (r + 1)) Ω →+* K') (Gr : Divisor k' K')
      (Pr : (F →ₐ[k] Ω) → Place k' K'),
      IsLvl w lm ∅ (r + BB k F r γ) ε Φr Gr Pr ∧ Φr.comp (substL (projF w lm J₀)) = Φ := by
  set ι := (algebraMap k' K').comp ε with hι
  set B := BB k F r γ with hB
  have hC := C₀.curve.hC'
  have hdF : r < finrank k F := by omega
  have hJ₀d : J₀.card < finrank k F := by omega
  have hJ₀r : J₀.card + 2 ≤ r + 1 := by omega
  -- the restored coordinates
  have hY : ∀ p, ∃ y : K', p ∈ J₀ → GoodCurve ε (AY ι Φ (pts k w p) y)
      {σ | σ ∉ J₀.erase p} (fun σ => piJ w lm (J₀.erase p) (pts k w σ)) := by
    intro p
    by_cases hp : p ∈ J₀
    · obtain ⟨K₁, _, k₁, _, _, ε₁, Φ₁, G₁, P₁, C₁⟩ :=
        hlvl (J₀.erase p) (Finset.erase_subset p J₀) (b + 1)
          (by have := Finset.card_erase_add_one hp; omega) le_rfl (by omega)
      obtain ⟨y, hy⟩ := goodY_step hlam hsym hw hwW hW2 hd hr subset_rfl hJ₀ hb hbB hp
        (by omega) (by omega) C₀ C₁
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose y hy using hY
  -- a normalization killing `J₀`
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_card hJ₀d
  obtain ⟨ν, hνJ, hν⟩ := exists_nu hlam (fun J hJ σ hσ => piJ_ne_zero hsym hw lm hJ hσ)
    (by omega) hi₀
  have hΦν : Φ (linPoly ν) ≠ 0 :=
    C₀.curve.linPoly_ne hi₀ (by rw [hν J₀ subset_rfl]; exact one_ne_zero)
  -- the places over the points of `J₀`
  have hU : ∀ p, ∃ Q : Place k' K', p ∈ J₀ →
      (NearPt Q ι (AY ι Φ (pts k w p) (y p)) (pts k w p) ∧
        (∀ Q', NearPt Q' ι (AY ι Φ (pts k w p) (y p)) (pts k w p) → Q' = Q) ∧
        y p ∈ riemannRochSpace (G + WeilDivisor.ofPoint Q)) := by
    intro p
    by_cases hp : p ∈ J₀
    · have hpS : p ∈ {σ | σ ∉ J₀.erase p} := Finset.notMem_erase p J₀
      have hAν : AY ι Φ (pts k w p) (y p) (linPoly ν) ≠ 0 := by
        rw [AY_nu hlam hC hp (y p) hνJ]; exact hΦν
      obtain ⟨ν', t, hν', htm, ht, P₀, hP₀, hu⟩ := (hy p hp).uniq hpS hAν
        (gen_AY hlam hC C₀.lam C₀.gen C₀.one hp (y p) hνJ hΦν)
      have hx : piJ w lm (J₀.erase p) (pts k w p) = pts k w p :=
        piJ_pts_self hlam (Finset.erase_subset p J₀) hp (Finset.notMem_erase p J₀)
      beta_reduce at hν' htm hP₀ hu
      rw [hx] at hν' htm hP₀ hu
      refine ⟨P₀, fun _ => ⟨hP₀, fun Q' hQ' => (hu Q' hQ').1, ?_⟩⟩
      exact pole_bound C₀.curve.hC C₀.curve.mem (fun Q' hQ' => (hu Q' hQ').1) hν' htm ht
        (hu P₀ hP₀).2
    · exact ⟨P p, fun h => absurd h hp⟩
  choose Pp hPp using hU
  -- the restored curve
  set Φr := AYs ι Φ J₀ (pts k w) y with hΦr
  set Gr := G + ∑ p ∈ J₀, WeilDivisor.ofPoint (Pp p) with hGr
  set Pr : (F →ₐ[k] Ω) → Place k' K' := fun σ => if σ ∈ J₀ then Pp σ else P σ with hPr
  have hcomp : Φr.comp (substL (projF w lm J₀)) = Φ := AYs_comp_proj hlam hC C₀.lam y
  have hlinr : ∀ c, Φr (linPoly c) = Φ (linPoly c) + ∑ p ∈ J₀, ι (lc c (pts k w p)) * y p :=
    fun c => AYs_lin hC J₀ (pts k w) y c
  have hGG : G ≤ Gr := le_add_of_nonneg_right
    (Finset.sum_nonneg fun p _ => ofPoint_nonneg (Pp p))
  have hGp : ∀ p ∈ J₀, G + WeilDivisor.ofPoint (Pp p) ≤ Gr := by
    intro p hp
    exact add_le_add_right (Finset.single_le_sum (f := fun q => WeilDivisor.ofPoint (Pp q))
      (fun q _ => ofPoint_nonneg (Pp q)) hp) G
  -- nearness at the points outside `J₀`
  have hnear_out : ∀ σ, σ ∉ J₀ → ∃ h : K', ∀ c,
      Near (P σ) ι (h * Φr (linPoly c)) (lc c (pts k w σ)) := by
    intro σ hσ
    have hισ := triv_algebraMap (P σ) ε
    obtain ⟨h₀, hh₀⟩ := C₀.curve.near_lin hσ
    obtain ⟨ν', hν'⟩ := exists_norm (piJ_ne_zero hsym hw lm (J := J₀) (by omega) hσ)
    have hyp : ∀ p ∈ J₀, Near (P σ) ι (h₀ * y p) (lc (lm p) (pts k w σ)) := by
      intro p hp
      have hσp : σ ∉ J₀.erase p := fun h => hσ (Finset.mem_of_mem_erase h)
      obtain ⟨Q, hQ⟩ := (hy p hp).near σ hσp
      have hQ' := hQ.subst (AY_C _ _) (projF w lm J₀) (piJ w lm J₀) (fun c x => lc_projF J₀ c x)
      rw [AY_comp_proj hlam hC C₀.lam hp,
        piJ_piJ hlam subset_rfl (Finset.erase_subset p J₀)] at hQ'
      obtain ⟨_, _, _, _, huq⟩ := C₀.uniq hsym hw hlam hwW hW2 hd subset_rfl hJ₀ hb
        (by omega) hσ
      have hQσ : Q = P σ := (huq Q hQ').1
      subst hQσ
      obtain ⟨hp', hhp⟩ := hQ.lin (AY_C _ _)
      have h1 := hhp (projF w lm J₀ ν')
      rw [AY_proj hlam hC C₀.lam hp, lc_projF,
        piJ_piJ hlam subset_rfl (Finset.erase_subset p J₀), hν'] at h1
      have h2 := hh₀ ν'
      rw [hν'] at h2
      have h3 := near_rescale hισ one_ne_zero h1 h2 (hhp (lm p))
      rw [AY_lin hC, C₀.lam p hp, hlam p hp p hp, if_pos rfl, map_one, one_mul, zero_add,
        lc_lam_piJ hlam (Finset.erase_subset p J₀) hp (Finset.notMem_erase p J₀)] at h3
      exact h3
    refine ⟨h₀, fun c => ?_⟩
    rw [hlinr, mul_add, Finset.mul_sum]
    have hs : Near (P σ) ι (∑ p ∈ J₀, h₀ * (ι (lc c (pts k w p)) * y p))
        (∑ p ∈ J₀, lc (lm p) (pts k w σ) * lc c (pts k w p)) := by
      refine Near.sum _ fun p hp => ?_
      rw [mul_left_comm, mul_comm (lc (lm p) (pts k w σ))]
      exact (near_const _).mul hισ (hyp p hp)
    have := (hh₀ c).add hs
    rwa [lc_piJ, sub_add_cancel] at this
  -- nearness at the points of `J₀`
  have hnear_in : ∀ p, p ∈ J₀ → ∃ h : K', ∀ c,
      Near (Pp p) ι (h * Φr (linPoly c)) (lc c (pts k w p)) := by
    intro p hp
    have hιp := triv_algebraMap (Pp p) ε
    obtain ⟨hP, huq, -⟩ := hPp p hp
    obtain ⟨h, hh⟩ := hP.lin (AY_C _ _)
    have hyp : Near (Pp p) ι (h * y p) 1 := by
      have := hh (lm p)
      rwa [AY_lin hC, C₀.lam p hp, hlam p hp p hp, if_pos rfl, map_one, one_mul,
        zero_add] at this
    have hyq : ∀ q ∈ J₀.erase p, Near (Pp p) ι (h * y q) 0 := by
      intro q hq
      obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hq
      have hpJq : p ∈ J₀.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqp, hp⟩
      obtain ⟨Kq, _, kq, _, _, εq, Φq, Gq, Pq, Cq⟩ :=
        hlvl (J₀.erase q) (Finset.erase_subset q J₀) (b + 1)
          (by have := Finset.card_erase_add_one hq; omega) le_rfl (by omega)
      obtain ⟨Kpq, _, kpq, _, _, εpq, Φpq, Gpq, Ppq, Cpq⟩ :=
        hlvl ((J₀.erase q).erase p) ((Finset.erase_subset p _).trans (Finset.erase_subset q J₀))
          (b + 2) (by
            have h1 := Finset.card_erase_add_one hq
            have h2 := Finset.card_erase_add_one hpJq
            omega) (by omega) le_rfl
      obtain ⟨Q, hQ, g, hgq, hgp⟩ := pair_near hlam hsym hw hwW hW2 hd hr hJ₀ hb hbB hnum C₀
        hp hq (Ne.symm hqp) (hy p hp) (hy q hq) Cq Cpq
      rw [huq Q hQ] at hgq hgp
      exact near_rescale hιp one_ne_zero hgp hyp hgq
    refine ⟨h, fun c => ?_⟩
    have e : Φr (linPoly c) = AY ι Φ (pts k w p) (y p) (linPoly c) +
        ∑ q ∈ J₀.erase p, ι (lc c (pts k w q)) * y q := by
      rw [hlinr, AY_lin hC, ← Finset.add_sum_erase J₀ _ hp, add_assoc]
    rw [e, mul_add, Finset.mul_sum]
    have hs : Near (Pp p) ι (∑ q ∈ J₀.erase p, h * (ι (lc c (pts k w q)) * y q))
        (∑ q ∈ J₀.erase p, lc c (pts k w q) * 0) := by
      refine Near.sum _ fun q hq => ?_
      rw [mul_left_comm]
      exact (near_const _).mul hιp (hyq q hq)
    have := (hh c).add hs
    simpa using this
  refine ⟨Φr, Gr, Pr, ?_, hcomp⟩
  refine
    { hK := C₀.hK
      hdeg := C₀.hdeg
      surj := C₀.surj
      curve := ?_
      degG := ?_
      lam := fun p hp => absurd hp (Finset.notMem_empty p)
      gen := ?_
      one := ?_ }
  · refine ⟨fun c => AYs_C _ _ _ c, fun m => ?_, fun σ _ => ?_, fun σ _ => ?_⟩
    · rw [AYs_X]
      refine add_mem (riemannRochSpace_mono hGG (C₀.curve.mem m)) (Submodule.sum_mem _ ?_)
      intro p hp
      rw [hι, RingHom.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (riemannRochSpace_mono (hGp p hp) (hPp p hp).2.2)
    · rw [piJ_empty]
      have := piJ_ne_zero hsym hw lm (J := ∅) (by simp) (Finset.notMem_empty σ)
      rwa [piJ_empty] at this
    · simp only [piJ_empty]
      by_cases hσ : σ ∈ J₀
      · obtain ⟨h, hh⟩ := hnear_in σ hσ
        refine ⟨h, near_X_of_lin ?_⟩
        intro c
        simp only [hPr, if_pos hσ]
        exact hh c
      · obtain ⟨h, hh⟩ := hnear_out σ hσ
        refine ⟨h, near_X_of_lin ?_⟩
        intro c
        simp only [hPr, if_neg hσ]
        exact hh c
  · rw [hGr, map_add, map_sum]
    have e : ∑ p ∈ J₀, Divisor.degree (WeilDivisor.ofPoint (Pp p)) = (J₀.card : ℤ) := by
      simp only [Divisor.degree_ofPoint, C₀.hdeg, Nat.cast_one, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [e]
    have := C₀.degG
    push_cast at this ⊢
    omega
  · rw [eq_top_iff, ← C₀.gen]
    apply Subfield.closure_mono
    rintro _ ⟨z, rfl⟩
    exact ⟨substL (projF w lm J₀) z, by rw [← RingHom.comp_apply, hcomp]⟩
  · obtain ⟨ν₁, hν₁⟩ := C₀.one
    refine ⟨projF w lm J₀ ν₁, ?_⟩
    rw [← substL_linPoly (projF w lm J₀) (piJ w lm J₀) (fun c x => lc_projF J₀ c x),
      ← RingHom.comp_apply, hcomp, hν₁]

end Restored

end Castelnuovo.PtsC
