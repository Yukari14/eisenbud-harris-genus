import Castelnuovo.EnlargeFits

/-!
# Lemma `enlarge`, part 2: extending the lift from `S` to `W`

Source: `linear_ranges.tex`, Section 4, proof of Lemma `enlarge`, paragraphs "Start with
`A = S`" through "A general member now gives a common defect of degree at most `3e`".

A lift is a partial linear map `ℓ : k^d →ₗ.[k] F` whose domain `A` satisfies `S ≤ A ≤ W`. Its
*maximum defect* is the least `R ≥ 0` with `Fits G R (ℓ a) a` for all `a ∈ A`
(`exists_least_defect`); a general member attains it (`exists_attain`).

* Phase 1 (`phase_one`): while `A ≠ W` and `deg R ≤ e`, the projective dimension theorem
  (`ProjDim.exists_bilin_zero`) gives `t ∈ W \ A` and `u ∈ S \ 0` with `u t ∈ SA`
  (`exists_pair`); the lift extends by `t ↦ v / σ(u)` (`step`).
* Phase 2 (`phase_two`): if `deg R > e` then `dim SA ≥ 3s − 1`, so every `t ∈ W` has a
  denominator; the resulting lifts are additive by uniqueness (`d > 6e`).
* `exists_lift`: a linear lift of all of `W`, extending `σ`, with maximum defect of degree
  `≤ 3e`.
-/

namespace Castelnuovo.Enlarge

open Module TauCeti WithZero AlgebraicGeometry
open scoped Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {d : ℕ} {P : Fin d → Place k F}

/-- `ℓ` represents every vector of its domain with defect at most `R`. -/
def FitsOn (P : Fin d → Place k F) (D R : Divisor k F) (ℓ : (Fin d → k) →ₗ.[k] F) : Prop :=
  ∀ a : ℓ.domain, Fits P D R (ℓ a) a

theorem FitsOn.mono {D R R' : Divisor k F} {ℓ : (Fin d → k) →ₗ.[k] F} (h : FitsOn P D R ℓ)
    (hR : R ≤ R') : FitsOn P D R' ℓ := fun a => (h a).mono hR

/-- The maximum defect exists. -/
theorem exists_least_defect (hF : IsFunctionField k F) {D : Divisor k F}
    {ℓ : (Fin d → k) →ₗ.[k] F} (hne : ∃ R, 0 ≤ R ∧ FitsOn P D R ℓ) :
    ∃ R, IsLeast {R | 0 ≤ R ∧ FitsOn P D R ℓ} R := by
  have hexn : ∃ n : ℕ, ∃ R, (0 ≤ R ∧ FitsOn P D R ℓ) ∧ Divisor.degree R = n := by
    obtain ⟨R, hR⟩ := hne
    exact ⟨(Divisor.degree R).toNat, R, hR,
      (Int.toNat_of_nonneg (Divisor.degree_nonneg hR.1)).symm⟩
  obtain ⟨R, hR, hRn⟩ := Nat.find_spec hexn
  refine ⟨R, hR, fun R' hR' => ?_⟩
  have hinf : 0 ≤ R ⊓ R' ∧ FitsOn P D (R ⊓ R') ℓ :=
    ⟨le_inf hR.1 hR'.1, fun a => (hR.2 a).inf (hR'.2 a)⟩
  have hmin := Nat.find_min' hexn ⟨R ⊓ R', hinf,
    (Int.toNat_of_nonneg (Divisor.degree_nonneg hinf.1)).symm⟩
  have h1 := Divisor.degree_le_of_le (inf_le_left : R ⊓ R' ≤ R)
  have h2 := Divisor.degree_nonneg hinf.1
  have heq := Divisor.eq_of_le_of_degree_eq hF (inf_le_left : R ⊓ R' ≤ R) (by omega)
  exact inf_eq_left.mp heq

/-- A vector outside finitely many subspaces not containing `V`. -/
theorem exists_avoid' [Infinite k] {M : Type*} [AddCommGroup M] [Module k M]
    {V : Submodule k M} {ι : Type*} (s : Finset ι) (p : ι → Submodule k M)
    (h : ∀ i ∈ s, ¬ V ≤ p i) : ∃ v ∈ V, ∀ i ∈ s, v ∉ p i := by
  by_cases hV : V = ⊥
  · refine ⟨0, V.zero_mem, fun i hi => absurd ?_ (h i hi)⟩
    rw [hV]; exact bot_le
  haveI : Nontrivial ↥V := Submodule.nontrivial_iff_ne_bot.mpr hV
  let q : ι → Submodule k ↥V := fun i => if i ∈ s then (p i).comap V.subtype else ⊥
  have hq : ∀ i, q i ≠ ⊤ := by
    intro i
    show (if i ∈ s then (p i).comap V.subtype else ⊥) ≠ ⊤
    split_ifs with hi
    · intro htop
      apply h i hi
      intro x hx
      have : (⟨x, hx⟩ : ↥V) ∈ (p i).comap V.subtype := by rw [htop]; exact Submodule.mem_top
      exact this
    · exact bot_ne_top
  have hcard : (s.card : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _
  obtain ⟨v, -, hv⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt s q hq hcard)
  simp only [Set.mem_iUnion, not_exists] at hv
  refine ⟨v, v.2, fun i hi hvi => hv i hi ?_⟩
  show v ∈ (if i ∈ s then (p i).comap V.subtype else ⊥)
  rw [if_pos hi]
  exact hvi

/-- **A general member attains the maximum defect.** -/
theorem exists_attain [Infinite k] {D R : Divisor k F} {ℓ : (Fin d → k) →ₗ.[k] F}
    (hR : IsLeast {R | 0 ≤ R ∧ FitsOn P D R ℓ} R) :
    ∃ a : ℓ.domain, ∀ R', 0 ≤ R' → Fits P D R' (ℓ a) a → R ≤ R' := by
  let X : Place k F → Submodule k (Fin d → k) := fun Q =>
    { carrier := {x | ∃ hx : x ∈ ℓ.domain,
        Fits P D (R - WeilDivisor.ofPoint Q) (ℓ ⟨x, hx⟩) x}
      add_mem' := by
        rintro x y ⟨hx, hfx⟩ ⟨hy, hfy⟩
        refine ⟨ℓ.domain.add_mem hx hy, ?_⟩
        have e : ℓ ⟨x + y, ℓ.domain.add_mem hx hy⟩ = ℓ ⟨x, hx⟩ + ℓ ⟨y, hy⟩ :=
          ℓ.map_add ⟨x, hx⟩ ⟨y, hy⟩
        rw [e]; exact hfx.add hfy
      zero_mem' := ⟨ℓ.domain.zero_mem, by
        have e : ℓ ⟨0, ℓ.domain.zero_mem⟩ = 0 := ℓ.map_zero
        rw [e]; exact fits_zero _ _⟩
      smul_mem' := by
        rintro c x ⟨hx, hfx⟩
        refine ⟨ℓ.domain.smul_mem c hx, ?_⟩
        have e : ℓ ⟨c • x, ℓ.domain.smul_mem c hx⟩ = c • ℓ ⟨x, hx⟩ := ℓ.map_smul c ⟨x, hx⟩
        rw [e]; exact hfx.smul c }
  have hX : ∀ Q ∈ R.support, ¬ ℓ.domain ≤ X Q := by
    intro Q hQ hle
    have hfit : FitsOn P D (R - WeilDivisor.ofPoint Q) ℓ := fun a => by
      obtain ⟨_, h⟩ := hle a.2; exact h
    have hQ0 : R.coeff Q ≠ 0 := WeilDivisor.mem_support_iff.mp hQ
    have hQ1 : 0 ≤ R.coeff Q := by simpa using WeilDivisor.coeff_le_coeff hR.1.1 Q
    have := hR.2 ⟨sub_point_nonneg hR.1.1 (by omega), hfit⟩
    have h2 := WeilDivisor.coeff_le_coeff this Q
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at h2
    omega
  obtain ⟨a, ha, havoid⟩ := exists_avoid' R.support X hX
  refine ⟨⟨a, ha⟩, fun R' hR'0 hfit => ?_⟩
  by_contra hle
  rw [WeilDivisor.le_iff] at hle
  push Not at hle
  obtain ⟨Q, hQ⟩ := hle
  have hR'Q : 0 ≤ R'.coeff Q := by simpa using WeilDivisor.coeff_le_coeff hR'0 Q
  have hQs : Q ∈ R.support := WeilDivisor.mem_support_iff.mpr (by omega)
  apply havoid Q hQs
  refine ⟨ha, ?_⟩
  refine (hfit.inf (hR.1.2 ⟨a, ha⟩)).mono ?_
  rw [WeilDivisor.le_iff]
  intro Q'
  rw [coeff_inf, WeilDivisor.coeff_sub, coeff_ofPoint_ite]
  split_ifs with h
  · subst h; omega
  · omega

/-! ### Products of the two lifts -/

theorem exists_fits_of_mem_mul {G R : Divisor k F} (hR : 0 ≤ R)
    {σ ℓ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ) (hℓ : FitsOn P G R ℓ)
    {w : Fin d → k} (hw : w ∈ σ.domain * ℓ.domain) : ∃ v, Fits P (G + G) R v w := by
  refine Submodule.mul_induction_on hw (fun x hx y hy => ⟨σ ⟨x, hx⟩ * ℓ ⟨y, hy⟩, ?_⟩)
    (fun x y ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', hv.add hv'⟩)
  have := (hσ ⟨x, hx⟩).mul le_rfl hR (hℓ ⟨y, hy⟩)
  rwa [zero_add] at this

theorem σ_ne_zero {G : Divisor k F} {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {u : Fin d → k} (hu : u ∈ σ.domain) (hu0 : u ≠ 0) : σ ⟨u, hu⟩ ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
  exact (hσ ⟨u, hu⟩).ne_zero (i := i) (by rw [WeilDivisor.coeff_zero]) hi

theorem σ_mem {G : Divisor k F} {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    (u : σ.domain) : σ u ∈ riemannRochSpace G := by
  have := (hσ u).1; rwa [add_zero] at this

/-- **One extension step.** -/
theorem step (hF : IsFunctionField k F) {G R : Divisor k F} (hR : 0 ≤ R)
    (hGP : ∀ i, G.coeff (P i) = 0) {σ ℓ : (Fin d → k) →ₗ.[k] F}
    (hσ : FitsOn P G 0 σ) (hℓ : FitsOn P G R ℓ) {t : Fin d → k} (ht : t ∉ ℓ.domain)
    {u : Fin d → k} (hu : u ∈ σ.domain) (hu0 : u ≠ 0) (hut : u * t ∈ σ.domain * ℓ.domain) :
    ∃ Z : Divisor k F, 0 ≤ Z ∧ Divisor.degree Z = Divisor.degree G ∧
      ∃ ℓ' : (Fin d → k) →ₗ.[k] F, ℓ ≤ ℓ' ∧ ℓ'.domain = ℓ.domain ⊔ k ∙ t ∧
        FitsOn P G (R + Z) ℓ' := by
  obtain ⟨v, hv⟩ := exists_fits_of_mem_mul hR hσ hℓ hut
  have hw0 := σ_ne_zero hσ hu hu0
  set w := σ ⟨u, hu⟩ with hw
  have hZ0 := zeroDiv_nonneg hF hw0 (σ_mem hσ ⟨u, hu⟩)
  have hft := Fits.div hF hR hGP hw0 (hσ ⟨u, hu⟩) hv
  refine ⟨zeroDiv hF G hw0, hZ0, degree_zeroDiv hF G hw0,
    ℓ.supSpanSingleton t (v / w) ht, ⟨le_sup_left, fun x y hxy => ?_⟩, rfl, ?_⟩
  · have hy : (y : Fin d → k) ∈ ℓ.domain := hxy ▸ x.2
    rw [LinearPMap.supSpanSingleton_apply_of_mem ℓ (v / w) ht y hy]
    congr 1
    exact Subtype.ext hxy
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e := LinearPMap.supSpanSingleton_apply_mk ℓ t (v / w) ht y hy c
    simp only [RingHom.id_apply] at e
    show Fits P G (R + zeroDiv hF G hw0) (ℓ.supSpanSingleton t (v / w) ht ⟨y + c • t, hz⟩)
      (y + c • t)
    rw [e]
    exact ((hℓ ⟨y, hy⟩).mono (le_add_of_nonneg_right hZ0)).add (hft.smul c)

/-! ### Zero counts and the projective dimension theorem -/

/-- The labels where `u` vanishes. -/
noncomputable def zeroSet (u : Fin d → k) : Finset (Fin d) := Finset.univ.filter fun i => u i = 0

theorem mul_ne_zero_of_zeroSet {u w : Fin d → k}
    (h : (zeroSet u).card + (zeroSet w).card < d) : u * w ≠ 0 := by
  intro h0
  have hsub : (Finset.univ : Finset (Fin d)) ⊆ zeroSet u ∪ zeroSet w := by
    intro i _
    have := congrFun h0 i
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    simp only [zeroSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact this
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem one_le_finrank_of_ne_bot {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] {X : Submodule k M} (hX : X ≠ ⊥) : 1 ≤ finrank k X :=
  Nat.one_le_iff_ne_zero.mpr fun h => hX (Submodule.finrank_eq_zero.mp h)

/-- The product map `X × Y → XY`. -/
noncomputable def mulBil (X Y : Submodule k (Fin d → k)) : X →ₗ[k] Y →ₗ[k] ↥(X * Y) :=
  LinearMap.mk₂ k (fun x y => ⟨(x : Fin d → k) * y, Submodule.mul_mem_mul x.2 y.2⟩)
    (fun _ _ _ => by ext1; simp [add_mul])
    (fun _ _ _ => by ext1; simp [smul_mul_assoc])
    (fun _ _ _ => by ext1; simp [mul_add])
    (fun _ _ _ => by ext1; simp [mul_smul_comm])

/-- No nontrivial zero of the product gives `dim XY ≥ dim X + dim Y − 1`. -/
theorem finrank_mul_ge_of_noZero [IsAlgClosed k] {X Y : Submodule k (Fin d → k)} (hX : X ≠ ⊥)
    (hY : Y ≠ ⊥) (h : ∀ x ∈ X, ∀ y ∈ Y, x ≠ 0 → y ≠ 0 → x * y ≠ 0) :
    finrank k X + finrank k Y ≤ finrank k ↥(X * Y) + 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := ProjDim.exists_bilin_zero (mulBil X Y)
    (one_le_finrank_of_ne_bot hX) (one_le_finrank_of_ne_bot hY) (by omega)
  apply h x x.2 y y.2 (fun h0 => hx (Subtype.ext h0)) (fun h0 => hy (Subtype.ext h0))
  have := congrArg Subtype.val hxy
  simpa [mulBil] using this

/-- `dim (XW / XA) = dim XW − dim XA` as a subspace of the quotient by `XA`. -/
theorem finrank_quot (X A W : Submodule k (Fin d → k)) (hAW : A ≤ W) :
    finrank k ↥((X * W).map (X * A).mkQ) + finrank k ↥(X * A) = finrank k ↥(X * W) := by
  have h := finrank_map_add_inf_ker_sub (X * A).mkQ (X * W)
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (mul_le_mul' le_rfl hAW)] at h
  exact h

/-- The product map `S × C → SW / SA`. -/
noncomputable def quotBil (S A W C : Submodule k (Fin d → k)) (hCW : C ≤ W) :
    S →ₗ[k] C →ₗ[k] ↥((S * W).map (S * A).mkQ) :=
  LinearMap.mk₂ k
    (fun u t => ⟨(S * A).mkQ ((u : Fin d → k) * (t : Fin d → k)),
      Submodule.mem_map_of_mem (Submodule.mul_mem_mul u.2 (hCW t.2))⟩)
    (fun _ _ _ => by ext1; simp [add_mul])
    (fun _ _ _ => by ext1; simp [smul_mul_assoc])
    (fun _ _ _ => by ext1; simp [mul_add])
    (fun _ _ _ => by ext1; simp [mul_smul_comm])

/-- **Phase 1 pair.** -/
theorem exists_pair [IsAlgClosed k] {S A W : Submodule k (Fin d → k)} (hSA : S ≤ A) (hAW : A ≤ W)
    (hne : A ≠ W) {r c lam e : ℕ} (hS : finrank k S + c = r + 1) (hW : finrank k W = r + 1)
    (hSW : finrank k ↥(S * W) ≤ 2 * r + 1 + lam) (hcl : 2 * c + lam < r)
    (hzS : ∀ u ∈ S, u ≠ 0 → (zeroSet u).card ≤ e)
    (hzW : ∀ w ∈ W, w ≠ 0 → (zeroSet w).card ≤ r) (her : e + r < d) :
    ∃ t ∈ W, t ∉ A ∧ ∃ u ∈ S, u ≠ 0 ∧ u * t ∈ S * A := by
  by_contra hno
  push Not at hno
  have hS0 : S ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hS; omega
  have hA0 : A ≠ ⊥ := fun h => hS0 (eq_bot_iff.mpr (h ▸ hSA))
  have h1 := finrank_mul_ge_of_noZero hS0 hA0 (fun u hu a ha hu0 ha0 =>
    mul_ne_zero_of_zeroSet (by
      have := hzS u hu hu0; have := hzW a (hAW ha) ha0; omega))
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (A.comap W.subtype)
  have hqdim := Submodule.finrank_add_eq_of_isCompl hq
  have hAc : finrank k ↥(A.comap W.subtype) = finrank k A :=
    (Submodule.comapSubtypeEquivOfLe hAW).finrank_eq
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAW hne)
  obtain ⟨C, hC⟩ : ∃ C : Submodule k (Fin d → k), C = q.map W.subtype := ⟨_, rfl⟩
  have hCdim : finrank k C = finrank k q := by rw [hC, Submodule.finrank_map_subtype_eq]
  have hCW : C ≤ W := by rw [hC]; exact Submodule.map_subtype_le W q
  have hCA : ∀ x ∈ C, x ∈ A → x = 0 := by
    intro x hx hxA
    rw [hC] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have h0 := Submodule.disjoint_def.mp hq.disjoint y (by simpa using hxA) hy
    rw [h0]; rfl
  have hC1 : 1 ≤ finrank k C := by omega
  have h2 : finrank k S + finrank k C ≤ finrank k ↥((S * W).map (S * A).mkQ) + 1 := by
    by_contra hlt2
    push Not at hlt2
    have hh : finrank k ↥((S * W).map (S * A).mkQ) + 2 ≤ finrank k ↥S + finrank k ↥C := by
      omega
    obtain ⟨u, hu, t, ht, hut⟩ := ProjDim.exists_bilin_zero
      (quotBil S A W C hCW) (one_le_finrank_of_ne_bot hS0) hC1 hh
    have hmem : (u : Fin d → k) * (t : Fin d → k) ∈ S * A := by
      have := congrArg Subtype.val hut
      simp only [quotBil, LinearMap.mk₂_apply, ZeroMemClass.coe_zero] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have htA : (t : Fin d → k) ∉ A := fun htA => ht (Subtype.ext (hCA _ t.2 htA))
    exact hno _ (hCW t.2) htA u u.2 (fun h0 => hu (Subtype.ext h0)) hmem
  have h3 := finrank_quot S A W hAW
  omega

/-! ### Phase 1 -/

theorem degree_le_of_least_zero {D : Divisor k F} {ℓ : (Fin d → k) →ₗ.[k] F} {R : Divisor k F}
    (hR : IsLeast {R | 0 ≤ R ∧ FitsOn P D R ℓ} R) (h0 : FitsOn P D 0 ℓ) :
    Divisor.degree R ≤ 0 := by
  have := Divisor.degree_le_of_le (hR.2 ⟨le_rfl, h0⟩)
  rwa [map_zero] at this

/-- **Phase 1.** Extend the lift until it covers `W` or its defect exceeds `e`. -/
theorem phase_one [IsAlgClosed k] (hF : IsFunctionField k F) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {W : Submodule k (Fin d → k)} (hSW' : σ.domain ≤ W)
    {r c lam : ℕ} (hS : finrank k σ.domain + c = r + 1) (hW : finrank k W = r + 1)
    (hSW : finrank k ↥(σ.domain * W) ≤ 2 * r + 1 + lam) (hcl : 2 * c + lam < r)
    (hzS : ∀ u ∈ σ.domain, u ≠ 0 → (zeroSet u).card ≤ e)
    (hzW : ∀ w ∈ W, w ≠ 0 → (zeroSet w).card ≤ r) (her : e + r < d) :
    ∃ ℓ : (Fin d → k) →ₗ.[k] F, σ ≤ ℓ ∧ ℓ.domain ≤ W ∧
      ∃ R, IsLeast {R | 0 ≤ R ∧ FitsOn P G R ℓ} R ∧ Divisor.degree R ≤ 2 * e ∧
        (ℓ.domain = W ∨ (e : ℤ) < Divisor.degree R) := by
  suffices H : ∀ n : ℕ, ∀ ℓ : (Fin d → k) →ₗ.[k] F, σ ≤ ℓ → ℓ.domain ≤ W →
      finrank k W - finrank k ℓ.domain = n →
      ∀ R, IsLeast {R | 0 ≤ R ∧ FitsOn P G R ℓ} R → Divisor.degree R ≤ 2 * e →
      ∃ ℓ : (Fin d → k) →ₗ.[k] F, σ ≤ ℓ ∧ ℓ.domain ≤ W ∧
        ∃ R, IsLeast {R | 0 ≤ R ∧ FitsOn P G R ℓ} R ∧ Divisor.degree R ≤ 2 * e ∧
          (ℓ.domain = W ∨ (e : ℤ) < Divisor.degree R) by
    obtain ⟨R0, hR0⟩ := exists_least_defect hF ⟨0, le_rfl, hσ⟩
    have := degree_le_of_least_zero hR0 hσ
    exact H _ σ le_rfl hSW' rfl R0 hR0 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ℓ hσℓ hℓW hn R hR hR2
  by_cases hdone : ℓ.domain = W ∨ (e : ℤ) < Divisor.degree R
  · exact ⟨ℓ, hσℓ, hℓW, R, hR, hR2, hdone⟩
  push Not at hdone
  obtain ⟨t, htW, htA, u, hu, hu0, hut⟩ :=
    exists_pair hσℓ.1 hℓW hdone.1 hS hW hSW hcl hzS hzW her
  obtain ⟨Z, hZ0, hZdeg, ℓ', hℓℓ', hdom, hfit⟩ :=
    step hF hR.1.1 hGP hσ hR.1.2 htA hu hu0 hut
  obtain ⟨R', hR'⟩ := exists_least_defect hF ⟨R + Z, add_nonneg hR.1.1 hZ0, hfit⟩
  have hR'deg : Divisor.degree R' ≤ Divisor.degree (R + Z) :=
    Divisor.degree_le_of_le (hR'.2 ⟨add_nonneg hR.1.1 hZ0, hfit⟩)
  rw [map_add] at hR'deg
  have hdomW : ℓ'.domain ≤ W := by
    rw [hdom]
    exact sup_le hℓW ((Submodule.span_singleton_le_iff_mem _ _).mpr htW)
  have hlt : finrank k ℓ.domain < finrank k ℓ'.domain := by
    apply Submodule.finrank_lt_finrank_of_lt
    rw [hdom]
    exact lt_of_le_of_ne le_sup_left fun h =>
      htA (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self t))
  have hle : finrank k ℓ'.domain ≤ finrank k W := Submodule.finrank_mono hdomW
  exact ih _ (by omega) ℓ' (le_trans hσℓ hℓℓ') hdomW rfl R' hR' (by omega)

/-! ### Phase 2 -/

theorem fits_sum {D R : Divisor k F} {ι : Type*} (s : Finset ι) (cf : ι → k) (fs : ι → F)
    (ts : ι → Fin d → k) (h : ∀ j ∈ s, Fits P D R (fs j) (ts j)) :
    Fits P D R (∑ j ∈ s, cf j • fs j) (∑ j ∈ s, cf j • ts j) := by
  induction s using Finset.induction_on with
  | empty => simpa using fits_zero (P := P) D R
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).smul (cf a)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degree_sup_le {A B : Divisor k F} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Divisor.degree (A ⊔ B) ≤ Divisor.degree A + Divisor.degree B := by
  have : A ⊔ B ≤ A + B := sup_le (le_add_of_nonneg_right hB) (le_add_of_nonneg_left hA)
  have := Divisor.degree_le_of_le this
  rwa [map_add] at this

theorem le_sum3 {A B C : Divisor k F} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    A ≤ A + B + C ∧ B ≤ A + B + C ∧ C ≤ A + B + C := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [WeilDivisor.le_iff] <;> intro Q <;>
    simp only [WeilDivisor.coeff_add] <;>
    have := WeilDivisor.coeff_le_coeff hA Q <;> have := WeilDivisor.coeff_le_coeff hB Q <;>
    have := WeilDivisor.coeff_le_coeff hC Q <;> simp only [WeilDivisor.coeff_zero] at * <;> omega

/-- **Phase 2.** If the defect exceeds `e`, every vector of `W` has a denominator in `S`, and
the resulting lifts form a linear lift of `W` with defect of degree at most `3e`. -/
theorem phase_two [IsAlgClosed k] (hF : IsFunctionField k F)
    (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {W : Submodule k (Fin d → k)}
    {r c lam : ℕ} (hS : finrank k σ.domain + c = r + 1)
    (hSW : finrank k ↥(σ.domain * W) ≤ 2 * r + 1 + lam) (hcl : 2 * c + lam < r)
    (hzS : ∀ u ∈ σ.domain, u ≠ 0 → (zeroSet u).card ≤ e) (hd7 : 7 * e < d)
    {ℓ : (Fin d → k) →ₗ.[k] F} (hσℓ : σ ≤ ℓ) (hℓW : ℓ.domain ≤ W) {R : Divisor k F}
    (hR : IsLeast {R | 0 ≤ R ∧ FitsOn P G R ℓ} R) (hR2 : Divisor.degree R ≤ 2 * e)
    (hRe : (e : ℤ) < Divisor.degree R) :
    ∃ τ : (Fin d → k) →ₗ.[k] F, ℓ ≤ τ ∧ τ.domain = W ∧
      ∃ R', IsLeast {R | 0 ≤ R ∧ FitsOn P G R τ} R' ∧ Divisor.degree R' ≤ 3 * e := by
  have hR0 := hR.1.1
  have hRnn := Divisor.degree_nonneg hR0
  set S := σ.domain with hSdef
  set A := ℓ.domain with hAdef
  obtain ⟨t0, ht0⟩ := exists_attain hR
  have hSA : S ≤ A := hσℓ.1
  -- (b) `u t₀ ∉ S²` for `u ≠ 0`
  have hclaim : ∀ u ∈ S, u ≠ 0 → u * (t0 : Fin d → k) ∉ S * S := by
    intro u hu hu0 hmem
    obtain ⟨v, hv⟩ := exists_fits_of_mem_mul le_rfl hσ hσ hmem
    have hw0 := σ_ne_zero hσ hu hu0
    have hZ0 := zeroDiv_nonneg hF hw0 (σ_mem hσ ⟨u, hu⟩)
    have hZd := degree_zeroDiv hF G hw0
    have hfd := Fits.div hF le_rfl hGP hw0 (hσ ⟨u, hu⟩) hv
    rw [zero_add] at hfd
    have hsup := degree_sup_le hR0 hZ0
    have heq : ℓ t0 = v / σ ⟨u, hu⟩ :=
      Fits.eq hF hdeg hP hGP (hR.1.2 t0) hfd (by omega)
    rw [← heq] at hfd
    have := Divisor.degree_le_of_le (ht0 _ hZ0 hfd)
    omega
  have hS0 : S ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hS; omega
  -- (c), (d): `dim SA ≥ 3s − 1`
  have hSS := finrank_mul_ge_of_noZero hS0 hS0 (fun u hu u' hu' hu0 hu0' =>
    mul_ne_zero_of_zeroSet (by
      have := hzS u hu hu0; have := hzS u' hu' hu0'; omega))
  set T := S.map (LinearMap.mulRight k (t0 : Fin d → k)) with hTdef
  have hTker : S ⊓ LinearMap.ker (LinearMap.mulRight k (t0 : Fin d → k)) = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, hk⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply] at hk
    by_contra hu0
    exact hclaim u hu hu0 (hk ▸ Submodule.zero_mem _)
  have hT := finrank_map_add_inf_ker_sub (LinearMap.mulRight k (t0 : Fin d → k)) S
  rw [hTker, finrank_bot, add_zero, ← hTdef] at hT
  have hST : S * S ⊓ T = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx2
    rw [LinearMap.mulRight_apply] at hx1 ⊢
    by_contra h0
    have hu0 : u ≠ 0 := by rintro rfl; exact h0 (by simp)
    exact hclaim u hu hu0 hx1
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S * S) T
  rw [hST, finrank_bot, add_zero] at hsup
  have hsupA : S * S ⊔ T ≤ S * A := by
    refine sup_le (mul_le_mul' le_rfl hSA) ?_
    rintro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mul_mem_mul hu t0.2
  have hSA3 := Submodule.finrank_mono hsupA
  -- (e) every `t ∈ W` has a denominator
  have hden : ∀ t ∈ W, ∃ u ∈ S, u ≠ 0 ∧ u * t ∈ S * A := by
    intro t ht
    let φ : S →ₗ[k] ↥((S * W).map (S * A).mkQ) :=
      { toFun := fun u => ⟨(S * A).mkQ ((u : Fin d → k) * t),
          Submodule.mem_map_of_mem (Submodule.mul_mem_mul u.2 ht)⟩
        map_add' := fun _ _ => by ext1; simp [add_mul]
        map_smul' := fun _ _ => by ext1; simp [smul_mul_assoc] }
    have hY := finrank_quot S A W hℓW
    have hlt : finrank k ↥((S * W).map (S * A).mkQ) < finrank k ↥S := by omega
    have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := φ) hlt
    obtain ⟨u, hu, hu0⟩ := Submodule.ne_bot_iff _ |>.mp hker
    refine ⟨u, u.2, fun h0 => hu0 (Subtype.ext h0), ?_⟩
    have := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  -- (f) lifts of each vector
  have hlift : ∀ t ∈ W, ∃ f : F, ∃ Z : Divisor k F, 0 ≤ Z ∧ Divisor.degree Z = e ∧
      Fits P G (R + Z) f t := by
    intro t ht
    obtain ⟨u, hu, hu0, hut⟩ := hden t ht
    obtain ⟨v, hv⟩ := exists_fits_of_mem_mul hR0 hσ hR.1.2 hut
    have hw0 := σ_ne_zero hσ hu hu0
    exact ⟨v / σ ⟨u, hu⟩, zeroDiv hF G hw0, zeroDiv_nonneg hF hw0 (σ_mem hσ ⟨u, hu⟩),
      by rw [degree_zeroDiv, he], Fits.div hF hR0 hGP hw0 (hσ ⟨u, hu⟩) hv⟩
  choose g Zf hZf0 hZfd hg using fun (t : W) => hlift t.1 t.2
  -- (g) linearity
  have hadd : ∀ x y : W, g (x + y) = g x + g y := by
    intro x y
    obtain ⟨h1, h2, h3⟩ := le_sum3 (hZf0 x) (hZf0 y) (hZf0 (x + y))
    refine Fits.eq hF hdeg hP hGP (hg (x + y)) (R' := R + (Zf x + Zf y + Zf (x + y)))
      (((hg x).mono (add_le_add_right h1 R)).add ((hg y).mono (add_le_add_right h2 R))) ?_
    rw [sup_eq_right.mpr (add_le_add_right h3 R), map_add, map_add, map_add, hZfd, hZfd,
      hZfd, he]
    omega
  have hsmul : ∀ (c : k) (x : W), g (c • x) = c • g x := by
    intro c x
    have h1 := ((hg x).smul c).mono (add_le_add_right
      (le_add_of_nonneg_right (hZf0 (c • x))) R)
    refine Fits.eq hF hdeg hP hGP (hg (c • x)) (R' := R + (Zf x + Zf (c • x))) h1 ?_
    have hs : (R + Zf (c • x)) ⊔ (R + (Zf x + Zf (c • x))) = R + (Zf x + Zf (c • x)) :=
      sup_eq_right.mpr (add_le_add_right (le_add_of_nonneg_left (hZf0 x)) R)
    rw [hs, map_add, map_add, hZfd, hZfd, he]
    omega
  let τ0 : W →ₗ[k] F :=
    { toFun := g
      map_add' := hadd
      map_smul' := hsmul }
  let τ : (Fin d → k) →ₗ.[k] F := ⟨W, τ0⟩
  -- (h) `τ` extends `ℓ`
  have hℓτ : ℓ ≤ τ := by
    refine ⟨hℓW, fun x y hxy => ?_⟩
    show ℓ x = g y
    refine Fits.eq hF hdeg hP hGP (hR.1.2 x) (R' := R + Zf y) ?_ ?_
    · rw [hxy]; exact hg y
    · rw [sup_eq_right.mpr (le_add_of_nonneg_right (hZf0 y)), map_add, hZfd, he]
      omega
  -- (i) a uniform bound
  let b := Module.finBasis k W
  have hunif : FitsOn P G (R + ∑ j, Zf (b j)) τ := by
    intro y
    have hy := b.sum_repr y
    have hfits := fits_sum (P := P) (D := G) (R := R + ∑ j, Zf (b j)) Finset.univ
      (fun j => b.repr y j) (fun j => g (b j)) (fun j => ((b j : W) : Fin d → k))
      (fun j _ => (hg (b j)).mono (add_le_add_right
        (Finset.single_le_sum (fun j _ => hZf0 (b j)) (Finset.mem_univ j)) R))
    have e1 : τ y = ∑ j, b.repr y j • g (b j) := by
      show τ0 y = _
      conv_lhs => rw [← hy]
      rw [map_sum]
      simp only [map_smul]
      rfl
    have e2 : ((y : W) : Fin d → k) = ∑ j, b.repr y j • ((b j : W) : Fin d → k) := by
      have := congrArg Subtype.val hy.symm
      rw [this, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
    rw [e1, e2]
    exact hfits
  have hunif0 : 0 ≤ R + ∑ j, Zf (b j) :=
    add_nonneg hR0 (Finset.sum_nonneg fun j _ => hZf0 (b j))
  obtain ⟨R', hR'⟩ := exists_least_defect hF ⟨_, hunif0, hunif⟩
  obtain ⟨t1, ht1⟩ := exists_attain hR'
  have h1 := ht1 (R + Zf t1) (add_nonneg hR0 (hZf0 t1)) (hg t1)
  have h2 := Divisor.degree_le_of_le h1
  rw [map_add, hZfd] at h2
  exact ⟨τ, hℓτ, rfl, R', hR', by omega⟩

/-! ### The lift -/

/-- A nonzero vector of `S` vanishes on at most `e` labels. -/
theorem zeroSet_card_le (hF : IsFunctionField k F) (hdeg : ∀ Q : Place k F, Q.degree = 1)
    (hP : Function.Injective P) {G : Divisor k F} (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ}
    (he : Divisor.degree G = e) {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {u : Fin d → k} (hu : u ∈ σ.domain) (hu0 : u ≠ 0) : (zeroSet u).card ≤ e := by
  have hw0 := σ_ne_zero hσ hu hu0
  have hZ0 := zeroDiv_nonneg hF hw0 (σ_mem hσ ⟨u, hu⟩)
  have hle : marked P (zeroSet u) ≤ zeroDiv hF G hw0 := by
    rw [WeilDivisor.le_iff]
    intro Q
    by_cases hQ : ∃ i ∈ zeroSet u, P i = Q
    · obtain ⟨i, hi, rfl⟩ := hQ
      rw [coeff_marked_of_mem P hP hi, coeff_zeroDiv, hGP i, zero_add]
      have hui : u i = 0 := by simpa [zeroSet] using hi
      exact (hσ ⟨u, hu⟩).one_le_ord hw0 (by rw [WeilDivisor.coeff_zero]) hui
    · push Not at hQ
      rw [coeff_marked_of_forall_ne P hQ]
      simpa using WeilDivisor.coeff_le_coeff hZ0 Q
  have := Divisor.degree_le_of_le hle
  rw [degree_marked P hdeg, degree_zeroDiv, he] at this
  exact_mod_cast this

/-- **The lift of `W`** (`linear_ranges.tex`, Lemma `enlarge`, through "a common defect of
degree at most `3e`"). -/
theorem exists_lift [IsAlgClosed k] (hF : IsFunctionField k F)
    (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {W : Submodule k (Fin d → k)} (hSW' : σ.domain ≤ W)
    {r c lam : ℕ} (hS : finrank k σ.domain + c = r + 1) (hW : finrank k W = r + 1)
    (hSW : finrank k ↥(σ.domain * W) ≤ 2 * r + 1 + lam) (hcl : 2 * c + lam < r)
    (hzW : ∀ w ∈ W, w ≠ 0 → (zeroSet w).card ≤ r) (her : e + r < d) (hd7 : 7 * e < d) :
    ∃ τ : (Fin d → k) →ₗ.[k] F, σ ≤ τ ∧ τ.domain = W ∧
      ∃ R, IsLeast {R | 0 ≤ R ∧ FitsOn P G R τ} R ∧ Divisor.degree R ≤ 3 * e := by
  have hzS : ∀ u ∈ σ.domain, u ≠ 0 → (zeroSet u).card ≤ e :=
    fun u hu hu0 => zeroSet_card_le hF hdeg hP hGP he hσ hu hu0
  obtain ⟨ℓ, hσℓ, hℓW, R, hR, hR2, hcase⟩ :=
    phase_one hF hGP he hσ hSW' hS hW hSW hcl hzS hzW her
  rcases hcase with hdom | hRe
  · exact ⟨ℓ, hσℓ, hdom, R, hR, by omega⟩
  · obtain ⟨τ, hℓτ, hτ, R', hR', hR'd⟩ :=
      phase_two hF hdeg hP hGP he hσ hS hSW hcl hzS hd7 hσℓ hℓW hR hR2 hRe
    exact ⟨τ, le_trans hσℓ hℓτ, hτ, R', hR', hR'd⟩

end Castelnuovo.Enlarge
