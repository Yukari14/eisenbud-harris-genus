import Castelnuovo.UPT
import Castelnuovo.PlaceBridge
import Castelnuovo.TerminalLemma
import Castelnuovo.InvCubic

/-!
# Lemma `lem:secondseries` (a product bound for a second linear series)

Source: `eh_large_ranges.tex`, §5, Lemma `lem:secondseries`. Let `U ∋ 1` be the coordinate
series of a curve (`dim U = r + 1`, generating, exact pole divisor `G` of degree `e`) and `V`
any space of functions of dimension `b`. If `r ≤ s ≤ 2r − 1`, `b ≥ s − r + 2`,
`b ≥ r + 2` when `s = 2r − 1`, and `dim UV ≤ b + s`, then `e ≤ s`.

The input is `SecondSeriesGeneral`: at a general hyperplane section of `U` the second series `V`
separates as many points as its rank allows. With it, `UPT.mix_gen` gives
`dim UV ≥ b + min(e, r + m − 1)`. In the case `s = 2r − 1` with `V` not birational, the bound
comes instead from Lemma `lem:filtration` with `q = 2` (`finrank_mul_ge_of_not_birational`),
proved here from the product bound `dim XY ≥ dim X + dim Y − 1` in a function field.

The statement over a field of characteristic zero descends from the algebraic closure along the
constant field extension, as for `(inc)` and `mix` in `UPT.lean`.
-/

namespace Castelnuovo.Inverse

open Module TauCeti WithZero AlgebraicGeometry Castelnuovo.Enlarge Castelnuovo.UPT
  Castelnuovo.LocalSmooth
open scoped IntermediateField Classical

/-- **Uniform position of a second series on a general hyperplane section** (classical;
characteristic zero). It is a consequence of Harris's uniform position theorem in the
full-symmetric-monodromy form: the monodromy of a general hyperplane section of the curve
defined by `U` is the full symmetric group, so any `r = dim U − 1` points of the section behave
like `r` general points of the curve, also for the image of the curve under a second series `V`.

For a birational `U` with exact pole divisor `G` and any `V ⊆ L(G₁)`, some `f ∈ U` cuts out
`deg G` distinct places off `G` and `G₁`, where `U` separates `r − 1` points, `V` separates
`min(dim V, r) − 1` points, and, if `V` is birational with `dim V ≥ r + 2`, `V` separates `r`
points. -/
def SecondSeriesGeneral : Prop :=
  ∀ (k₀ : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] (K : Type) [Field K] [Algebra k₀ K]
    (hK : IsFunctionField k₀ K) (U V : Submodule k₀ K) (G G₁ : Divisor k₀ K), Birational U →
    IsLeast {D | U ≤ riemannRochSpace D} G → V ≤ riemannRochSpace G₁ →
    ∃ f ∈ U, ∃ hf0 : f ≠ 0, ∃ Q : Fin (Divisor.degree G).toNat → Place k₀ K,
      ∃ hQd : ∀ j, (Q j).degree = 1,
        Function.Injective Q ∧ zeroDiv hK G hf0 = marked Q Finset.univ ∧
        (∀ j, G.coeff (Q j) = 0) ∧ (∀ j, G₁.coeff (Q j) = 0) ∧
        Separates (evalOn Q hQd U) (finrank k₀ U - 2) ∧
        Separates (evalOn Q hQd V) (min (finrank k₀ V) (finrank k₀ U - 1) - 1) ∧
        (Birational V → finrank k₀ U + 1 ≤ finrank k₀ V →
          Separates (evalOn Q hQd V) (finrank k₀ U - 1))

section Filtration

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Multiplying the second factor by a nonzero constant function does not change dimensions. -/
theorem finrank_mul_span_singleton (U V : Submodule k K) {c : K} (hc : c ≠ 0) :
    finrank k ↥(U * (Submodule.span k {c} * V)) = finrank k ↥(U * V) := by
  rw [mul_left_comm, span_singleton_mul_eq_map]
  have hinj : Function.Injective (LinearMap.mulLeft k c) := fun x y h => by
    simpa [LinearMap.mulLeft_apply, hc] using h
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

theorem finrank_span_singleton_mul (V : Submodule k K) {c : K} (hc : c ≠ 0) :
    finrank k ↥(Submodule.span k {c} * V) = finrank k V := by
  rw [span_singleton_mul_eq_map]
  have hinj : Function.Injective (LinearMap.mulLeft k c) := fun x y h => by
    simpa [LinearMap.mulLeft_apply, hc] using h
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

/-- **Lemma `lem:filtration` with `q ≥ 2`.** If `U ∋ 1` generates `K` and `V ≠ 0` is not
birational, then `dim UV ≥ dim U + 2 (dim V − 1)`. -/
theorem finrank_mul_ge_of_not_birational (hK : IsFunctionField k K) {P : Place k K}
    (hP : P.degree = 1) {U V : Submodule k K} [FiniteDimensional k U] [FiniteDimensional k V]
    (h1 : (1 : K) ∈ U) (hgen : IntermediateField.adjoin k (U : Set K) = ⊤) (hV : V ≠ ⊥)
    (hbir : ¬ Birational V) :
    finrank k U + 2 * (finrank k V - 1) ≤ finrank k ↥(U * V) := by
  obtain ⟨v₀, hv₀V, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  set V' := Submodule.span k {v₀⁻¹} * V with hV'
  have hinv : v₀⁻¹ ≠ 0 := inv_ne_zero hv₀
  have hdV : finrank k V' = finrank k V := finrank_span_singleton_mul V hinv
  have hdUV : finrank k ↥(U * V') = finrank k ↥(U * V) := finrank_mul_span_singleton U V hinv
  haveI : FiniteDimensional k V' := by
    rw [hV', span_singleton_mul_eq_map]; infer_instance
  set L' := IntermediateField.adjoin k (V' : Set K) with hL'
  have hV'L : ∀ x ∈ V', x ∈ L' := fun x hx => IntermediateField.subset_adjoin k _ hx
  have hL'top : L' ≠ ⊤ := by
    intro htop
    apply hbir
    refine ⟨v₀, hv₀V, hv₀, ?_⟩
    rw [← htop, hL']
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hV', SetLike.mem_coe, Submodule.mem_span_singleton_mul]
      exact ⟨y, hy, by show v₀⁻¹ * y = y / v₀; rw [div_eq_inv_mul]⟩
    · intro hx
      rw [hV', SetLike.mem_coe, Submodule.mem_span_singleton_mul] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, by show y / v₀ = v₀⁻¹ * y; rw [div_eq_inv_mul]⟩
  obtain ⟨u₂, hu₂U, hu₂L⟩ : ∃ u ∈ U, u ∉ L' := by
    by_contra hall
    push_neg at hall
    apply hL'top
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx => hall x hx
  -- an `L'`-linear functional `β` with `β 1 = 0`, `β u₂ = 1`
  have hnot : u₂ ∉ Submodule.span L' {(1 : K)} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    apply hu₂L
    rw [← ha, Algebra.smul_def, mul_one]
    exact a.2
  obtain ⟨f, hfu, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  set β : K →ₗ[L'] L' := (f u₂)⁻¹ • f with hβ
  have hβ1 : β 1 = 0 := by
    have : f 1 ∈ (Submodule.span L' {(1 : K)}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rw [hfp, Submodule.mem_bot] at this
    simp [hβ, this]
  have hβu : β u₂ = 1 := by simp [hβ, inv_mul_cancel₀ hfu]
  let βk : K →ₗ[k] K := L'.val.toLinearMap.comp (β.restrictScalars k)
  have hβk : ∀ x, βk x = (β x : K) := fun x => rfl
  have key : ∀ u v, v ∈ L' → βk (u * v) = βk u * v := by
    intro u v hv
    have : u * v = (⟨v, hv⟩ : L') • u := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [hβk, hβk, this, map_smul, smul_eq_mul, IntermediateField.coe_mul, mul_comm]
  -- the two pieces of `U`
  set A := U ⊓ LinearMap.ker βk with hA
  set B := U.map βk with hB
  have hAB := finrank_map_add_inf_ker_sub βk U
  haveI hfinX : FiniteDimensional k ↥(U * V') :=
    Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 inferInstance).mul
      (Module.Finite.iff_fg.1 inferInstance))
  have hX := finrank_map_add_inf_ker_sub βk (U * V')
  haveI : FiniteDimensional k A := Submodule.finiteDimensional_of_le inf_le_left
  have hA0 : A ≠ ⊥ := by
    intro h
    have : (1 : K) ∈ A := ⟨h1, by simp [LinearMap.mem_ker, hβk, hβ1]⟩
    rw [h, Submodule.mem_bot] at this
    exact one_ne_zero this
  have hB0 : B ≠ ⊥ := by
    intro h
    have : βk u₂ ∈ B := Submodule.mem_map_of_mem hu₂U
    rw [h, Submodule.mem_bot, hβk, hβu] at this
    exact one_ne_zero this
  have hV'0 : V' ≠ ⊥ := by
    intro h
    have : finrank k V' = 0 := by rw [h]; exact finrank_bot k K
    have hV1 : 0 < finrank k V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hv₀V⟩, fun h => hv₀ (congrArg Subtype.val h)⟩
    omega
  have hAV : A * V' ≤ U * V' ⊓ LinearMap.ker βk := by
    rw [Submodule.mul_le]
    intro a ha v hv
    refine ⟨Submodule.mul_mem_mul ha.1 hv, ?_⟩
    show βk (a * v) = 0
    rw [key a v (hV'L v hv)]
    have : βk a = 0 := ha.2
    rw [this, zero_mul]
  have hBV : B * V' ≤ (U * V').map βk := by
    rw [Submodule.mul_le]
    rintro _ ⟨u, hu, rfl⟩ v hv
    rw [← key u v (hV'L v hv)]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hu hv)
  have h1' := finrank_mul_ge_of_place P hP A V' hA0 hV'0
  have h2' := finrank_mul_ge_of_place P hP B V' hB0 hV'0
  have h3 := Submodule.finrank_mono hAV
  have h4 := Submodule.finrank_mono hBV
  have hVpos : 1 ≤ finrank k V' := by
    rw [hdV]; exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hv₀V⟩, fun h => hv₀ (congrArg Subtype.val h)⟩
  have hAe : finrank k A = finrank k ↥(U ⊓ LinearMap.ker βk) := rfl
  have hBe : finrank k B = finrank k ↥(U.map βk) := rfl
  rw [← hdUV]
  rw [hdV] at h1' h2' hVpos
  omega

end Filtration

section Closed

variable {k₀ K : Type} [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field K] [Algebra k₀ K]

/-- **Lemma `lem:secondseries`** over an algebraically closed field of characteristic zero. -/
theorem secondSeries_closed (hsec : SecondSeriesGeneral) (hK : IsFunctionField k₀ K)
    {U V : Submodule k₀ K} {G G₁ : Divisor k₀ K} (h1 : (1 : K) ∈ U)
    (hgen : IntermediateField.adjoin k₀ (U : Set K) = ⊤)
    (hG : IsLeast {D | U ≤ riemannRochSpace D} G) (hVG : V ≤ riemannRochSpace G₁) {r s : ℕ}
    (hU : finrank k₀ U = r + 1) (hrs : r ≤ s) (hs : s + 1 ≤ 2 * r)
    (hb : s + 2 ≤ r + finrank k₀ V) (hb' : s + 1 = 2 * r → r + 2 ≤ finrank k₀ V)
    (hUV : finrank k₀ ↥(U * V) ≤ finrank k₀ V + s) : Divisor.degree G ≤ s := by
  by_contra hlt
  push_neg at hlt
  have hbir : Birational U :=
    ⟨1, h1, one_ne_zero, by simpa only [div_one, Set.image_id'] using hgen⟩
  obtain ⟨f, hfU, hf0, Q, hQd, hQinj, hzero, hQG, hQG₁, hsU, hsV, hsV'⟩ :=
    hsec k₀ K hK U V G G₁ hbir hG hVG
  haveI : FiniteDimensional k₀ (riemannRochSpace G₁) := finiteDimensional_riemannRochSpace hK G₁
  haveI : FiniteDimensional k₀ V := Submodule.finiteDimensional_of_le hVG
  haveI : FiniteDimensional k₀ (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  haveI : FiniteDimensional k₀ U := Submodule.finiteDimensional_of_le hG.1
  have hmix : ∀ a, Separates (evalOn Q hQd V) a →
      finrank k₀ V + min (Divisor.degree G).toNat (a + (finrank k₀ U - 2) + 1) ≤
        finrank k₀ ↥(V * U) := fun a ha =>
    mix_gen hK hQinj hQd hVG hQG₁ hG.1 hQG hfU hf0 hzero ha hsU
  have he : s + 1 ≤ (Divisor.degree G).toNat := by omega
  rw [mul_comm] at hUV
  rw [hU] at hmix hsV hsV'
  rcases Nat.lt_or_ge (s + 1) (2 * r) with hsl | hse
  · have h := hmix _ hsV
    have hm : s + 1 ≤ min (finrank k₀ V) (r + 1 - 1) - 1 + (r + 1 - 2) + 1 := by
      rcases le_total (finrank k₀ V) (r + 1 - 1) with h' | h'
      · rw [min_eq_left h']; omega
      · rw [min_eq_right h']; omega
    have : s + 1 ≤ min (Divisor.degree G).toNat
        (min (finrank k₀ V) (r + 1 - 1) - 1 + (r + 1 - 2) + 1) := le_min he hm
    omega
  · have hs2 : s + 1 = 2 * r := by omega
    have hb2 := hb' hs2
    by_cases hbV : Birational V
    · have h := hmix _ (hsV' hbV (by omega))
      have : s + 1 ≤ min (Divisor.degree G).toNat (r + 1 - 1 + (r + 1 - 2) + 1) :=
        le_min he (by omega)
      omega
    · obtain ⟨P⟩ := Place.nonempty hK
      have hP : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK
      have hV0 : V ≠ ⊥ := by
        intro h0
        rw [h0, finrank_bot] at hb2
        omega
      have h := finrank_mul_ge_of_not_birational hK hP h1 hgen hV0 hbV
      rw [hU, mul_comm U V] at h
      omega

end Closed

section Descent

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K']

/-- The exact pole divisor of `k' ⊗ V` is the conorm of that of `V`. -/
theorem isLeast_conorm [Algebra.IsSeparable k k'] [Algebra.IsIntegral K K']
    [∀ P : Place k K, Finite {P' : Place k' K' // P'.restrict k K = P}] (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤) {V : Submodule k K}
    {G : Divisor k K} (hG : IsLeast {D | V ≤ riemannRochSpace D} G) :
    IsLeast {D | bc k' K' V ≤ riemannRochSpace D} (Divisor.conorm k' K' G) := by
  have hLG : riemannRochSpace (Divisor.conorm k' K' G) = bc k' K' (riemannRochSpace G) :=
    riemannRochSpace_conorm_eq_span hKk h hK G
  refine ⟨?_, fun D' hD' => ?_⟩
  · show bc k' K' V ≤ riemannRochSpace (Divisor.conorm k' K' G)
    rw [hLG]
    exact bc_mono hG.1
  · have hD'' : bc k' K' V ≤ riemannRochSpace D' := hD'
    apply sub_nonneg.mp
    rw [WeilDivisor.nonneg_iff]
    intro P'
    rw [WeilDivisor.coeff_sub, Divisor.coeff_conorm,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one,
      one_mul]
    set P := P'.restrict k K
    obtain ⟨v, hvV, hv0, hvP⟩ : ∃ v ∈ V, v ≠ 0 ∧ P.ord v = -G.coeff P := by
      by_contra hno
      push_neg at hno
      have hle : V ≤ riemannRochSpace (G - WeilDivisor.ofPoint P) := by
        intro v hv
        by_cases hv0 : v = 0
        · rw [hv0]; exact zero_mem _
        rw [mem_riemannRochSpace_iff_neg_le_ord hv0]
        intro Q
        have hQ := (mem_riemannRochSpace_iff_neg_le_ord hv0).mp (hG.1 hv) Q
        by_cases hQP : Q = P
        · subst hQP
          have := hno v hv hv0
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]
          omega
        · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP]
          omega
      have hP := (WeilDivisor.nonneg_iff _).mp (sub_nonneg.mpr (hG.2 hle)) P
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hP
      omega
    have hv' : algebraMap K K' v ∈ riemannRochSpace D' := hD'' (subset_bc V hvV)
    have hv'0 : algebraMap K K' v ≠ 0 := (map_ne_zero _).mpr hv0
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hv'0).mp hv' P'
    rw [Place.ord_algebraMap_restrict k K P' v,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one,
      one_mul, hvP] at hord
    omega

end Descent

/-- **Lemma `lem:secondseries`** over a field of characteristic zero, for a function field with
exact constants: if `U ∋ 1` (`dim U = r + 1`) generates `K` with exact pole divisor `G`, `V` is
a space of functions with `r ≤ s ≤ 2r − 1`, `dim V ≥ s − r + 2`, `dim V ≥ r + 2` when
`s = 2r − 1`, and `dim UV ≤ dim V + s`, then `deg G ≤ s`. -/
theorem secondSeries {k : Type} [Field k] [CharZero k] (hsec : SecondSeriesGeneral)
    {K : Type} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K) {U V : Submodule k K} {G G₁ : Divisor k K}
    (h1 : (1 : K) ∈ U) (hgen : IntermediateField.adjoin k (U : Set K) = ⊤)
    (hG : IsLeast {D | U ≤ riemannRochSpace D} G) (hVG : V ≤ riemannRochSpace G₁) {r s : ℕ}
    (hU : finrank k U = r + 1) (hrs : r ≤ s) (hs : s + 1 ≤ 2 * r)
    (hb : s + 2 ≤ r + finrank k V) (hb' : s + 1 = 2 * r → r + 2 ≤ finrank k V)
    (hUV : finrank k ↥(U * V) ≤ finrank k V + s) : Divisor.degree G ≤ s := by
  obtain ⟨F', k', hac, hint, h⟩ := exists_algClosed_compositum (k := k) K
  haveI := hac
  haveI := hint
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.IsAlgebraic K F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  haveI : Algebra.IsIntegral K F' := inferInstance
  haveI : ∀ P : Place k K, Finite {P' : Place k' F' // P'.restrict k K = P} := fun P =>
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK h P).to_subtype
  have hK' : IsFunctionField k' F' := hK.of_constantCompositum_eq_top h
  haveI : FiniteDimensional k (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  haveI : FiniteDimensional k (riemannRochSpace G₁) := finiteDimensional_riemannRochSpace hK G₁
  haveI : FiniteDimensional k (riemannRochSpace (G + G₁)) :=
    finiteDimensional_riemannRochSpace hK _
  haveI : FiniteDimensional k U := Submodule.finiteDimensional_of_le hG.1
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le hVG
  haveI : FiniteDimensional k ↥(U * V) := Submodule.finiteDimensional_of_le
    (Submodule.mul_le.mpr fun u hu v hv => mul_mem_riemannRochSpace_add (hG.1 hu) (hVG hv))
  have hG' := isLeast_conorm (k' := k') (K' := F') hK hKk h hG
  have hV' : bc k' F' V ≤ riemannRochSpace (Divisor.conorm k' F' G₁) := by
    rw [riemannRochSpace_conorm_eq_span hKk h hK G₁]
    exact bc_mono hVG
  have h1' : (1 : F') ∈ bc k' F' U := by simpa using subset_bc (k' := k') (K' := F') U h1
  have hgen' : IntermediateField.adjoin k' ((bc k' F' U : Submodule k' F') : Set F') = ⊤ := by
    rw [eq_top_iff, ← adjoin_image_eq_top_of_constantCompositum_eq_top hgen h]
    exact IntermediateField.adjoin.mono _ _ _ Submodule.subset_span
  have hdeg : Divisor.degree (Divisor.conorm k' F' G) = Divisor.degree G :=
    Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h G
  have hmain := secondSeries_closed hsec hK' h1' hgen' hG' hV' (r := r) (s := s)
    (by rw [finrank_bc hKk]; exact hU) hrs hs (by rw [finrank_bc hKk]; exact hb)
    (by rw [finrank_bc hKk]; exact hb')
    (by rw [← bc_mul, finrank_bc hKk, finrank_bc hKk]; exact hUV)
  rwa [hdeg] at hmain

end Castelnuovo.Inverse
