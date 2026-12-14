import Castelnuovo.EnlargeSym
import Castelnuovo.PointEnd

/-!
# End of the point theorem at a symmetric point

`linear_ranges.tex`, §7, "End of the point theorem", over any field of characteristic zero.
A curve through the symmetric point `Γ` of degree `r + β` with `2β ≤ r` (as produced in §6) has
in fact degree at most `r + γ`:

* the dimensions of the powers of the lifted coordinates satisfy `h_D(j) ≥ je + 1 − β`
  (Lemma `mix`, `finrank_pow_ge_of_mix`), so the genus is at most `β`;
* if `2e ≥ d`, Lemma `terminal` (in the form `point_end`) over `k̄` gives
  `h_Γ(2) ≥ 2r + γ + 2`, a contradiction (`two_mul_lt_core`); the hypothesis of `terminal` on
  the least common support holds since that divisor is Galois invariant and the Galois group is
  transitive on the marked points;
* so `2e < d`, the evaluation of `D`'s quadrics at the point is injective (Bézout), and `mix`
  gives `e ≤ r + γ` (`pts_end`).

Only the uniform position theorem is assumed.
-/

namespace Castelnuovo.PtsEnd

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.Sym
  Castelnuovo.PtsA Castelnuovo.ConstGalois Castelnuovo.EnlargeSym

open scoped Classical

/-! ### Powers of a series -/

section Pow

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem le_pow_of_one_mem {V : Submodule k K} (h1 : (1 : K) ∈ V) :
    ∀ {m : ℕ}, 1 ≤ m → V ≤ V ^ m
  | 0, h => absurd h (by norm_num)
  | 1, _ => by rw [pow_one]
  | m + 2, _ => by
    have ih := le_pow_of_one_mem h1 (m := m + 1) (by omega)
    intro x hx
    rw [pow_succ]
    have := Submodule.mul_mem_mul (ih hx) h1
    rwa [mul_one] at this

/-- The exact pole divisor of `V^m` is `m` times that of `V`. -/
theorem isLeast_pow {V : Submodule k K} {G : Divisor k K}
    (hG : IsLeast {D | V ≤ riemannRochSpace D} G) (m : ℕ) :
    IsLeast {D | V ^ m ≤ riemannRochSpace D} (m • G) := by
  refine ⟨(LocalSmooth.pow_le_pow_of_le hG.1 m).trans
    (riemannRochSpace_pow_le_riemannRochSpace_nsmul G m), fun D hD => ?_⟩
  have hD' : V ^ m ≤ riemannRochSpace D := hD
  apply sub_nonneg.mp
  rw [WeilDivisor.nonneg_iff]
  intro P
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul]
  obtain ⟨v, hvV, hv0, hvP⟩ := PtsB.exists_attains hG P
  have hvm : v ^ m ∈ riemannRochSpace D := hD' (Submodule.pow_mem_pow V hvV m)
  have h := (mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero m hv0)).mp hvm P
  rw [P.ord_pow, hvP, mul_neg] at h
  linarith

/-- **The growth of the powers** (`(inc)` for the curve, through Lemma `mix`): if the series
`V ∋ 1` of dimension `r + 1` generates the function field and has exact pole divisor of degree
`e = r + β` with `β < r`, then `dim V^j ≥ je + 1 − β` for all `j ≥ 1`. -/
theorem finrank_pow_ge_of_mix (hmix : MixBound k) (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K) {V : Submodule k K} (h1 : (1 : K) ∈ V)
    (hgen : IntermediateField.adjoin k (V : Set K) = ⊤) {G : Divisor k K}
    (hG : IsLeast {D | V ≤ riemannRochSpace D} G) {r β : ℕ} (hV : finrank k V = r + 1)
    (he : Divisor.degree G = r + β) (hβ : β + 1 ≤ r) :
    ∀ j : ℕ, 1 ≤ j → j * (r + β) + 1 ≤ finrank k ↥(V ^ j) + β
  | 0, h => absurd h (by norm_num)
  | 1, _ => by rw [pow_one, hV]; omega
  | j + 2, _ => by
    have ih := finrank_pow_ge_of_mix hmix hK hKk h1 hgen hG hV he hβ (j + 1) (by omega)
    have hm := hmix K hK hKk V (V ^ (j + 1)) ((j + 1) • G) h1
      (le_pow_of_one_mem h1 (by omega)) hgen (isLeast_pow hG (j + 1))
    have hdeg : (Divisor.degree ((j + 1) • G)).toNat = (j + 1) * (r + β) := by
      rw [map_nsmul, he, nsmul_eq_mul]
      push_cast
      exact Int.toNat_natCast _
    rw [hdeg, ← pow_succ', hV] at hm
    rw [show j + 2 = j + 1 + 1 from rfl]
    set X := (j + 1) * (r + β) with hX
    set D := finrank k ↥(V ^ (j + 1)) with hD
    have hX2 : (j + 1 + 1) * (r + β) = X + (r + β) := by rw [hX]; ring
    rw [hX2]
    have hXr : r + β ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hmin : r ≤ min (r + 1) (D - 1) := le_min (by omega) (by omega)
    have hXY : X ≤ D - 1 + min (r + 1) (D - 1) - 1 := by omega
    rw [min_eq_left hXY] at hm
    omega

end Pow

/-! ### The evaluation of the quadrics at the point -/

section Residue

variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]

/-- The quadrics of the curve that do not vanish at the point inject into `W²`:
`dim V² ≤ dim (V² ∩ L(2G − 𝔓)) + dim W²`. -/
theorem finrank_sq_le [FiniteDimensional k F] (hK : IsFunctionField k K) {𝔓 : Place k K}
    {ρ : 𝔓.integers →ₐ[k] F} (hρ : Function.Surjective ρ) {W : Submodule k F}
    {L : W →ₗ[k] K} (hLρ : ∀ w : W, ∃ h : L w ∈ 𝔓.integers, ρ ⟨L w, h⟩ = w)
    {G : Divisor k K} (hLG : LinearMap.range L ≤ riemannRochSpace G) (hG𝔓 : G.coeff 𝔓 = 0) :
    finrank k ↥(LinearMap.range L ^ 2) ≤
      finrank k ↥(LinearMap.range L ^ 2 ⊓ riemannRochSpace (2 • G - WeilDivisor.ofPoint 𝔓)) +
        finrank k ↥(W * W) := by
  set V := LinearMap.range L with hV
  have hV2 : V ^ 2 ≤ riemannRochSpace (2 • G) :=
    (LocalSmooth.pow_le_pow_of_le hLG 2).trans
      (riemannRochSpace_pow_le_riemannRochSpace_nsmul G 2)
  haveI : FiniteDimensional k (riemannRochSpace (2 • G)) :=
    finiteDimensional_riemannRochSpace hK _
  haveI : FiniteDimensional k ↥(V ^ 2) := Submodule.finiteDimensional_of_le hV2
  haveI : FiniteDimensional k
      ↥(V ^ 2 ⊓ riemannRochSpace (2 • G - WeilDivisor.ofPoint 𝔓)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hint : ∀ x ∈ V ^ 2, x ∈ 𝔓.integers := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    rw [𝔓.mem_integers_iff_ord_nonneg]
    have := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp (hV2 hx) 𝔓
    rw [WeilDivisor.coeff_nsmul, hG𝔓] at this
    simpa using this
  let res : ↥(V ^ 2) →ₗ[k] F :=
    { toFun := fun x => ρ ⟨x, hint x x.2⟩
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        apply Subtype.ext
        simp [Algebra.smul_def] }
  -- the image lies in `W²`
  have hint' : ∀ x ∈ V * V, x ∈ 𝔓.integers := fun x hx => hint x (by rwa [pow_two])
  have hrange : LinearMap.range res ≤ W * W := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx' : x ∈ V * V := by rwa [← pow_two]
    have key : ρ ⟨x, hint' x hx'⟩ ∈ W * W := by
      refine Submodule.mul_induction_on'
        (C := fun x hx => ρ ⟨x, hint' x hx⟩ ∈ W * W) ?_ ?_ hx'
      · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        obtain ⟨ha, hρa⟩ := hLρ a
        obtain ⟨hb, hρb⟩ := hLρ b
        have e : (⟨L a * L b, hint' _ (Submodule.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩)⟩ :
            𝔓.integers) = ⟨L a, ha⟩ * ⟨L b, hb⟩ := rfl
        rw [e, map_mul, hρa, hρb]
        exact Submodule.mul_mem_mul a.2 b.2
      · intro x hx y hy ihx ihy
        have e : (⟨x + y, hint' _ (add_mem hx hy)⟩ : 𝔓.integers) =
            ⟨x, hint' x hx⟩ + ⟨y, hint' y hy⟩ := rfl
        rw [e, map_add]
        exact add_mem ihx ihy
    exact key
  -- the kernel consists of functions vanishing at the point
  have hker : (LinearMap.ker res).map (V ^ 2).subtype ≤
      V ^ 2 ⊓ riemannRochSpace (2 • G - WeilDivisor.ofPoint 𝔓) := by
    rintro _ ⟨⟨x, hx⟩, hxker, rfl⟩
    refine ⟨hx, ?_⟩
    show x ∈ riemannRochSpace (2 • G - WeilDivisor.ofPoint 𝔓)
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    have hρx : ρ ⟨x, hint x hx⟩ = 0 := hxker
    have hmax : (⟨x, hint x hx⟩ : 𝔓.integers) ∈ IsLocalRing.maximalIdeal 𝔓.integers := by
      rw [← ker_eq_maximalIdeal hρ]; exact hρx
    have hlt := (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp hmax
    have hpos := (𝔓.valuation_lt_one_iff_ord_pos hx0).mp hlt
    rw [mem_riemannRochSpace_iff_neg_le_ord hx0]
    intro Q
    have hQ := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp (hV2 hx) Q
    rw [WeilDivisor.coeff_nsmul] at hQ
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul]
    by_cases hQP : Q = 𝔓
    · rw [hQP, WeilDivisor.coeff_ofPoint_self, hG𝔓]
      rw [hQP] at hQ
      push_cast
      omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQP]
      omega
  have h1 := LinearMap.finrank_range_add_finrank_ker res
  have h2 : finrank k (LinearMap.range res) ≤ finrank k ↥(W * W) :=
    Submodule.finrank_mono hrange
  have h3 : finrank k (LinearMap.ker res) ≤
      finrank k ↥(V ^ 2 ⊓ riemannRochSpace (2 • G - WeilDivisor.ofPoint 𝔓)) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hker
  omega

end Residue

/-! ### The Galois action is invertible -/

section Inverse

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
variable (hex : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤)

/-- The `k'`-span of functions of `K` is stable under the Galois action. -/
theorem galAct_mem_bc (g : k' ≃ₐ[k] k') (U : Submodule k K) {x : K'}
    (hx : x ∈ UPT.bc k' K' U) : galAct hex h g x ∈ UPT.bc k' K' U := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [galAct_algebraMap]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul, galAct_algebraMap', ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

end Inverse

/-! ### `2e < d`, over the algebraic closure -/

section Core

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **`2e < d`** (end of the point theorem): if the curve of degree `e = r + β₀` through the
symmetric point had `2e ≥ d`, Lemma `terminal` over `k̄` would give `h_Γ(2) ≥ 2r + γ + 2`,
while the quadrics through the marks over `k̄` span only `h_Γ(2) = 2r + 1 + γ` values. -/
theorem two_mul_lt_core {k' K K' : Type} [Field k'] [Field K] [Field K']
    [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
    [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
    [Algebra.IsIntegral K K'] [IsAlgClosed k'] [Algebra.IsIntegral k k'] [CharZero k]
    [CharZero k'] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hK : IsFunctionField k K) (hKk : IsIntegrallyClosedIn k K)
    (h : constantCompositum K k' K' = ⊤) {W : Submodule k F} {r γ β₀ : ℕ} (hr : 2 ≤ r)
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (h2β : 2 * β₀ ≤ r)
    {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F} {L : W →ₗ[k] K} (hρ : Function.Surjective ρ)
    (hLρ : ∀ w : W, ∃ h : L w ∈ 𝔓.integers, ρ ⟨L w, h⟩ = w)
    {G₀ : Divisor k K} (hG₀ : IsLeast {D | LinearMap.range L ≤ riemannRochSpace D} G₀)
    (hG₀nn : 0 ≤ G₀) (hG₀𝔓 : G₀.coeff 𝔓 = 0) (he₀ : Divisor.degree G₀ = (r : ℤ) + β₀)
    (hV1 : finrank k (LinearMap.range L) = r + 1)
    (hpow : ∀ j : ℕ, 1 ≤ j → j * (r + β₀) + 1 ≤ finrank k ↥(LinearMap.range L ^ j) + β₀) :
    2 * (r + β₀) < finrank k F := by
  by_contra hcon
  push_neg at hcon
  haveI : Algebra.IsSeparable k F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  set V : Submodule k K := LinearMap.range L with hVdef
  haveI : FiniteDimensional k V := LinearMap.finiteDimensional_range L
  have hVj : ∀ j : ℕ, V ^ j ≤ riemannRochSpace (j • G₀) := fun j =>
    (LocalSmooth.pow_le_pow_of_le hG₀.1 j).trans
      (riemannRochSpace_pow_le_riemannRochSpace_nsmul G₀ j)
  have hfdj : ∀ j : ℕ, FiniteDimensional k ↥(V ^ j) := fun j =>
    haveI := finiteDimensional_riemannRochSpace hK (j • G₀)
    Submodule.finiteDimensional_of_le (hVj j)
  -- the constant field extension
  haveI : ∀ P : Place k K, Finite {P' : Place k' K' // P'.restrict k K = P} := fun P =>
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK h P).to_subtype
  have hK' : IsFunctionField k' K' := hK.of_constantCompositum_eq_top h
  have hK'k : IsIntegrallyClosedIn k' K' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hKk h
  haveI : Module.IsTorsionFree k k' := DivisionSemiring.to_moduleIsTorsionFree
  haveI : IsAlgClosure k k' := ⟨inferInstance, inferInstance⟩
  haveI : Normal k k' := IsAlgClosure.normal k k'
  haveI : IsGalois k k' := {}
  haveI : Infinite k' := Infinite.of_injective (Nat.cast : ℕ → k') Nat.cast_injective
  have hdeg : ∀ Q : Place k' K', Q.degree = 1 := fun Q =>
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hK'
  have hsym' := symm_of_isSymmetric hsym (IsAlgClosure.equiv k k' (AlgebraicClosure k))
  -- the `d` marks
  obtain ⟨E, P, hP, hPE, hPg⟩ := exists_marks hKk h hK hdeg hsym' hρ
  have hPinj : Function.Injective P := by
    intro i j hij
    apply E.injective
    rw [← hPE i, ← hPE j]
    exact resEmb_congr h hij _ _ _ _ hρ
  let vec : F →ₐ[k] (Fin (finrank k F) → k') := AlgHom.pi (fun i => E i)
  have hli : ∀ {ι : Type} {v : ι → F}, LinearIndependent k v →
      LinearIndependent k' (fun i => vec.toLinearMap (v i)) := by
    intro ι v hv
    have h1 := linearIndependent_valVec (Ω := k') hv
    have h2 := h1.map' (LinearEquiv.funCongrLeft k' k' E).toLinearMap (LinearEquiv.ker _)
    have heq : (fun i => vec.toLinearMap (v i)) =
        (LinearEquiv.funCongrLeft k' k' E).toLinearMap ∘ (fun i => valVec k k' (v i)) := by
      funext i m
      simp [vec, valVec, LinearEquiv.funCongrLeft_apply]
    rw [heq]; exact h2
  have hdim : ∀ U : Submodule k F,
      finrank k' (Submodule.span k' (vec.toLinearMap '' U)) = finrank k U :=
    fun U => finrank_span_image vec.toLinearMap hli U
  have hLint : ∀ (w : W) i, (P i).valuation
      (algebraMap K K' (L w) - algebraMap k' K' (vec.toLinearMap w i)) < 1 := by
    intro w i
    obtain ⟨hw, hρw⟩ := hLρ w
    have := resEmb_spec h (hP i) (hdeg _) hρ ⟨L w, hw⟩
    rw [hρw, hPE i] at this
    exact this
  -- the divisor `H` of the curve over `k̄`
  have hHl := isLeast_conorm hK hKk h V G₀ hG₀
  set H := Divisor.conorm k' K' G₀ with hHdef
  have hHcoeff : ∀ Q : Place k' K', H.coeff Q = G₀.coeff (Q.restrict k K) := by
    intro Q
    rw [hHdef, Divisor.coeff_conorm,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one,
      one_mul]
  have hH0 : 0 ≤ H := (WeilDivisor.nonneg_iff _).mpr fun Q => by
    rw [hHcoeff]; exact WeilDivisor.coeff_nonneg hG₀nn _
  have hHP : ∀ i, H.coeff (P i) = 0 := fun i => by rw [hHcoeff, hP i, hG₀𝔓]
  have hHinv : ∀ (g : k' ≃ₐ[k] k') Q, H.coeff (placeEquiv hKk h g Q) = H.coeff Q := by
    intro g Q; rw [hHcoeff, hHcoeff, restrict_placeEquiv]
  have hHdeg : Divisor.degree H = (r : ℤ) + β₀ := by
    rw [hHdef, Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h G₀, he₀]
  set V' := UPT.bc k' K' V with hV'def
  have hV'H : V' ≤ riemannRochSpace H := hHl.1
  have hbpf : ∀ Q : Place k' K', ¬ V' ≤ riemannRochSpace (H - WeilDivisor.ofPoint Q) := by
    intro Q hQ
    have h3 := (WeilDivisor.nonneg_iff _).mp (sub_nonneg.mpr (hHl.2 hQ)) Q
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at h3
    omega
  have hfin : ∀ j : ℕ, finrank k' ↥(V' ^ j) = finrank k ↥(V ^ j) := by
    intro j
    haveI := hfdj j
    rw [hV'def, ← UPT.bc_pow, UPT.finrank_bc hKk]
  have hV'1 : finrank k' V' = r + 1 := by
    rw [hV'def, UPT.finrank_bc hKk, hV1]
  -- the genus is at most `β₀`
  obtain ⟨c₀, hc₀⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hK' hK'k
  obtain ⟨m, hm1, hmc⟩ : ∃ m : ℕ, 1 ≤ m ∧ c₀ ≤ (m : ℤ) * ((r : ℤ) + β₀) := by
    refine ⟨c₀.toNat + 1, by omega, ?_⟩
    have h1 : c₀ ≤ (c₀.toNat : ℤ) := Int.self_le_toNat c₀
    have h2 : (1 : ℤ) ≤ (r : ℤ) + β₀ := by omega
    push_cast
    nlinarith
  have hdegm : Divisor.degree (m • H) = (m : ℤ) * ((r : ℤ) + β₀) := by
    rw [map_nsmul, hHdeg, nsmul_eq_mul]
  have hRR := hc₀ (m • H) (by rw [hdegm]; exact hmc)
  rw [hdegm] at hRR
  have hle : finrank k' ↥(V' ^ m) ≤ Divisor.dim (m • H) := by
    haveI := finiteDimensional_riemannRochSpace hK' (m • H)
    exact Submodule.finrank_mono ((LocalSmooth.pow_le_pow_of_le hV'H m).trans
      (riemannRochSpace_pow_le_riemannRochSpace_nsmul H m))
  have hpm := hpow m hm1
  rw [← hfin m] at hpm
  have hgβ : (genus k' K' : ℤ) ≤ β₀ := by
    have h1 : ((finrank k' ↥(V' ^ m) : ℕ) : ℤ) ≤ (Divisor.dim (m • H) : ℤ) := by
      exact_mod_cast hle
    have h2 : ((m * (r + β₀) + 1 : ℕ) : ℤ) ≤ ((finrank k' ↥(V' ^ m) + β₀ : ℕ) : ℤ) := by
      exact_mod_cast hpm
    push_cast at h2
    linarith
  obtain ⟨c, hβc⟩ : ∃ c : ℕ, (β₀ : ℤ) = genus k' K' + c := ⟨β₀ - genus k' K', by omega⟩
  -- the marks as a divisor
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : Divisor k' K',
      Γ = ∑ Q ∈ Finset.univ.image P, WeilDivisor.ofPoint Q := ⟨_, rfl⟩
  have hS : ∀ Q, Q ∈ Finset.univ.image P → ∃ i, P i = Q := fun Q hQ => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hQ; exact ⟨i, hi⟩
  have hΓP : ∀ i, Γ.coeff (P i) = 1 := fun i => by
    rw [hΓdef, WeilDivisor.coeff_sum_ofPoint,
      if_pos (Finset.mem_image_of_mem P (Finset.mem_univ i))]
  have hΓn : ∀ Q, Q ∉ Finset.univ.image P → Γ.coeff Q = 0 := fun Q hQ => by
    rw [hΓdef, WeilDivisor.coeff_sum_ofPoint, if_neg hQ]
  have hΓ0 : 0 ≤ Γ := (WeilDivisor.nonneg_iff _).mpr fun Q => by
    by_cases hQ : Q ∈ Finset.univ.image P
    · obtain ⟨i, rfl⟩ := hS Q hQ; rw [hΓP]; norm_num
    · rw [hΓn Q hQ]
  have hΓ1 : ∀ Q, Γ.coeff Q ≤ 1 := fun Q => by
    by_cases hQ : Q ∈ Finset.univ.image P
    · obtain ⟨i, rfl⟩ := hS Q hQ; rw [hΓP]
    · rw [hΓn Q hQ]; norm_num
  have hΓdeg : Divisor.degree Γ = finrank k F := by
    rw [hΓdef, map_sum]
    simp only [Divisor.degree_ofPoint, hdeg, Nat.cast_one, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fin]
  have hsupp : ∀ Q ∈ Γ.support, ∃ i, P i = Q := fun Q hQ => by
    by_contra hne
    have hQS : Q ∉ Finset.univ.image P := fun hQS => hne (hS Q hQS)
    exact (WeilDivisor.mem_support_iff.mp hQ) (hΓn Q hQS)
  -- the least common support is Galois invariant, hence constant on the marks
  have hHinv2 : ∀ (g : k' ≃ₐ[k] k') Q,
      (2 • H).coeff (placeEquiv hKk h g Q) = (2 • H).coeff Q := by
    intro g Q; rw [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_nsmul, hHinv]
  have hsymZ : ∀ Z, IsLeast {Z | CommonSupport (2 • H) (V' ^ 2) c Z} Z →
      ∀ Q ∈ Γ.support, ∀ Q' ∈ Γ.support, Z.coeff Q = Z.coeff Q' := by
    intro Z hZ Q hQ Q' hQ'
    obtain ⟨i, rfl⟩ := hsupp Q hQ
    obtain ⟨j, rfl⟩ := hsupp Q' hQ'
    obtain ⟨g, hg⟩ := hsym' (Equiv.swap (E i) (E j))
    have hgi : placeEquiv hKk h g (P i) = P j := by
      rw [hPg g i, hg, Equiv.swap_apply_left, Equiv.symm_apply_apply]
    obtain ⟨hZ0, hZdeg, hZL⟩ := hZ.1
    have hmem : CommonSupport (2 • H) (V' ^ 2) c (tr hKk h g Z) := by
      refine ⟨tr_nonneg hKk h g hZ0, by rw [degree_tr hKk h hdeg]; exact hZdeg, ?_⟩
      intro f hf
      by_cases hf0 : f = 0
      · rw [hf0]; exact zero_mem _
      obtain ⟨y, hfy⟩ : ∃ y, f = galAct hKk h g y :=
        ⟨(galAct hKk h g).symm f, ((galAct hKk h g).apply_symm_apply f).symm⟩
      have hy0 : y ≠ 0 := by
        intro h0; apply hf0; rw [hfy, h0, map_zero]
      have hyL : y ∈ riemannRochSpace (2 • H - Z) := by
        rw [mem_riemannRochSpace_iff_neg_le_ord hy0]
        intro Q
        have hQ := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf (placeEquiv hKk h g Q)
        rw [WeilDivisor.coeff_sub, coeff_tr, hHinv2, hfy, ord_placeEquiv_apply] at hQ
        rw [WeilDivisor.coeff_sub]
        exact hQ
      have hyV := hZL hyL
      rw [hfy]
      rw [hV'def, ← UPT.bc_pow] at hyV ⊢
      exact galAct_mem_bc hKk h g _ hyV
    have hle : Z ≤ tr hKk h g Z := hZ.2 hmem
    have hZeq : Z = tr hKk h g Z :=
      Divisor.eq_of_le_of_degree_eq hK' hle (degree_tr hKk h hdeg g Z).symm
    calc Z.coeff (P i) = (tr hKk h g Z).coeff (placeEquiv hKk h g (P i)) :=
          (coeff_tr hKk h g Z (P i)).symm
      _ = Z.coeff (P j) := by rw [← hZeq, hgi]
  -- Lemma `terminal`
  have hV'2 : 2 * Divisor.degree H + 1 - (β₀ : ℤ) ≤ (finrank k' ↥(V' ^ 2) : ℤ) := by
    have := hpow 2 (by norm_num)
    rw [← hfin 2] at this
    rw [hHdeg]
    omega
  have key := point_end hK' hK'k hdeg hH0 hV'H hbpf (γ := γ) hr hβc h2β hHdeg hV'1 hV'2 hΓ0
    hΓ1 (by rw [hΓdeg]; omega) (by rw [hΓdeg, hHdeg]; omega) hsymZ
  -- the values of the quadrics at the marks
  have hV'2H : V' ^ 2 ≤ riemannRochSpace (2 • H) :=
    (LocalSmooth.pow_le_pow_of_le hV'H 2).trans
      (riemannRochSpace_pow_le_riemannRochSpace_nsmul H 2)
  haveI : FiniteDimensional k' (riemannRochSpace (2 • H)) :=
    finiteDimensional_riemannRochSpace hK' _
  haveI : FiniteDimensional k' ↥(V' ^ 2) := Submodule.finiteDimensional_of_le hV'2H
  haveI : FiniteDimensional k' ↥(V' ^ 2 ⊓ riemannRochSpace (2 • H - Γ)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hvalD : ∀ D : Divisor k' K', (∀ i, D.coeff (P i) = 0) →
      ∀ f ∈ riemannRochSpace D, ∀ i, (P i).valuation f ≤ 1 := by
    intro D hD f hf i
    by_cases hf0 : f = 0
    · rw [hf0, map_zero]; exact zero_le'
    have := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf (P i)
    rw [hD i, neg_zero] at this
    exact (P i).mem_integers_iff.mp ((P i).mem_integers_iff_ord_nonneg.mpr this)
  have h2HP : ∀ i, (2 • H).coeff (P i) = 0 := fun i => by
    rw [WeilDivisor.coeff_nsmul, hHP i, mul_zero]
  have hval : ∀ f ∈ V' ^ 2, ∀ i, (P i).valuation f ≤ 1 := fun f hf =>
    hvalD _ h2HP f (hV'2H hf)
  have hvalL : ∀ (u : W) i, (P i).valuation (algebraMap K K' (L u)) ≤ 1 := fun u =>
    hvalD H hHP _ (hV'H (UPT.subset_bc V ⟨u, rfl⟩))
  have hbc2 : ∀ {x : K'}, x ∈ UPT.bc k' K' (V ^ 2) → x ∈ V' ^ 2 := by
    intro x hx; rw [hV'def, ← UPT.bc_pow]; exact hx
  let ev : ↥(V' ^ 2) →ₗ[k'] (Fin (finrank k F) → k') :=
    { toFun := fun f i => evalAt (P i) (f : K')
      map_add' := fun f g => by
        funext i
        simp only [Submodule.coe_add, Pi.add_apply]
        exact evalAt_add (hdeg _) (hval _ f.2 i) (hval _ g.2 i)
      map_smul' := fun a f => by
        funext i
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact evalAt_smul (hdeg _) (hval _ f.2 i) a }
  have hres : ∀ x ∈ V * V, ∃ w ∈ W * W, ∀ i,
      evalAt (P i) (algebraMap K K' x) = vec.toLinearMap w i := by
    intro x hx
    refine Submodule.mul_induction_on'
      (C := fun x _ => ∃ w ∈ W * W, ∀ i,
        evalAt (P i) (algebraMap K K' x) = vec.toLinearMap w i) ?_ ?_ hx
    · intro a ha b hb
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      refine ⟨u * v, Submodule.mul_mem_mul u.2 v.2, fun i => ?_⟩
      rw [map_mul, evalAt_mul (hdeg _) (hvalL u i) (hvalL v i), evalAt_eq (hLint u i),
        evalAt_eq (hLint v i)]
      simp [vec]
    · intro x hx y hy ihx ihy
      obtain ⟨w₁, hw₁, h₁⟩ := ihx
      obtain ⟨w₂, hw₂, h₂⟩ := ihy
      have hx' : algebraMap K K' x ∈ V' ^ 2 :=
        hbc2 (UPT.subset_bc _ (by rw [pow_two]; exact hx))
      have hy' : algebraMap K K' y ∈ V' ^ 2 :=
        hbc2 (UPT.subset_bc _ (by rw [pow_two]; exact hy))
      refine ⟨w₁ + w₂, add_mem hw₁ hw₂, fun i => ?_⟩
      rw [map_add, evalAt_add (hdeg _) (hval _ hx' i) (hval _ hy' i), h₁ i, h₂ i, map_add,
        Pi.add_apply]
  have hrange : ∀ f ∈ UPT.bc k' K' (V ^ 2), (fun i => evalAt (P i) f) ∈
      Submodule.span k' (vec.toLinearMap '' (W * W : Submodule k F)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      have hy' : y ∈ V * V := by rw [← pow_two]; exact hy
      obtain ⟨w, hw, hwe⟩ := hres y hy'
      have : (fun i => evalAt (P i) (algebraMap K K' y)) = vec.toLinearMap w := funext hwe
      rw [this]
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero =>
      have : (fun i => evalAt (P i) (0 : K')) = 0 := by
        funext i; exact evalAt_eq (by simp)
      rw [this]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      have : (fun i => evalAt (P i) (x + y)) =
          (fun i => evalAt (P i) x) + (fun i => evalAt (P i) y) := by
        funext i; exact evalAt_add (hdeg _) (hval x (hbc2 hx) i) (hval y (hbc2 hy) i)
      rw [this]; exact add_mem ihx ihy
    | smul a x hx ihx =>
      have : (fun i => evalAt (P i) (a • x)) = a • (fun i => evalAt (P i) x) := by
        funext i; exact evalAt_smul (hdeg _) (hval x (hbc2 hx) i) a
      rw [this]; exact Submodule.smul_mem _ _ ihx
  have hrange' : LinearMap.range ev ≤
      Submodule.span k' (vec.toLinearMap '' (W * W : Submodule k F)) := by
    rintro _ ⟨f, rfl⟩
    have hf : (f : K') ∈ UPT.bc k' K' (V ^ 2) := by
      have key : ∀ x : K', x ∈ V' ^ 2 → x ∈ UPT.bc k' K' (V ^ 2) := by
        intro x hx; rw [hV'def, ← UPT.bc_pow] at hx; exact hx
      exact key _ f.2
    exact hrange f hf
  have hker : (LinearMap.ker ev).map (V' ^ 2).subtype ≤
      V' ^ 2 ⊓ riemannRochSpace (2 • H - Γ) := by
    rintro _ ⟨f, hfker, rfl⟩
    refine ⟨f.2, ?_⟩
    show (f : K') ∈ riemannRochSpace (2 • H - Γ)
    have hev : ∀ i, evalAt (P i) (f : K') = 0 := fun i => by
      have := congrFun (LinearMap.mem_ker.mp hfker) i
      exact this
    by_cases hf0 : (f : K') = 0
    · rw [hf0]; exact zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
    intro Q
    have hQ := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp (hV'2H f.2) Q
    rw [WeilDivisor.coeff_sub]
    by_cases hQS : Q ∈ Finset.univ.image P
    · obtain ⟨i, rfl⟩ := hS Q hQS
      rw [hΓP i, h2HP i]
      have hspec := evalAt_spec (hdeg (P i)) (hval _ f.2 i)
      rw [hev i, map_zero, sub_zero] at hspec
      have := ((P i).valuation_lt_one_iff_ord_pos hf0).mp hspec
      omega
    · rw [hΓn Q hQS, sub_zero]
      exact hQ
  have h1 := LinearMap.finrank_range_add_finrank_ker ev
  have h2 : finrank k' (LinearMap.range ev) ≤ finrank k ↥(W * W) := by
    rw [← hdim (W * W)]
    exact Submodule.finrank_mono hrange'
  have h3 : finrank k' (LinearMap.ker ev) ≤
      finrank k' ↥(V' ^ 2 ⊓ riemannRochSpace (2 • H - Γ)) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hker
  rw [hW2] at h2
  omega

end Core

/-! ### The end of the point theorem -/

section End

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **End of the point theorem** (`linear_ranges.tex`, §7), over any field of characteristic
zero: a curve of degree `r + β` with `2β ≤ r` through the symmetric point `Γ`, where
`h_Γ(1) = r + 1`, `h_Γ(2) = 2r + 1 + γ` and `d ≥ 2r + 2γ + 3`, has degree at most `r + γ`. -/
theorem pts_end [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ β : ℕ}
    (hr : 2 ≤ r) (hW : finrank k W = r + 1) (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ)
    (hd : 2 * r + 2 * γ + 3 ≤ finrank k F) (h2β : 2 * β ≤ r)
    (hcur : CurveThrough W h1 (r + β)) : CurveThrough W h1 (r + γ) := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L, G, hρ, hL1, hLρ, hgen, hdegG, hLG⟩ := hcur
  set V : Submodule k K := LinearMap.range L with hVdef
  haveI : FiniteDimensional k V := LinearMap.finiteDimensional_range L
  have h1V : (1 : K) ∈ V := ⟨⟨1, h1⟩, hL1⟩
  have hV0 : V ≠ ⊥ := fun h0 => one_ne_zero ((Submodule.mem_bot k).mp (h0 ▸ h1V))
  have hVG : V ≤ riemannRochSpace G := by rintro _ ⟨s, rfl⟩; exact hLG s
  obtain ⟨G₀, hG₀⟩ := exists_least_pole hK hV0 hVG
  have hG₀nn : 0 ≤ G₀ := PtsB.nonneg_of_one_mem (hG₀.1 h1V)
  have hG₀𝔓 : G₀.coeff 𝔓 = 0 := by
    obtain ⟨v, hvV, hv0, hvP⟩ := PtsB.exists_attains hG₀ 𝔓
    obtain ⟨s, rfl⟩ := hvV
    obtain ⟨hint, -⟩ := hLρ s
    have h1 := (𝔓.mem_integers_iff_ord_nonneg).mp hint
    have h2 := WeilDivisor.coeff_nonneg hG₀nn 𝔓
    omega
  -- `L` is injective
  have hLinj : Function.Injective L := by
    intro a b hab
    obtain ⟨ha, hρa⟩ := hLρ a
    obtain ⟨hb, hρb⟩ := hLρ b
    apply Subtype.ext
    rw [← hρa, ← hρb]
    congr 1
    exact Subtype.ext hab
  have hV1 : finrank k V = r + 1 := by
    rw [hVdef, LinearMap.finrank_range_of_inj hLinj, hW]
  -- `e₀ = r + β₀` with `β₀ ≤ β`
  have hdimG₀ : ((r + 1 : ℕ) : ℤ) ≤ Divisor.degree G₀ + 1 := by
    have h1 := Divisor.dim_le_degree_posPart_add_one hK hKk G₀
    rw [posPart_eq_self.mpr hG₀nn] at h1
    have h2 : finrank k V ≤ Divisor.dim G₀ := by
      haveI := finiteDimensional_riemannRochSpace hK G₀
      exact Submodule.finrank_mono hG₀.1
    rw [hV1] at h2
    have : ((r + 1 : ℕ) : ℤ) ≤ (Divisor.dim G₀ : ℤ) := by exact_mod_cast h2
    linarith
  have hdegG₀ : Divisor.degree G₀ ≤ ((r + β : ℕ) : ℤ) :=
    (Divisor.degree_le_of_le (hG₀.2 hVG)).trans hdegG
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ, Divisor.degree G₀ = (r : ℤ) + β₀ :=
    ⟨(Divisor.degree G₀ - r).toNat, by push_cast at hdimG₀; omega⟩
  have hβ₀β : β₀ ≤ β := by push_cast at hdegG₀; omega
  -- the growth of the powers
  have hgenV : IntermediateField.adjoin k (V : Set K) = ⊤ := by
    rw [hVdef, LinearMap.coe_range]; exact hgen
  have hpow := finrank_pow_ge_of_mix (UPT.mixBound_of_upt hupt) hK hKk h1V hgenV hG₀ hV1 hβ₀
    (by omega)
  -- `2e < d`, over the algebraic closure
  have hlt : 2 * (r + β₀) < finrank k F := by
    obtain ⟨F', k', hac, hint, h⟩ := UPT.exists_algClosed_compositum (k := k) K
    haveI := hac
    haveI := hint
    haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
    haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
    haveI : Algebra.IsAlgebraic K F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
    haveI : Algebra.IsIntegral K F' := inferInstance
    exact two_mul_lt_core hsym hK hKk h hr hW2 hd (by omega) hρ hLρ hG₀ hG₀nn hG₀𝔓 hβ₀ hV1
      hpow
  -- Bézout: the quadrics of the curve inject into `W²`
  have hbot : V ^ 2 ⊓ riemannRochSpace (2 • G₀ - WeilDivisor.ofPoint 𝔓) = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨-, hfL⟩
    rw [Submodule.mem_bot]
    by_contra hf0
    have h𝔓 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfL 𝔓
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hG₀𝔓,
      WeilDivisor.coeff_ofPoint_self] at h𝔓
    have hpos : 0 < 𝔓.ord f := by omega
    have hlt1 : 𝔓.valuation f < 1 := (𝔓.valuation_lt_one_iff_ord_pos hf0).mpr hpos
    have hfGG : f ∈ riemannRochSpace (G₀ + G₀) := by
      rw [← two_nsmul]
      exact riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg 𝔓)) hfL
    have hdegN : 2 * Divisor.degree G₀ < 𝔓.degree := by
      rw [degree_eq_of_surjective hρ, hβ₀]; push_cast; omega
    exact hf0 (eq_zero_of_vanish hK hG₀nn 𝔓 hdegN hfGG hlt1)
  have hsq := finrank_sq_le hK hρ hLρ hG₀.1 hG₀𝔓
  rw [← hVdef, hbot, finrank_bot, zero_add, hW2] at hsq
  have h2 := hpow 2 (by norm_num)
  have hβγ : β₀ ≤ γ := by omega
  exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G₀, hρ, hL1, hLρ, hgen,
    by rw [hβ₀]; push_cast; omega, fun w => hG₀.1 ⟨w, rfl⟩⟩

end End

end Castelnuovo.PtsEnd
