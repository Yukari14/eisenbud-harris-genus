import Castelnuovo.PtsEnd
import Castelnuovo.LowPi

/-!
# The defect bound in every degree

`eh_large_ranges.tex`, proof of Theorem B, "The degree of `D`": if the symmetric point `Γ` lies
on a curve of degree `e = r + β` with `2β ≤ r`, then `d − h_Γ(j) ≤ w(β, je − d)` for every
`j ≥ 2` (Lemma `terminal` over `k̄`, applied with `a = ⌊j/2⌋`, `b = j − a`); hence the
Eisenbud–Harris sum of the defects is at most `π_β`. With `p_a > π_α` this forces `β < α`
(`curveThrough_lt_of_pi`).
-/

namespace Castelnuovo.DefectBound

open Module TauCeti AlgebraicGeometry WithZero Castelnuovo.Enlarge Castelnuovo.Sym
  Castelnuovo.PtsA Castelnuovo.ConstGalois Castelnuovo.EnlargeSym Castelnuovo.PtsEnd

open scoped Classical

section Core

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **The defect bound in degree `j`**: a curve of degree `e = r + β₀` (`2β₀ ≤ r`) through the
symmetric point gives `d − h_Γ(j) ≤ w(β₀, je − d)` for every `j ≥ 2`. -/
theorem defect_le_core {k' K K' : Type} [Field k'] [Field K] [Field K']
    [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
    [IsScalarTower k k' K'] [IsScalarTower k K K'] [Algebra.IsSeparable k k']
    [Algebra.IsIntegral K K'] [IsAlgClosed k'] [Algebra.IsIntegral k k'] [CharZero k]
    [CharZero k'] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hK : IsFunctionField k K) (hKk : IsIntegrallyClosedIn k K)
    (h : constantCompositum K k' K' = ⊤) {W : Submodule k F} {r β₀ j : ℕ} (hr : 2 ≤ r)
    (hj : 2 ≤ j) (hd : r + 1 ≤ finrank k F) (h2β : 2 * β₀ ≤ r)
    {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F} {L : W →ₗ[k] K} (hρ : Function.Surjective ρ)
    (hLρ : ∀ w : W, ∃ h : L w ∈ 𝔓.integers, ρ ⟨L w, h⟩ = w)
    {G₀ : Divisor k K} (hG₀ : IsLeast {D | LinearMap.range L ≤ riemannRochSpace D} G₀)
    (hG₀nn : 0 ≤ G₀) (hG₀𝔓 : G₀.coeff 𝔓 = 0) (he₀ : Divisor.degree G₀ = (r : ℤ) + β₀)
    (hV1 : finrank k (LinearMap.range L) = r + 1)
    (hpow : ∀ j : ℕ, 1 ≤ j → j * (r + β₀) + 1 ≤ finrank k ↥(LinearMap.range L ^ j) + β₀) :
    (finrank k F : ℤ) - finrank k ↥(W ^ j) ≤
      wTerm β₀ ((j : ℤ) * (r + β₀) - finrank k F) := by
  obtain ⟨a, b, ha, hab, hba, rfl⟩ : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ a + 1 ∧ j = a + b :=
    ⟨j / 2, j - j / 2, by omega, by omega, by omega, by omega⟩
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
      ((a + b) • H).coeff (placeEquiv hKk h g Q) = ((a + b) • H).coeff Q := by
    intro g Q; rw [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_nsmul, hHinv]
  have hsymZ : ∀ Z, IsLeast {Z | CommonSupport ((a + b) • H) (V' ^ (a + b)) c Z} Z →
      ∀ Q ∈ Γ.support, ∀ Q' ∈ Γ.support, Z.coeff Q = Z.coeff Q' := by
    intro Z hZ Q hQ Q' hQ'
    obtain ⟨i, rfl⟩ := hsupp Q hQ
    obtain ⟨j, rfl⟩ := hsupp Q' hQ'
    obtain ⟨g, hg⟩ := hsym' (Equiv.swap (E i) (E j))
    have hgi : placeEquiv hKk h g (P i) = P j := by
      rw [hPg g i, hg, Equiv.swap_apply_left, Equiv.symm_apply_apply]
    obtain ⟨hZ0, hZdeg, hZL⟩ := hZ.1
    have hmem : CommonSupport ((a + b) • H) (V' ^ (a + b)) c (tr hKk h g Z) := by
      refine ⟨tr_nonneg hKk h g hZ0, by rw [degree_tr hKk h hdeg]; exact hZdeg, ?_⟩
      intro f hf
      by_cases hf0 : f = 0
      · rw [hf0]; exact zero_mem _
      obtain ⟨y, hfy⟩ : ∃ y, f = galAct hKk h g y :=
        ⟨(galAct hKk h g).symm f, ((galAct hKk h g).apply_symm_apply f).symm⟩
      have hy0 : y ≠ 0 := by
        intro h0; apply hf0; rw [hfy, h0, map_zero]
      have hyL : y ∈ riemannRochSpace ((a + b) • H - Z) := by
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
  have hVi : ∀ i : ℕ, 1 ≤ i →
      (i : ℤ) * Divisor.degree H + 1 - ((genus k' K' : ℤ) + c) ≤ finrank k' ↥(V' ^ i) := by
    intro i hi
    have := hpow i hi
    rw [← hfin i] at this
    rw [hHdeg, ← hβc]
    have h' : ((i * (r + β₀) + 1 : ℕ) : ℤ) ≤ ((finrank k' ↥(V' ^ i) + β₀ : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hg0 : (0 : ℤ) ≤ genus k' K' := Int.natCast_nonneg _
  have hae : 2 * ((genus k' K' : ℤ) + c) < a * Divisor.degree H := by
    rw [hHdeg, ← hβc]
    have : (1 : ℤ) ≤ a := by exact_mod_cast ha
    nlinarith
  have h6 : 2 * (genus k' K' : ℤ) - 2 < ((a + b : ℕ) : ℤ) * Divisor.degree H - 6 * c := by
    rw [hHdeg]
    have : (2 : ℤ) ≤ ((a + b : ℕ) : ℤ) := by exact_mod_cast (show 2 ≤ a + b by omega)
    have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg _
    nlinarith
  have hdc : 2 * (c : ℤ) < Divisor.degree Γ := by
    rw [hΓdeg]
    have : (c : ℤ) ≤ β₀ := by linarith
    have : ((r + 1 : ℕ) : ℤ) ≤ (finrank k F : ℤ) := by exact_mod_cast hd
    push_cast at this
    omega
  have key := terminal hK' hK'k hdeg hH0 hV'H hbpf ha hab hba c hΓ0 hΓ1
    (hVi a ha) (hVi b (by omega)) (hVi (a + b) (by omega)) hae h6 hdc hsymZ
  rw [← hβc, hΓdeg] at key
  -- the values of the quadrics at the marks
  have hV'2H : V' ^ (a + b) ≤ riemannRochSpace ((a + b) • H) :=
    (LocalSmooth.pow_le_pow_of_le hV'H (a + b)).trans
      (riemannRochSpace_pow_le_riemannRochSpace_nsmul H (a + b))
  haveI : FiniteDimensional k' (riemannRochSpace ((a + b) • H)) :=
    finiteDimensional_riemannRochSpace hK' _
  haveI : FiniteDimensional k' ↥(V' ^ (a + b)) := Submodule.finiteDimensional_of_le hV'2H
  haveI : FiniteDimensional k' ↥(V' ^ (a + b) ⊓ riemannRochSpace ((a + b) • H - Γ)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hvalD : ∀ D : Divisor k' K', (∀ i, D.coeff (P i) = 0) →
      ∀ f ∈ riemannRochSpace D, ∀ i, (P i).valuation f ≤ 1 := by
    intro D hD f hf i
    by_cases hf0 : f = 0
    · rw [hf0, map_zero]; exact zero_le'
    have := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf (P i)
    rw [hD i, neg_zero] at this
    exact (P i).mem_integers_iff.mp ((P i).mem_integers_iff_ord_nonneg.mpr this)
  have h2HP : ∀ i, ((a + b) • H).coeff (P i) = 0 := fun i => by
    rw [WeilDivisor.coeff_nsmul, hHP i, mul_zero]
  have hval : ∀ f ∈ V' ^ (a + b), ∀ i, (P i).valuation f ≤ 1 := fun f hf =>
    hvalD _ h2HP f (hV'2H hf)
  have hvalL : ∀ (u : W) i, (P i).valuation (algebraMap K K' (L u)) ≤ 1 := fun u =>
    hvalD H hHP _ (hV'H (UPT.subset_bc V ⟨u, rfl⟩))
  have hbc2 : ∀ {x : K'}, x ∈ UPT.bc k' K' (V ^ (a + b)) → x ∈ V' ^ (a + b) := by
    intro x hx; rw [hV'def, ← UPT.bc_pow]; exact hx
  let ev : ↥(V' ^ (a + b)) →ₗ[k'] (Fin (finrank k F) → k') :=
    { toFun := fun f i => evalAt (P i) (f : K')
      map_add' := fun f g => by
        funext i
        simp only [Submodule.coe_add, Pi.add_apply]
        exact evalAt_add (hdeg _) (hval _ f.2 i) (hval _ g.2 i)
      map_smul' := fun a f => by
        funext i
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact evalAt_smul (hdeg _) (hval _ f.2 i) a }
  have hvalV : ∀ i : ℕ, ∀ x ∈ V ^ i, ∀ q, (P q).valuation (algebraMap K K' x) ≤ 1 := by
    intro i x hx q
    have hx' : algebraMap K K' x ∈ V' ^ i := by
      rw [hV'def, ← UPT.bc_pow]; exact UPT.subset_bc _ hx
    have hVi' : V' ^ i ≤ riemannRochSpace (i • H) :=
      (LocalSmooth.pow_le_pow_of_le hV'H i).trans
        (riemannRochSpace_pow_le_riemannRochSpace_nsmul H i)
    exact hvalD (i • H) (fun q => by rw [WeilDivisor.coeff_nsmul, hHP q, mul_zero]) _ (hVi' hx') q
  have hres : ∀ i : ℕ, 1 ≤ i → ∀ x ∈ V ^ i, ∃ w ∈ W ^ i, ∀ q,
      evalAt (P q) (algebraMap K K' x) = vec.toLinearMap w q := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro x hx
      rw [pow_one] at hx
      obtain ⟨u, rfl⟩ := hx
      exact ⟨u, by rw [pow_one]; exact u.2, fun q => evalAt_eq (hLint u q)⟩
    | succ i hi ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on'
        (C := fun x _ => ∃ w ∈ W ^ (i + 1), ∀ q,
          evalAt (P q) (algebraMap K K' x) = vec.toLinearMap w q) ?_ ?_ hx
      · intro x hx y hy
        obtain ⟨w, hw, hwe⟩ := ih x hx
        obtain ⟨u, rfl⟩ := hy
        refine ⟨w * u, by rw [pow_succ]; exact Submodule.mul_mem_mul hw u.2, fun q => ?_⟩
        rw [map_mul, evalAt_mul (hdeg _) (hvalV i x hx q) (hvalL u q), hwe q,
          evalAt_eq (hLint u q)]
        simp [vec]
      · intro x hx y hy ihx ihy
        obtain ⟨w₁, hw₁, h₁⟩ := ihx
        obtain ⟨w₂, hw₂, h₂⟩ := ihy
        have hx' : x ∈ V ^ (i + 1) := by rw [pow_succ]; exact hx
        have hy' : y ∈ V ^ (i + 1) := by rw [pow_succ]; exact hy
        refine ⟨w₁ + w₂, add_mem hw₁ hw₂, fun q => ?_⟩
        rw [map_add, evalAt_add (hdeg _) (hvalV _ x hx' q) (hvalV _ y hy' q), h₁ q, h₂ q,
          map_add, Pi.add_apply]
  have hrange : ∀ f ∈ UPT.bc k' K' (V ^ (a + b)), (fun i => evalAt (P i) f) ∈
      Submodule.span k' (vec.toLinearMap '' (W ^ (a + b) : Submodule k F)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨w, hw, hwe⟩ := hres (a + b) (by omega) y hy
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
      Submodule.span k' (vec.toLinearMap '' (W ^ (a + b) : Submodule k F)) := by
    rintro _ ⟨f, rfl⟩
    have hf : (f : K') ∈ UPT.bc k' K' (V ^ (a + b)) := by
      have key : ∀ x : K', x ∈ V' ^ (a + b) → x ∈ UPT.bc k' K' (V ^ (a + b)) := by
        intro x hx; rw [hV'def, ← UPT.bc_pow] at hx; exact hx
      exact key _ f.2
    exact hrange f hf
  have hker : (LinearMap.ker ev).map (V' ^ (a + b)).subtype ≤
      V' ^ (a + b) ⊓ riemannRochSpace ((a + b) • H - Γ) := by
    rintro _ ⟨f, hfker, rfl⟩
    refine ⟨f.2, ?_⟩
    show (f : K') ∈ riemannRochSpace ((a + b) • H - Γ)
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
  have h2 : finrank k' (LinearMap.range ev) ≤ finrank k ↥(W ^ (a + b)) := by
    rw [← hdim (W ^ (a + b))]
    exact Submodule.finrank_mono hrange'
  have h3 : finrank k' (LinearMap.ker ev) ≤
      finrank k' ↥(V' ^ (a + b) ⊓ riemannRochSpace ((a + b) • H - Γ)) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hker
  have h4 : (finrank k F : ℤ) - finrank k ↥(W ^ (a + b)) ≤
      (finrank k F : ℤ) - ((finrank k' ↥(V' ^ (a + b)) : ℤ) -
        finrank k' ↥(V' ^ (a + b) ⊓ riemannRochSpace ((a + b) • H - Γ))) := by
    have : (finrank k' ↥(V' ^ (a + b)) : ℤ) ≤ finrank k ↥(W ^ (a + b)) +
        finrank k' ↥(V' ^ (a + b) ⊓ riemannRochSpace ((a + b) • H - Γ)) := by
      exact_mod_cast (show finrank k' ↥(V' ^ (a + b)) ≤ _ by omega)
    linarith
  rw [hHdeg] at key
  push_cast at key ⊢
  linarith

end Core

section End

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **The degree of the curve** (proof of Theorem B, "The degree of `D`"). Let `Γ` be symmetric
of degree `d ≥ 2r`, with coordinate space `W ∋ 1` of dimension `r + 1`, lying on a curve of degree
`r + β` with `2β ≤ r`. If the Eisenbud–Harris sum of the defects exceeds `π_α(d)` (`α < r`), the
curve has degree at most `r + α − 1`. -/
theorem curveThrough_of_pi [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (W : Submodule k F) (h1 : (1 : F) ∈ W) {r α β : ℕ}
    (hr : 2 ≤ r) (hW : finrank k W = r + 1) (h2β : 2 * β ≤ r) (hcur : CurveThrough W h1 (r + β))
    (hαr : α < r) (hd2 : 2 * r ≤ finrank k F)
    (hpi : piOf r α (finrank k F) <
      ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))) :
    CurveThrough W h1 (r + α - 1) := by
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
  have hgenV : IntermediateField.adjoin k (V : Set K) = ⊤ := by
    rw [hVdef, LinearMap.coe_range]; exact hgen
  have hpow := finrank_pow_ge_of_mix (UPT.mixBound_of_upt hupt) hK hKk h1V hgenV hG₀ hV1 hβ₀
    (by omega)
  have hdF : r + 1 ≤ finrank k F := by
    have := Submodule.finrank_le W; omega
  -- the defect bound in every degree
  have hdef : ∀ j : ℕ, 1 ≤ j → (finrank k F : ℤ) - finrank k ↥(W ^ j) ≤
      wTerm β₀ ((j : ℤ) * (r + β₀) - finrank k F) := by
    intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · obtain rfl : j = 1 := by omega
      rw [pow_one, hW]
      unfold wTerm
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_left _ _)
      linarith
    obtain ⟨F', k', hac, hint, h⟩ := UPT.exists_algClosed_compositum (k := k) K
    haveI := hac
    haveI := hint
    haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
    haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
    haveI : Algebra.IsAlgebraic K F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
    haveI : Algebra.IsIntegral K F' := inferInstance
    exact defect_le_core hsym hK hKk h hr hj2 hdF (by omega) hρ hLρ hG₀ hG₀nn hG₀𝔓 hβ₀ hV1 hpow
  -- the sum of the defects is at most `π_{β₀}`
  have hsum : ∑ j ∈ Finset.range (finrank k F), ((finrank k F : ℤ) - finrank k ↥(W ^ (j + 1)))
      ≤ piOf r β₀ (finrank k F) := by
    rw [piOf_eq_sum (Int.natCast_nonneg _) (by omega) (by omega) (finrank k F) le_rfl]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hdef (j + 1) (by omega)
    push_cast at this
    exact this
  have hβα : β₀ < α := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, rfl⟩ : ∃ m, β₀ = α + m := ⟨β₀ - α, by omega⟩
    have hanti := piOf_antitone (r := r) (β := α) (d := finrank k F) (Int.natCast_nonneg _)
      (by exact_mod_cast hd2) m (by push_cast; omega)
    push_cast at hsum
    linarith
  exact ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G₀, hρ, hL1, hLρ, hgen,
    by rw [hβ₀]; push_cast; omega, fun w => hG₀.1 ⟨w, rfl⟩⟩

end End

end Castelnuovo.DefectBound
