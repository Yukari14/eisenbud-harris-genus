import Castelnuovo.LocalSmooth
import Castelnuovo.LocalModel

/-!
# Section 3: the local model, from the growth inequality (inc)

Source: `linear_ranges.tex`, §3, end of "Localizing at evaluation". Assembling `K = Frac(𝒜/𝔭)`
with constants `k` (`LocalE`), the map `Φ` (`LocalOne`) and smoothness (`LocalSmooth`): the
valuation ring of the point is the local ring `(𝒜/𝔭)_𝔪`, so its residue field is `F`, `Φ` takes
values in it and `ρ(Φ q) = ev q`. This proves `LocalModelHyp` from the classical growth inequality
(inc) (`localModelHyp_of_incBound`), and `pts` case (A) with only the classical inputs (inc) and
(mix) (`pts_A_of_inc`).
-/

namespace Castelnuovo.LocalAlg

open Module Polynomial TauCeti IntermediateField Castelnuovo.Sym Castelnuovo.PtsA
  Castelnuovo.LocalSmooth
open scoped nonZeroDivisors

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {x : F} {P : Submodule k F} {l : ℕ} {b : Basis (Fin l) k P}
variable {V : Submodule k[X] (Fin l → k[X])} {S' : Submodule k F}

section Gens

variable (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)

theorem abarElt_one (h1 : (1 : F) ∈ S') (hA1 : ∀ m, A ⟨1, h1⟩ m = m) :
    abarElt A hAV ⟨1, h1⟩ = 1 := by
  apply Subtype.ext
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    change Abar A hAV ⟨1, h1⟩ (Submodule.Quotient.mk m) = Submodule.Quotient.mk m
    rw [Abar_mk, hA1]

theorem abarElt_x (hx : x ∈ S') (hAx : ∀ m, A ⟨x, hx⟩ m = (X : k[X]) • m) :
    abarElt A hAV ⟨x, hx⟩ = algebraMap k[X] (opAlg A hAV) X := by
  apply Subtype.ext
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    change Abar A hAV ⟨x, hx⟩ (Submodule.Quotient.mk m) =
      (algebraMap k[X] (Module.End k[X] ((Fin l → k[X]) ⧸ V)) X) (Submodule.Quotient.mk m)
    rw [Abar_mk, hAx, Module.algebraMap_end_apply, Submodule.Quotient.mk_smul]

variable [IsMulCommutative (opAlg A hAV)] (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime]

theorem fK_x (hx : x ∈ S') (hAx : ∀ m, A ⟨x, hx⟩ m = (X : k[X]) • m) :
    fK A hAV 𝔭 ⟨x, hx⟩ = zK A hAV 𝔭 := by
  rw [fK, abarElt_x A hAV hx hAx, theta_algebraMap]

theorem fK_one (h1 : (1 : F) ∈ S') (hA1 : ∀ m, A ⟨1, h1⟩ m = m) :
    fK A hAV 𝔭 ⟨1, h1⟩ = 1 := by
  rw [fK, abarElt_one A hAV h1 hA1, map_one]

set_option synthInstance.maxHeartbeats 200000 in
/-- **`K = k(f_y : y ∈ S')`**: `𝒜 = k[z][Ā_y]` and `z = f_x`. -/
theorem adjoin_fK_eq_top (hx : x ∈ S') (hAx : ∀ m, A ⟨x, hx⟩ m = (X : k[X]) • m) :
    IntermediateField.adjoin k (Set.range (fK A hAV 𝔭)) = ⊤ := by
  have hzE : zK A hAV 𝔭 ∈ IntermediateField.adjoin k (Set.range (fK A hAV 𝔭)) := by
    rw [← fK_x A hAV 𝔭 hx hAx]
    exact IntermediateField.subset_adjoin k _ ⟨⟨x, hx⟩, rfl⟩
  have hθ : ∀ (e : Module.End k[X] ((Fin l → k[X]) ⧸ V)) (he : e ∈ opAlg A hAV),
      theta A hAV 𝔭 ⟨e, he⟩ ∈ IntermediateField.adjoin k (Set.range (fK A hAV 𝔭)) := by
    intro e he
    induction he using Algebra.adjoin_induction with
    | mem e he =>
      obtain ⟨y, rfl⟩ := he
      exact IntermediateField.subset_adjoin k _ ⟨y, rfl⟩
    | algebraMap g =>
      have : theta A hAV 𝔭 (algebraMap k[X] (opAlg A hAV) g) ∈
          IntermediateField.adjoin k (Set.range (fK A hAV 𝔭)) := by
        rw [theta_algebraMap]
        exact (IntermediateField.adjoin_simple_le_iff.mpr hzE)
          (algebraMap_mem_adjoin_zK A hAV 𝔭 g)
      exact this
    | add e e' he he' ihe ihe' =>
      have : theta A hAV 𝔭 (⟨e, he⟩ + ⟨e', he'⟩) ∈
          IntermediateField.adjoin k (Set.range (fK A hAV 𝔭)) := by
        rw [map_add]; exact add_mem ihe ihe'
      exact this
    | mul e e' he he' ihe ihe' =>
      have : theta A hAV 𝔭 (⟨e, he⟩ * ⟨e', he'⟩) ∈
          IntermediateField.adjoin k (Set.range (fK A hAV 𝔭)) := by
        rw [map_mul]; exact mul_mem ihe ihe'
      exact this
  rw [eq_top_iff]
  intro w _
  obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := CA A hAV ⧸ 𝔭) w
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  exact div_mem (hθ _ (show opAlg A hAV from a').property)
    (hθ _ (show opAlg A hAV from c').property)

variable (hV : ∀ m ∈ V, ev x b m = 0) (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
  (h1P : (1 : F) ∈ P) (h𝔭m : ∀ a ∈ 𝔭, chiCA A hAV hV hev h1P a = 0)

include hV hev h1P h𝔭m in
/-- The `f_y` for a basis `y` of `S'` are independent (their values at the point are). -/
theorem linearIndependent_fK [FiniteDimensional k F] :
    LinearIndependent k (fun j => fK A hAV 𝔭 (Module.finBasis k S' j)) := by
  classical
  have hφinj : Function.Injective (IsScalarTower.toAlgHom k (CA A hAV ⧸ 𝔭)
      (FractionRing (CA A hAV ⧸ 𝔭))) := IsFractionRing.injective (CA A hAV ⧸ 𝔭) _
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hw0 : (∑ j, c j • Ideal.Quotient.mk 𝔭
      (toCA A hAV (abarElt A hAV (Module.finBasis k S' j)))) = 0 := by
    apply hφinj
    rw [map_sum, map_zero, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; rfl
  have hχw : ∑ j, c j • ((Module.finBasis k S' j : S') : F) = 0 := by
    have := congrArg (chiBar A hAV 𝔭 hV hev h1P h𝔭m) hw0
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def (c j) (Ideal.Quotient.mk 𝔭 _), map_mul, chiBar_algebraMap_k, chiBar_fK,
      Algebra.smul_def]
  have hyind : LinearIndependent k (fun j => ((Module.finBasis k S' j : S') : F)) :=
    (Module.finBasis k S').linearIndependent.map' S'.subtype (Submodule.ker_subtype S')
  exact Fintype.linearIndependent_iff.mp hyind c hχw

end Gens

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The local model** (§3, "Localizing at evaluation"), from the growth inequality (inc). -/
theorem localModel_of_incBound [CharZero k] [FiniteDimensional k F] (hinc : IncBound k)
    (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
    (h1 : (1 : F) ∈ S') (hx : x ∈ S') (hV : ∀ m ∈ V, ev x b m = 0) (h1P : (1 : F) ∈ P)
    (hsym : IsSymmetric k F) (hxF : IntermediateField.adjoin k {x} = ⊤)
    (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)
    (hA1 : ∀ m, A ⟨1, h1⟩ m = m) (hAx : ∀ m, A ⟨x, hx⟩ m = (X : k[X]) • m)
    (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
    (hcomm : ∀ y y' m, A y (A y' m) - A y' (A y m) ∈ V)
    (hAio : ∀ y (p : P), A y (iota b p) ∈ Mdeg l 1)
    (hD : finrank k[X] ((Fin l → k[X]) ⧸ V) + 2 < 2 * finrank k S')
    (hN : 2 * finrank k S' ≤ finrank k F) :
    LocalModel hV A hAV h1P := by
  classical
  haveI := opAlg_isMulCommutative A hAV hcomm
  -- a minimal prime under `𝔪 = ker χ`
  haveI : (RingHom.ker (chiCA A hAV hV hev h1P)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨𝔭, h𝔭, h𝔭le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (CA A hAV)))
    (J := RingHom.ker (chiCA A hAV hV hev h1P)) bot_le
  haveI : 𝔭.IsPrime := h𝔭.1.1
  have h𝔭m : ∀ a ∈ 𝔭, chiCA A hAV hV hev h1P a = 0 := fun a ha => h𝔭le ha
  have hK := isFunctionField_K A hAV hsat 𝔭 h𝔭
  obtain ⟨hKk, hsb⟩ := constField_eq_and_le A hAV hsat 𝔭 hV hev h1P h𝔭m hsym hxF hAio h𝔭 hD hN
  have hbD := finrank_K_le_D A hAV hsat 𝔭 h𝔭
  have hz := zK_ne_zero A hAV hsat 𝔭 h𝔭
  have htr := transcendental_zK A hAV hsat 𝔭 h𝔭
  -- the map `Φ`
  obtain ⟨q₀, -, hq₀⟩ := CA.exists_annihilator_eq A hAV hsat 𝔭 h𝔭
  obtain ⟨Φ₀, hΦ₀, hker₀⟩ := exists_Phi A hAV hsat hV hev h1P 𝔭 h𝔭m h𝔭 q₀ hq₀
    (exists_local_gen A hAV hsat hV hev h1P 𝔭 h𝔭m hsym hxF hAio h𝔭 hD hN q₀ hq₀)
  have hev1 : evQ hV (one₁ (b := b) (V := V) h1P) = 1 := evQ_one₁ hV h1P
  have hΦ₀1 : Φ₀ (one₁ (b := b) (V := V) h1P) ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hc0⟩ := hker₀ _ h0
    apply hc
    have := evQ_smul_CA A hAV hV hev h1P c (one₁ (b := b) (V := V) h1P)
    rw [hc0, map_zero, hev1, mul_one] at this
    exact this.symm
  have hsmulk : ∀ (t : k) (q : (Fin l → k[X]) ⧸ V),
      t • q = (algebraMap k (CA A hAV) t) • q := by
    intro t q
    rw [show algebraMap k (CA A hAV) t = algebraMap k[X] (CA A hAV) (algebraMap k k[X] t) from rfl,
      algebraMap_smul, algebraMap_smul]
  have hθk : ∀ t : k, thetaCA A hAV 𝔭 (algebraMap k (CA A hAV) t) =
      algebraMap k (FractionRing (CA A hAV ⧸ 𝔭)) t := by
    intro t
    rw [show algebraMap k (CA A hAV) t = algebraMap k[X] (CA A hAV) (C t) from rfl,
      thetaCA_algebraMap, algebraMap_C_K]
  let Φ : ((Fin l → k[X]) ⧸ V) →ₗ[k] FractionRing (CA A hAV ⧸ 𝔭) :=
    { toFun := fun q => Φ₀ q * (Φ₀ (one₁ (b := b) (V := V) h1P))⁻¹
      map_add' := fun q q' => by rw [map_add, add_mul]
      map_smul' := fun t q => by
        rw [hsmulk, hΦ₀, hθk, RingHom.id_apply, Algebra.smul_def, mul_assoc] }
  have hΦ : ∀ q, Φ q = Φ₀ q * (Φ₀ (one₁ (b := b) (V := V) h1P))⁻¹ := fun q => rfl
  have hΦa : ∀ (a : CA A hAV) q, Φ (a • q) = thetaCA A hAV 𝔭 a * Φ q := by
    intro a q; rw [hΦ, hΦ, hΦ₀, mul_assoc]
  have hΦ1 : Φ (one₁ (b := b) (V := V) h1P) = 1 := by rw [hΦ, mul_inv_cancel₀ hΦ₀1]
  have hΦev : ∀ q (t a : CA A hAV), thetaCA A hAV 𝔭 t * Φ q = thetaCA A hAV 𝔭 a →
      chiCA A hAV hV hev h1P t * evQ hV q = chiCA A hAV hV hev h1P a := by
    intro q t a h
    have h0 : Φ (t • q - a • one₁ (b := b) (V := V) h1P) = 0 := by
      rw [map_sub, hΦa, hΦa, hΦ1, mul_one, h, sub_self]
    have h1' : Φ₀ (t • q - a • one₁ (b := b) (V := V) h1P) = 0 := by
      rw [hΦ] at h0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hΦ₀1)
    obtain ⟨c, hc, hc0⟩ := hker₀ _ h1'
    have h2 := evQ_smul_CA A hAV hV hev h1P c (t • q - a • one₁ (b := b) (V := V) h1P)
    rw [hc0, map_zero, map_sub, evQ_smul_CA A hAV hV hev h1P, evQ_smul_CA A hAV hV hev h1P, hev1,
      mul_one] at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left hc)
  -- the point: a valuation ring dominating `𝒜/𝔭` at `𝔪`
  obtain ⟨B, hB1, hB2⟩ := exists_valuationSubring A hAV 𝔭 hV hev h1P h𝔭m
  have hBtop := valuationSubring_ne_top A hAV hsat 𝔭 hV hev h1P h𝔭m h𝔭 B hB2
  have hφinj : Function.Injective (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))) :=
    IsFractionRing.injective _ _
  have hkB : ∀ c : k, algebraMap k (FractionRing (CA A hAV ⧸ 𝔭)) c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply k (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]
    exact hB1 _
  have hχsurj := chiBar_surjective A hAV 𝔭 hV hev h1P h𝔭m hxF
  let φB : (CA A hAV ⧸ 𝔭) →+* B :=
    { toFun := fun a => ⟨algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a, hB1 a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a a' => Subtype.ext (map_mul _ a a')
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a a' => Subtype.ext (map_add _ a a') }
  have hker : RingHom.ker (chiBar A hAV 𝔭 hV hev h1P h𝔭m) ≤
      RingHom.ker ((IsLocalRing.residue B).comp φB) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.coe_mem_nonunits_iff).mp (hB2 a ha)
  let ι : F →+* IsLocalRing.ResidueField B :=
    (chiBar A hAV 𝔭 hV hev h1P h𝔭m).liftOfSurjective hχsurj
      ⟨(IsLocalRing.residue B).comp φB, hker⟩
  have hι : ∀ a, ι (chiBar A hAV 𝔭 hV hev h1P h𝔭m a) = IsLocalRing.residue B (φB a) :=
    fun a => RingHom.liftOfSurjective_comp_apply _ _ _ a
  have hres0 : ∀ t, chiBar A hAV 𝔭 hV hev h1P h𝔭m t ≠ 0 → IsLocalRing.residue B (φB t) ≠ 0 := by
    intro t ht h
    rw [← hι] at h
    exact ht (ι.injective (h.trans (map_zero ι).symm))
  have hunit : ∀ t, chiBar A hAV 𝔭 hV hev h1P h𝔭m t ≠ 0 →
      algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) t ≠ 0 ∧
        (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) t)⁻¹ ∈ B := by
    intro t ht
    refine ⟨fun h0 => ht ?_, ?_⟩
    · rw [hφinj (h0.trans (map_zero _).symm), map_zero]
    · have hu : IsUnit (φB t) := by
        rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
        exact hres0 t ht
      obtain ⟨w, hw⟩ := hu
      have hw' : ((w : B) : FractionRing (CA A hAV ⧸ 𝔭)) =
          algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) t := congrArg Subtype.val hw
      have hmul : ((w⁻¹ : Bˣ) : B).val * (w : B).val = 1 := congrArg Subtype.val w.inv_mul
      rw [← hw', ← eq_inv_of_mul_eq_one_left hmul]
      exact ((w⁻¹ : Bˣ) : B).property
  -- smoothness
  let φA : (CA A hAV ⧸ 𝔭) →ₐ[k] FractionRing (CA A hAV ⧸ 𝔭) :=
    IsScalarTower.toAlgHom k (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))
  let χA : (CA A hAV ⧸ 𝔭) →ₐ[k] F :=
    { toRingHom := chiBar A hAV 𝔭 hV hev h1P h𝔭m
      commutes' := chiBar_algebraMap_k A hAV 𝔭 hV hev h1P h𝔭m }
  have hφz : φA (algebraMap k[X] (CA A hAV ⧸ 𝔭) X) = zK A hAV 𝔭 :=
    (IsScalarTower.algebraMap_apply k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) X).symm
  have hχz : χA (algebraMap k[X] (CA A hAV ⧸ 𝔭) X) = x := by
    change chiBar A hAV 𝔭 hV hev h1P h𝔭m (algebraMap k[X] (CA A hAV ⧸ 𝔭) X) = x
    rw [← Ideal.Quotient.mk_algebraMap, chiBar_mk, chiCA_algebraMap, aeval_X]
  have hUR : Submodule.span k (Set.range (fK A hAV 𝔭)) ≤ Subalgebra.toSubmodule φA.range :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun y => ⟨_, rfl⟩)
  have h1U : (1 : FractionRing (CA A hAV ⧸ 𝔭)) ∈ Submodule.span k (Set.range (fK A hAV 𝔭)) := by
    rw [← fK_one A hAV 𝔭 h1 hA1]; exact Submodule.subset_span ⟨_, rfl⟩
  have hzU : zK A hAV 𝔭 ∈ Submodule.span k (Set.range (fK A hAV 𝔭)) := by
    rw [← fK_x A hAV 𝔭 hx hAx]; exact Submodule.subset_span ⟨_, rfl⟩
  have hUH : Submodule.span k (Set.range (fK A hAV 𝔭)) ≤
      riemannRochSpace (Divisor.poles hK (Units.mk0 (zK A hAV 𝔭) hz)) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun y => fK_mem_poles A hAV hsat 𝔭 hAio h𝔭 y)
  have hUgen : IntermediateField.adjoin k
      ((Submodule.span k (Set.range (fK A hAV 𝔭)) : Submodule k _) :
        Set (FractionRing (CA A hAV ⧸ 𝔭))) = ⊤ := by
    rw [eq_top_iff, ← adjoin_fK_eq_top A hAV 𝔭 hx hAx]
    exact IntermediateField.adjoin_le_iff.mpr fun w hw =>
      IntermediateField.subset_adjoin k _ (Submodule.subset_span hw)
  haveI := finiteDimensional_riemannRochSpace hK (Divisor.poles hK (Units.mk0 (zK A hAV 𝔭) hz))
  haveI : FiniteDimensional k (Submodule.span k (Set.range (fK A hAV 𝔭))) :=
    Submodule.finiteDimensional_of_le hUH
  have hsU : finrank k S' ≤ finrank k (Submodule.span k (Set.range (fK A hAV 𝔭))) := by
    have hli := linearIndependent_fK A hAV 𝔭 hV hev h1P h𝔭m
    have h1' := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h1'
    rw [← h1']
    exact Submodule.finrank_mono (Submodule.span_mono
      (Set.range_subset_iff.mpr fun j => ⟨_, rfl⟩))
  have hO : ∀ o ∈ integralClosure (Algebra.adjoin k {zK A hAV 𝔭}) (FractionRing (CA A hAV ⧸ 𝔭)),
      ∃ t a, chiBar A hAV 𝔭 hV hev h1P h𝔭m t ≠ 0 ∧
        algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) t * o =
          algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a := by
    intro o ho
    obtain ⟨j₀, hj₀⟩ := exists_mem_nsmul_poles hK (Units.mk0 (zK A hAV 𝔭) hz) ho
    exact inLoc_of_mem_rr hinc hK hKk φA χA hxF _ (zK A hAV 𝔭) hφz hz htr hχz
      (Submodule.span k (Set.range (fK A hAV 𝔭))) hUR h1U hzU hUH hUgen (finrank k S') hsU hsb
      (by omega) (by omega) j₀ o hj₀
  have hzB : zK A hAV 𝔭 ∈ B := by rw [← hφz]; exact hB1 _
  have hloc := inLoc_of_mem_valuationSubring hK
    (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)))
    (chiBar A hAV 𝔭 hV hev h1P h𝔭m) (zK A hAV 𝔭) htr B hBtop hkB hzB hunit hB2 hO
  -- `Φ` takes values in `B`
  have hΦB : ∀ q, Φ q ∈ B := by
    intro q
    by_contra hq
    have hv0 : Φ q ≠ 0 := fun h0 => hq (h0 ▸ B.zero_mem)
    have hinv : (Φ q)⁻¹ ∈ B := (B.mem_or_inv_mem (Φ q)).resolve_left hq
    obtain ⟨t, a, ht, hta⟩ := hloc _ hinv
    obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1' : algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 a') * Φ q =
          algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 t') := by
      rw [← hta, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
    have h2 := hΦev q a' t' h1'
    have hχa : chiCA A hAV hV hev h1P a' = 0 := by
      by_contra hne
      have hne' : chiBar A hAV 𝔭 hV hev h1P h𝔭m (Ideal.Quotient.mk 𝔭 a') ≠ 0 := by
        rwa [chiBar_mk]
      obtain ⟨hne0, hinvB⟩ := hunit _ hne'
      apply hq
      have : Φ q = algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))
          (Ideal.Quotient.mk 𝔭 t') *
            (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))
              (Ideal.Quotient.mk 𝔭 a'))⁻¹ := by
        rw [← h1', mul_comm, ← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
      rw [this]
      exact B.mul_mem _ _ (hB1 _) hinvB
    rw [hχa, zero_mul] at h2
    exact ht (by rw [chiBar_mk]; exact h2.symm)
  -- the residue field of the point is `F`
  have hιsurj : Function.Surjective ι := by
    intro w
    obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective w
    obtain ⟨t, a, ht, hta⟩ := hloc v v.property
    refine ⟨chiBar A hAV 𝔭 hV hev h1P h𝔭m a / chiBar A hAV 𝔭 hV hev h1P h𝔭m t, ?_⟩
    have hta' : φB t * v = φB a := Subtype.ext hta
    rw [map_div₀, hι, hι, ← hta', map_mul, mul_div_cancel_left₀ _ (hres0 t ht)]
  let ιe : F ≃+* IsLocalRing.ResidueField B := RingEquiv.ofBijective ι ⟨ι.injective, hιsurj⟩
  let ρB : B →+* F := ιe.symm.toRingHom.comp (IsLocalRing.residue B)
  have hρB : ∀ (v : B) (t a : CA A hAV ⧸ 𝔭), chiBar A hAV 𝔭 hV hev h1P h𝔭m t ≠ 0 →
      algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) t * v =
        algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a →
      ρB v = chiBar A hAV 𝔭 hV hev h1P h𝔭m a / chiBar A hAV 𝔭 hV hev h1P h𝔭m t := by
    intro v t a ht hta
    apply ιe.injective
    rw [show ιe (ρB v) = IsLocalRing.residue B v from ιe.apply_symm_apply _,
      show ιe (chiBar A hAV 𝔭 hV hev h1P h𝔭m a / chiBar A hAV 𝔭 hV hev h1P h𝔭m t) =
        ι (chiBar A hAV 𝔭 hV hev h1P h𝔭m a / chiBar A hAV 𝔭 hV hev h1P h𝔭m t) from rfl]
    have hta' : φB t * v = φB a := Subtype.ext hta
    rw [map_div₀, hι, hι, ← hta', map_mul, mul_div_cancel_left₀ _ (hres0 t ht)]
  -- the place
  have hint : (Place.ofValuationSubring hK hkB hBtop).integers = B :=
    Place.integers_ofValuationSubring hK hkB hBtop
  let toB : (Place.ofValuationSubring hK hkB hBtop).integers →+* B :=
    { toFun := fun v => ⟨v, (SetLike.ext_iff.mp hint _).mp v.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h10 : chiBar A hAV 𝔭 hV hev h1P h𝔭m 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  let ρ : (Place.ofValuationSubring hK hkB hBtop).integers →ₐ[k] F :=
    { toRingHom := ρB.comp toB
      commutes' := fun c => by
        change ρB ⟨algebraMap k (FractionRing (CA A hAV ⧸ 𝔭)) c, _⟩ = algebraMap k F c
        rw [hρB _ 1 (algebraMap k (CA A hAV ⧸ 𝔭) c) h10 (by
          rw [map_one, one_mul]
          exact (IsScalarTower.algebraMap_apply k (CA A hAV ⧸ 𝔭) _ c).symm),
          map_one, div_one, chiBar_algebraMap_k] }
  have hρsurj : Function.Surjective ρ := by
    intro f
    obtain ⟨a, rfl⟩ := hχsurj f
    refine ⟨⟨algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a, by rw [hint]; exact hB1 a⟩, ?_⟩
    change ρB ⟨_, hB1 a⟩ = _
    rw [hρB _ 1 a h10 (by rw [map_one, one_mul]), map_one, div_one]
  have hres : ∀ q, ∃ h : Φ q ∈ (Place.ofValuationSubring hK hkB hBtop).integers,
      ρ ⟨Φ q, h⟩ = evQ hV q := by
    intro q
    refine ⟨by rw [hint]; exact hΦB q, ?_⟩
    obtain ⟨t, a, ht, hta⟩ := hloc _ (hΦB q)
    obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    change ρB ⟨Φ q, hΦB q⟩ = evQ hV q
    rw [hρB _ _ _ ht hta]
    have h2 := hΦev q t' a' hta
    rw [chiBar_mk] at ht
    rw [chiBar_mk, chiBar_mk, div_eq_iff ht, ← h2, mul_comm]
  -- multiplicativity and generation
  have hmul : ∀ y q, Φ (Abar A hAV y q) =
      Φ (Abar A hAV y (one₁ (b := b) (V := V) h1P)) * Φ q := by
    intro y q
    rw [show Abar A hAV y q = (toCA A hAV (abarElt A hAV y)) • q from rfl,
      show Abar A hAV y (one₁ (b := b) (V := V) h1P) =
        (toCA A hAV (abarElt A hAV y)) • (one₁ (b := b) (V := V) h1P) from rfl,
      hΦa, hΦa, hΦ1, mul_one]
  have hfy : ∀ y, Φ (Abar A hAV y (one₁ (b := b) (V := V) h1P)) = fK A hAV 𝔭 y := by
    intro y
    rw [show Abar A hAV y (one₁ (b := b) (V := V) h1P) =
        (toCA A hAV (abarElt A hAV y)) • (one₁ (b := b) (V := V) h1P) from rfl, hΦa, hΦ1,
      mul_one]
    rfl
  have hgen' : IntermediateField.adjoin k
      (Set.range fun y : S' => Φ (Abar A hAV y (one₁ (b := b) (V := V) h1P))) = ⊤ := by
    rw [show (fun y : S' => Φ (Abar A hAV y (one₁ (b := b) (V := V) h1P))) = fK A hAV 𝔭 from
      funext hfy]
    exact adjoin_fK_eq_top A hAV 𝔭 hx hAx
  exact ⟨FractionRing (CA A hAV ⧸ 𝔭), inferInstance, inferInstance, hK, hKk,
    Place.ofValuationSubring hK hkB hBtop, Φ, ρ, hρsurj, hmul, hΦ1, hres, hgen'⟩

/-- **`LocalModelHyp` from (inc)**: the geometric heart of §3 holds for all data of `pc:second`,
given the classical growth inequality of the Hilbert function. -/
theorem localModelHyp_of_incBound [CharZero k] [FiniteDimensional k F] (hinc : IncBound k) :
    LocalModelHyp k F := by
  intro x S' T P l b A V h1 hx hV hAV h1P hsym hxF _ _ hsat hA1 hAx hev hcomm _ hAio hD hN
  exact localModel_of_incBound hinc A hAV h1 hx hV h1P hsym hxF hsat hA1 hAx hev hcomm hAio hD hN

/-- **Theorem `pts`, case (A)**, with only the classical inputs (inc) and (mix). -/
theorem pts_A_of_inc [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hinc : IncBound k) (hmix : MixBound k)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k (W * W) = 2 * r + 1 + γ)
    (hA : 4 * γ < r) (hd : 4 * r + 1 + (3 * γ + 1) / 2 ≤ finrank k F) :
    CurveThrough W h1 (r + γ) :=
  pts_A' hsym (localModelHyp_of_incBound hinc) hmix W h1 hr hW hW2 hA hd

end Castelnuovo.LocalAlg
