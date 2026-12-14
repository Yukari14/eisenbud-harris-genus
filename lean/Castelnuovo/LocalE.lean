import Castelnuovo.LocalK
import Castelnuovo.ConstK

/-!
# Section 3: `b ≤ D` and the exact constant field `E = k`

Source: `linear_ranges.tex`, §3 "Localizing at evaluation":
"Each such field occurs as a composition factor of `𝓜 ⊗ k(z)` because the action is faithful.
In particular `b ≤ D`." and "Let `E` be the exact constant field of `K`. A point over `𝔪` on
the normalization has residue field containing `E` and `F` and takes `f_y` to `y`. Here
`[E:k] ≤ b < N`, so `F` and `E` are linearly disjoint. [...] Evaluation now gives
`s ≤ dim_E H^0((z)_∞) ≤ 1 + b/[E:k]`. It follows that `b ≥ s-1` and `E = k` by (cheap)."
-/

namespace Castelnuovo.LocalAlg

open Module Polynomial TauCeti IntermediateField Castelnuovo.Sym
open scoped nonZeroDivisors

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {x : F} {P : Submodule k F} {l : ℕ} {b : Basis (Fin l) k P}
variable {V : Submodule k[X] (Fin l → k[X])} {S' : Submodule k F}

variable (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
  [IsMulCommutative (opAlg A hAV)]
  (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)
  (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime]

include hsat in
theorem algebraMap_K_injective (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) :
    Function.Injective (algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭))) := by
  rw [IsScalarTower.algebraMap_eq k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]
  exact (IsFractionRing.injective (CA A hAV ⧸ 𝔭) _).comp
    (quot_algebraMap_injective A hAV hsat 𝔭 h𝔭)

theorem aeval_zK (p : k[X]) :
    aeval (zK A hAV 𝔭) p = algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) p := by
  rw [zK, aeval_algebraMap_apply, aeval_X_left_apply]

include hsat in
theorem transcendental_zK (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) :
    Transcendental k (zK A hAV 𝔭) := by
  rw [transcendental_iff]
  intro p hp
  rw [aeval_zK] at hp
  exact algebraMap_K_injective A hAV hsat 𝔭 h𝔭 (hp.trans (map_zero _).symm)

theorem algebraMap_mem_adjoin_zK (p : k[X]) :
    algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) p ∈ k⟮zK A hAV 𝔭⟯ := by
  rw [← aeval_zK]
  exact IntermediateField.algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _)

include hsat in
/-- **`b ≤ D`**: `[K : k(z)] ≤ rank_{k[z]} 𝓜`. A `k(z)`-basis of `K`, after clearing
denominators, gives `k[z]`-independent elements of `𝒜/𝔭 ≅ 𝒜 q₀ ⊆ 𝓜`. -/
theorem finrank_K_le_D (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) :
    finrank k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭)) ≤
      finrank k[X] ((Fin l → k[X]) ⧸ V) := by
  classical
  obtain ⟨q₀, -, hq⟩ := CA.exists_annihilator_eq A hAV hsat 𝔭 h𝔭
  have hK := isFunctionField_K A hAV hsat 𝔭 h𝔭
  have htr := transcendental_zK A hAV hsat 𝔭 h𝔭
  haveI : FiniteDimensional k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭)) :=
    hK.finiteDimensional_adjoin htr
  haveI : Module.Free k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭)) :=
    Module.Free.of_divisionRing _ _
  set n := finrank k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭))
  let g := Module.finBasis k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (CA A hAV ⧸ 𝔭)⁰
    (Finset.univ : Finset (Fin n)) (fun i => (g i : FractionRing (CA A hAV ⧸ 𝔭)))
  choose r hr using fun i => hd i (Finset.mem_univ i)
  choose r' hr' using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (r i)
  have hdK : algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) (d : CA A hAV ⧸ 𝔭) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  have hli : LinearIndependent k[X] (fun i => (r' i) • q₀) := by
    rw [Fintype.linearIndependent_iff]
    intro p hp
    have h1 : (∑ j, algebraMap k[X] (CA A hAV) (p j) * r' j) • q₀ = 0 := by
      rw [Finset.sum_smul]
      simpa only [mul_smul, algebraMap_smul] using hp
    have h2 := (hq _).mpr h1
    have h3 : ∑ j, algebraMap k[X] (CA A hAV ⧸ 𝔭) (p j) * r j = 0 := by
      have := (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭)).mpr h2
      rw [map_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hr' j, Ideal.Quotient.mk_algebraMap]
    have h4 : algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) (d : CA A hAV ⧸ 𝔭) *
        ∑ j, algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) (p j) * (g j : _) = 0 := by
      have := congrArg (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))) h3
      rw [map_sum, map_zero] at this
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hr j, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]
      ring
    have h5 := (mul_eq_zero.mp h4).resolve_left hdK
    have h6 : ∑ j, (⟨algebraMap k[X] _ (p j), algebraMap_mem_adjoin_zK A hAV 𝔭 (p j)⟩ :
        k⟮zK A hAV 𝔭⟯) • g j = 0 := by
      rw [← h5]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    intro j
    have h7 := congrArg Subtype.val (Fintype.linearIndependent_iff.mp g.linearIndependent _ h6 j)
    exact algebraMap_K_injective A hAV hsat 𝔭 h𝔭 (h7.trans (map_zero _).symm)
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

include hsat in
/-- **`f_y ∈ L((z)_∞)`** (§3): integral over `k[z]` at finite places, `f_y/z` integral over
`k[1/z]` at the poles of `z`. -/
theorem fK_mem_poles (hAio : ∀ y (p : P), A y (iota b p) ∈ Mdeg l 1)
    (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) (y : S') :
    fK A hAV 𝔭 y ∈ riemannRochSpace (Divisor.poles (isFunctionField_K A hAV hsat 𝔭 h𝔭)
      (Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭))) := by
  have hz := zK_ne_zero A hAV hsat 𝔭 h𝔭
  have hK := isFunctionField_K A hAV hsat 𝔭 h𝔭
  have hzv : ((Units.mk0 (zK A hAV 𝔭) hz : (FractionRing (CA A hAV ⧸ 𝔭))ˣ) :
      FractionRing (CA A hAV ⧸ 𝔭)) = zK A hAV 𝔭 := Units.val_mk0 hz
  have h₀ : ∀ Q : Place k (FractionRing (CA A hAV ⧸ 𝔭)),
      0 ≤ Q.ord ((Units.mk0 (zK A hAV 𝔭) hz : (FractionRing (CA A hAV ⧸ 𝔭))ˣ) :
        FractionRing (CA A hAV ⧸ 𝔭)) →
      ∀ r : Algebra.adjoin k ({zK A hAV 𝔭} : Set (FractionRing (CA A hAV ⧸ 𝔭))),
        algebraMap _ (FractionRing (CA A hAV ⧸ 𝔭)) r ∈ Q.integers := by
    intro Q hQ r
    rw [hzv] at hQ
    exact LocalPole.adjoin_mem_integers hQ r
  have hinf : ∀ Q : Place k (FractionRing (CA A hAV ⧸ 𝔭)),
      Q.ord ((Units.mk0 (zK A hAV 𝔭) hz : (FractionRing (CA A hAV ⧸ 𝔭))ˣ) :
        FractionRing (CA A hAV ⧸ 𝔭)) < 0 →
      ∀ r : Algebra.adjoin k ({(zK A hAV 𝔭)⁻¹} : Set (FractionRing (CA A hAV ⧸ 𝔭))),
        algebraMap _ (FractionRing (CA A hAV ⧸ 𝔭)) r ∈ Q.integers := by
    intro Q hQ r
    rw [hzv] at hQ
    refine LocalPole.adjoin_mem_integers ?_ r
    rw [Q.ord_inv]; omega
  have hfinf : IsIntegral (Algebra.adjoin k ({(zK A hAV 𝔭)⁻¹} : Set (FractionRing (CA A hAV ⧸ 𝔭))))
      (fK A hAV 𝔭 y / ((Units.mk0 (zK A hAV 𝔭) hz : (FractionRing (CA A hAV ⧸ 𝔭))ˣ) :
        FractionRing (CA A hAV ⧸ 𝔭))) := by
    rw [hzv]; exact isIntegral_fK_div A hAV 𝔭 hAio hz y
  exact LocalPole.mem_riemannRochSpace_poles hK _ h₀ hinf (isIntegral_fK A hAV 𝔭 y) hfinf

section Chi

variable (hV : ∀ m ∈ V, ev x b m = 0) (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
  (h1P : (1 : F) ∈ P)

/-- `χ` on `CA`. -/
noncomputable def chiCA : CA A hAV →+* F where
  toFun a := chi hV A hAV hev h1P a
  map_one' := (chi hV A hAV hev h1P).map_one
  map_mul' a a' := (chi hV A hAV hev h1P).map_mul a a'
  map_zero' := (chi hV A hAV hev h1P).map_zero
  map_add' a a' := (chi hV A hAV hev h1P).map_add a a'

theorem chi_abarElt (y : S') : chi hV A hAV hev h1P (abarElt A hAV y) = y := by
  rw [chi_apply]
  change evQ hV (Abar A hAV y (one₁ (b := b) h1P)) = y
  rw [one₁, Abar_mk, evQ_mk, hev, ev_iota, mul_one]

theorem chiCA_algebraMap (g : k[X]) :
    chiCA A hAV hV hev h1P (algebraMap k[X] (CA A hAV) g) = aeval x g :=
  chi_algebraMap hV A hAV hev h1P g

variable (h𝔭m : ∀ a ∈ 𝔭, chiCA A hAV hV hev h1P a = 0)

/-- `χ̄ : 𝒜/𝔭 → F` (`𝔭 ⊆ 𝔪`). -/
noncomputable def chiBar : CA A hAV ⧸ 𝔭 →+* F :=
  Ideal.Quotient.lift 𝔭 (chiCA A hAV hV hev h1P) h𝔭m

theorem chiBar_mk (a : CA A hAV) :
    chiBar A hAV 𝔭 hV hev h1P h𝔭m (Ideal.Quotient.mk 𝔭 a) = chiCA A hAV hV hev h1P a :=
  Ideal.Quotient.lift_mk _ _ _

theorem chiBar_surjective [FiniteDimensional k F] (hxF : IntermediateField.adjoin k {x} = ⊤) :
    Function.Surjective (chiBar A hAV 𝔭 hV hev h1P h𝔭m) := by
  intro f
  obtain ⟨a, ha⟩ := chi_surjective hV A hAV hev h1P hxF f
  exact ⟨Ideal.Quotient.mk 𝔭 (show CA A hAV from a), (chiBar_mk A hAV 𝔭 hV hev h1P h𝔭m _).trans ha⟩

theorem chiBar_algebraMap_k (c : k) :
    chiBar A hAV 𝔭 hV hev h1P h𝔭m (algebraMap k (CA A hAV ⧸ 𝔭) c) = algebraMap k F c := by
  rw [← Ideal.Quotient.mk_algebraMap, chiBar_mk]
  change chiCA A hAV hV hev h1P (algebraMap k[X] (CA A hAV) (C c)) = _
  rw [chiCA_algebraMap, aeval_C]

theorem chiBar_fK (y : S') :
    chiBar A hAV 𝔭 hV hev h1P h𝔭m (Ideal.Quotient.mk 𝔭 (toCA A hAV (abarElt A hAV y))) = y := by
  rw [chiBar_mk]
  exact chi_abarElt A hAV hV hev h1P y

/-- **A point over `𝔪`**: a valuation ring of `K` containing `𝒜/𝔭` in which `𝔪/𝔭` consists of
nonunits. -/
theorem exists_valuationSubring :
    ∃ B : ValuationSubring (FractionRing (CA A hAV ⧸ 𝔭)),
      (∀ a, algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a ∈ B) ∧
      (∀ a, chiBar A hAV 𝔭 hV hev h1P h𝔭m a = 0 →
        algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a ∈ B.nonunits) := by
  set φ := algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let eR : (CA A hAV ⧸ 𝔭) ≃+* φ.range := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a a' h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let χ₂ : φ.range →+* F := (chiBar A hAV 𝔭 hV hev h1P h𝔭m).comp eR.symm.toRingHom
  obtain ⟨B, hRB, hnon⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (RingHom.ker χ₂) (RingHom.ker_ne_top χ₂)
  refine ⟨B, fun a => hRB (RingHom.mem_range_self φ a), fun a ha => hnon ⟨eR a, ?_, rfl⟩⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change chiBar A hAV 𝔭 hV hev h1P h𝔭m (eR.symm (eR a)) = 0
  rw [RingEquiv.symm_apply_apply]
  exact ha

include hsat in
theorem valuationSubring_ne_top [FiniteDimensional k F] (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV))
    (B : ValuationSubring (FractionRing (CA A hAV ⧸ 𝔭)))
    (hB2 : ∀ a, chiBar A hAV 𝔭 hV hev h1P h𝔭m a = 0 →
        algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a ∈ B.nonunits) :
    B ≠ ⊤ := by
  intro htop
  set a := algebraMap k[X] (CA A hAV ⧸ 𝔭) (minpoly k x)
  have ha : chiBar A hAV 𝔭 hV hev h1P h𝔭m a = 0 := by
    rw [show a = Ideal.Quotient.mk 𝔭 (algebraMap k[X] (CA A hAV) (minpoly k x)) from
      (Ideal.Quotient.mk_algebraMap _ _ _).symm, chiBar_mk, chiCA_algebraMap, minpoly.aeval]
  have hne : algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) a ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply]
    intro h
    exact minpoly.ne_zero (IsIntegral.of_finite k x)
      (algebraMap_K_injective A hAV hsat 𝔭 h𝔭 (h.trans (map_zero _).symm))
  have hnu := (B.mem_nonunits_iff_or).mp (hB2 a ha)
  rcases hnu with h0 | hinv
  · exact hne h0
  · exact hinv (by rw [htop]; trivial)

end Chi

section Count

variable (hV : ∀ m ∈ V, ev x b m = 0) (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
  (h1P : (1 : F) ∈ P) (h𝔭m : ∀ a ∈ 𝔭, chiCA A hAV hV hev h1P a = 0)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
include hsat hV hev h1P h𝔭m in
/-- **`[E:k] · s ≤ ℓ((z)_∞)`** (§3): at a point over `𝔪`, the residue field receives `E` and `F`
compatibly and `f_y ↦ y`; linear disjointness makes the `E`-multiples of the `f_y` independent. -/
theorem finrank_mul_le_dim [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hxF : IntermediateField.adjoin k {x} = ⊤)
    (hAio : ∀ y (p : P), A y (iota b p) ∈ Mdeg l 1)
    (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV))
    (he : finrank k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) < finrank k F) :
    finrank k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) * finrank k S' ≤
      Divisor.dim (Divisor.poles (isFunctionField_K A hAV hsat 𝔭 h𝔭)
        (Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭))) := by
  classical
  have hK := isFunctionField_K A hAV hsat 𝔭 h𝔭
  set H := Divisor.poles hK (Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭))
  set φ := algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))
  haveI hEfin : FiniteDimensional k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) :=
    hK.finiteDimensional_algebraicClosure
  obtain ⟨B, hB1, hB2⟩ := exists_valuationSubring A hAV 𝔭 hV hev h1P h𝔭m
  have hBtop := valuationSubring_ne_top A hAV hsat 𝔭 hV hev h1P h𝔭m h𝔭 B hB2
  have hkB : ∀ c : k, algebraMap k (FractionRing (CA A hAV ⧸ 𝔭)) c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply k (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]
    exact hB1 _
  -- the place and the constants
  set 𝔓 := Place.ofValuationSubring hK hkB hBtop
  have hint : 𝔓.integers = B := Place.integers_ofValuationSubring hK hkB hBtop
  have hEB : ∀ c : algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭)), (c : FractionRing _) ∈ B :=
    fun c => hint ▸ (Place.mem_algebraicClosure_iff_forall_mem_integers hK).mp c.property 𝔓
  -- residue maps
  let ρ := IsLocalRing.residue B
  let φB : (CA A hAV ⧸ 𝔭) →+* B :=
    { toFun := fun a => ⟨φ a, hB1 a⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a a' => Subtype.ext (map_mul φ a a')
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a a' => Subtype.ext (map_add φ a a') }
  have hker : RingHom.ker (chiBar A hAV 𝔭 hV hev h1P h𝔭m) ≤ RingHom.ker (ρ.comp φB) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.coe_mem_nonunits_iff).mp (hB2 a ha)
  let ι : F →+* IsLocalRing.ResidueField B :=
    (chiBar A hAV 𝔭 hV hev h1P h𝔭m).liftOfSurjective
      (chiBar_surjective A hAV 𝔭 hV hev h1P h𝔭m hxF) ⟨ρ.comp φB, hker⟩
  have hι : ∀ a, ι (chiBar A hAV 𝔭 hV hev h1P h𝔭m a) = ρ (φB a) := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  let ιE : algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭)) →+* B :=
    { toFun := fun c => ⟨c, hEB c⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ρE := ρ.comp ιE
  have hkφ : ∀ c : k, (⟨algebraMap k (FractionRing (CA A hAV ⧸ 𝔭)) c, hkB c⟩ : B) =
      φB (algebraMap k (CA A hAV ⧸ 𝔭) c) := fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply k (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭)) c)
  have hρk : ∀ c : k, ρ ⟨algebraMap k (FractionRing (CA A hAV ⧸ 𝔭)) c, hkB c⟩ =
      ι (algebraMap k F c) := fun c => by
    rw [hkφ, ← hι, chiBar_algebraMap_k]
  have hcomp : ∀ c : k, ρE (algebraMap k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) c) =
      ι (algebraMap k F c) := fun c => by
    rw [← hρk]; rfl
  have hirr := ConstField.irreducible_map_minpoly hsym hxF
    (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) he
  -- bases
  set e := finrank k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭)))
  set s := finrank k S'
  let cb := Module.finBasis k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭)))
  let yb := Module.finBasis k S'
  let u : Fin e × Fin s → FractionRing (CA A hAV ⧸ 𝔭) := fun p =>
    (cb p.1 : FractionRing _) * fK A hAV 𝔭 (yb p.2)
  have hfB : ∀ y : S', fK A hAV 𝔭 y = φ (Ideal.Quotient.mk 𝔭 (toCA A hAV (abarElt A hAV y))) :=
    fun y => rfl
  have hli : LinearIndependent k u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    -- move the relation into `B` and take residues
    have hB0 : (∑ p, (⟨algebraMap k _ (a p), hkB (a p)⟩ : B) * ιE (cb p.1) *
        φB (Ideal.Quotient.mk 𝔭 (toCA A hAV (abarElt A hAV (yb p.2))))) = 0 := by
      apply Subtype.ext
      change B.subtype (∑ p, (⟨algebraMap k _ (a p), hkB (a p)⟩ : B) * ιE (cb p.1) *
        φB (Ideal.Quotient.mk 𝔭 (toCA A hAV (abarElt A hAV (yb p.2))))) = B.subtype 0
      rw [map_sum, map_zero, ← ha]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, map_mul, Algebra.smul_def, mul_assoc]
      rfl
    have hR := congrArg ρ hB0
    rw [map_sum, map_zero] at hR
    simp only [map_mul, hρk] at hR
    have hR2 : ∑ i, ρE (cb i) * ι (∑ j, a (i, j) • (yb j : F)) = 0 := by
      rw [← hR, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, ← hι, chiBar_fK]
      change ρ (ιE (cb i)) * (ι (algebraMap k F (a (i, j))) * ι (yb j)) = _
      ring
    have hw := ConstK.eq_zero_of_sum_mul_eq_zero hxF hirr ρE ι hcomp cb cb.linearIndependent
      _ hR2
    intro p
    have hyind : LinearIndependent k (fun j => (yb j : F)) :=
      yb.linearIndependent.map' S'.subtype (Submodule.ker_subtype S')
    exact Fintype.linearIndependent_iff.mp hyind _ (hw p.1) p.2
  -- all products lie in `L((z)_∞)`
  have hmem : ∀ p, u p ∈ riemannRochSpace H := fun p =>
    ConstK.mul_mem_of_mem_algebraicClosure hK (cb p.1).property
      (fK_mem_poles A hAV hsat 𝔭 hAio h𝔭 (yb p.2))
  haveI := finiteDimensional_riemannRochSpace hK H
  have hle : Submodule.span k (Set.range u) ≤ riemannRochSpace H :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  rw [Divisor.dim_def]
  exact h1

include hsat hV hev h1P h𝔭m in
/-- **`E = k`** (§3): "It follows that `b ≥ s-1` and `E = k` by (cheap)." -/
theorem constField_eq_and_le [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hxF : IntermediateField.adjoin k {x} = ⊤)
    (hAio : ∀ y (p : P), A y (iota b p) ∈ Mdeg l 1)
    (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV))
    (hD : finrank k[X] ((Fin l → k[X]) ⧸ V) + 2 < 2 * finrank k S')
    (hN : 2 * finrank k S' ≤ finrank k F) :
    IsIntegrallyClosedIn k (FractionRing (CA A hAV ⧸ 𝔭)) ∧
      finrank k S' ≤ finrank k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭)) + 1 := by
  have htr := transcendental_zK A hAV hsat 𝔭 h𝔭
  have hzv : ((Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭) :
      (FractionRing (CA A hAV ⧸ 𝔭))ˣ) : FractionRing (CA A hAV ⧸ 𝔭)) = zK A hAV 𝔭 :=
    Units.val_mk0 _
  have htrU : Transcendental k ((Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭) :
      (FractionRing (CA A hAV ⧸ 𝔭))ˣ) : FractionRing (CA A hAV ⧸ 𝔭)) := by
    rw [hzv]; exact htr
  have h1 := ConstK.finrank_algebraicClosure_le (isFunctionField_K A hAV hsat 𝔭 h𝔭)
    (Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭)) htrU
  have h3 := ConstK.dim_poles_le (isFunctionField_K A hAV hsat 𝔭 h𝔭)
    (Units.mk0 (zK A hAV 𝔭) (zK_ne_zero A hAV hsat 𝔭 h𝔭)) htrU
  rw [hzv] at h1 h3
  have h2 := finrank_K_le_D A hAV hsat 𝔭 h𝔭
  have he : finrank k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) < finrank k F := by
    omega
  have h4 := finrank_mul_le_dim A hAV hsat 𝔭 hV hev h1P h𝔭m hsym hxF hAio h𝔭 he
  haveI := (isFunctionField_K A hAV hsat 𝔭 h𝔭).finiteDimensional_algebraicClosure
  have hepos : 0 < finrank k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭))) :=
    Module.finrank_pos
  set e := finrank k (algebraicClosure k (FractionRing (CA A hAV ⧸ 𝔭)))
  set s := finrank k S'
  set bb := finrank k⟮zK A hAV 𝔭⟯ (FractionRing (CA A hAV ⧸ 𝔭))
  set D := finrank k[X] ((Fin l → k[X]) ⧸ V)
  have hes : e * s ≤ bb + e := h4.trans h3
  have he1 : e = 1 := by
    by_contra hne
    obtain ⟨e', he'⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [he', hs'] at hes
    rw [hs'] at hD
    nlinarith [Nat.zero_le (e' * s')]
  refine ⟨(isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one).mpr he1, ?_⟩
  rw [he1, one_mul] at hes
  exact hes

end Count

end Castelnuovo.LocalAlg
