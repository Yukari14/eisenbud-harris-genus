import Castelnuovo.PcSecond

/-!
# Section 3, local algebra: the operator algebra `𝒜` and its character

Source: `linear_ranges.tex`, §3 (after `pc:second`). The operators `A_y` (`y ∈ S'`) preserve the
saturated relation module `V` and commute modulo `V`, so they induce commuting
`k[X]`-endomorphisms `Ā_y` of `𝓜 = M / V`. Let `𝒜 = k[X][Ā_y]`. Evaluation `ev` kills `V`, so it
descends to `𝓜 → F` and satisfies `ev(Ā_y m) = y · ev m`. Hence every `a ∈ 𝒜` acts on the image
of `ev` by a scalar `χ(a) ∈ F`, and `χ : 𝒜 → F` is a ring homomorphism; it is onto because
`χ(X) = x` and `k[x] = F`. Its kernel `𝔪` is a maximal ideal with residue field `F`.
-/

namespace Castelnuovo.LocalAlg

open Module Polynomial

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {x : F} {P : Submodule k F} {l : ℕ} {b : Basis (Fin l) k P}
variable {V : Submodule k[X] (Fin l → k[X])}

/-- Evaluation descends to the quotient `𝓜 = M / V`. -/
noncomputable def evQ (hV : ∀ m ∈ V, ev x b m = 0) : ((Fin l → k[X]) ⧸ V) →ₗ[k] F :=
  ((V.restrictScalars k).liftQ (ev x b) fun m hm => (LinearMap.mem_ker).mpr (hV m hm)).comp
    (Submodule.Quotient.restrictScalarsEquiv k V).symm.toLinearMap

theorem evQ_mk (hV : ∀ m ∈ V, ev x b m = 0) (m : Fin l → k[X]) :
    evQ hV (Submodule.Quotient.mk m) = ev x b m := rfl

variable {S' : Submodule k F}

/-- The induced operators on `𝓜`. -/
noncomputable def Abar (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
    (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) (y : S') : Module.End k[X] ((Fin l → k[X]) ⧸ V) :=
  V.mapQ V (A y) fun m hm => hAV y m hm

theorem Abar_mk (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
    (y : S') (m : Fin l → k[X]) :
    Abar A hAV y (Submodule.Quotient.mk m) = Submodule.Quotient.mk (A y m) := rfl

theorem Abar_comm (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
    (hcomm : ∀ y y' m, A y (A y' m) - A y' (A y m) ∈ V) (y y' : S') :
    Abar A hAV y * Abar A hAV y' = Abar A hAV y' * Abar A hAV y := by
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    rw [Module.End.mul_apply, Module.End.mul_apply, Abar_mk, Abar_mk, Abar_mk, Abar_mk]
    exact (Submodule.Quotient.eq V).mpr (hcomm y y' m)

/-- The operator algebra `𝒜 = k[X][Ā_y]`. -/
noncomputable def opAlg (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
    (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) : Subalgebra k[X] (Module.End k[X] ((Fin l → k[X]) ⧸ V)) :=
  Algebra.adjoin k[X] (Set.range (Abar A hAV))

theorem opAlg_isMulCommutative (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
    (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) (hcomm : ∀ y y' m, A y (A y' m) - A y' (A y m) ∈ V) :
    IsMulCommutative (opAlg A hAV) := by
  refine Algebra.isMulCommutative_adjoin k[X] ?_
  rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ -
  exact Abar_comm A hAV hcomm y y'

/-- Every element of `𝒜` acts on the image of `ev` by a scalar. -/
theorem exists_scalar (hV : ∀ m ∈ V, ev x b m = 0) (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
    (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
    {a : Module.End k[X] ((Fin l → k[X]) ⧸ V)} (ha : a ∈ opAlg A hAV) :
    ∃ c : F, ∀ q, evQ hV (a q) = c * evQ hV q := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨y, rfl⟩ := ha
    refine ⟨y, fun q => ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H m => rw [Abar_mk, evQ_mk, evQ_mk, hev]
  | algebraMap g =>
    refine ⟨aeval x g, fun q => ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul, evQ_mk, evQ_mk, ev_smul]
  | add a a' _ _ ha ha' =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := ha'
    exact ⟨c + c', fun q => by rw [LinearMap.add_apply, map_add, hc, hc', add_mul]⟩
  | mul a a' _ _ ha ha' =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := ha'
    exact ⟨c * c', fun q => by rw [show (a * a') q = a (a' q) from rfl, hc, hc', mul_assoc]⟩

section Character

variable (hV : ∀ m ∈ V, ev x b m = 0) (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
  (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
  (h1P : (1 : F) ∈ P)

/-- The class of the constant `1`. -/
noncomputable def one₁ (h1P : (1 : F) ∈ P) : (Fin l → k[X]) ⧸ V :=
  Submodule.Quotient.mk (iota b ⟨1, h1P⟩)

theorem evQ_one₁ : evQ hV (one₁ (b := b) (V := V) h1P) = 1 := by
  rw [one₁, evQ_mk, ev_iota]

include hev in
theorem evQ_apply_eq {a : Module.End k[X] ((Fin l → k[X]) ⧸ V)} (ha : a ∈ opAlg A hAV) (q) :
    evQ hV (a q) = evQ hV (a (one₁ (b := b) h1P)) * evQ hV q := by
  obtain ⟨c, hc⟩ := exists_scalar hV A hAV hev ha
  rw [hc, hc, evQ_one₁, mul_one]

include hev in
/-- The character `χ : 𝒜 → F`, `a ↦ ev(a · 1)`. -/
noncomputable def chi : opAlg A hAV →+* F where
  toFun a := evQ hV ((a : Module.End k[X] _) (one₁ (b := b) h1P))
  map_one' := by
    change evQ hV ((1 : Module.End k[X] _) (one₁ (b := b) h1P)) = 1
    rw [Module.End.one_apply, evQ_one₁]
  map_mul' a a' := by
    change evQ hV (((a : Module.End k[X] ((Fin l → k[X]) ⧸ V)) * (a' : Module.End k[X] ((Fin l → k[X]) ⧸ V))) (one₁ (b := b) h1P)) = _
    rw [Module.End.mul_apply, evQ_apply_eq hV A hAV hev h1P a.property]
  map_zero' := by
    change evQ hV ((0 : Module.End k[X] _) (one₁ (b := b) h1P)) = 0
    rw [LinearMap.zero_apply, map_zero]
  map_add' a a' := by
    change evQ hV (((a : Module.End k[X] ((Fin l → k[X]) ⧸ V)) + (a' : Module.End k[X] ((Fin l → k[X]) ⧸ V))) (one₁ (b := b) h1P)) = _
    rw [LinearMap.add_apply, map_add]

theorem chi_apply (a : opAlg A hAV) :
    chi hV A hAV hev h1P a = evQ hV ((a : Module.End k[X] _) (one₁ (b := b) h1P)) := rfl

theorem chi_algebraMap (g : k[X]) :
    chi hV A hAV hev h1P (algebraMap k[X] (opAlg A hAV) g) = aeval x g := by
  rw [chi_apply]
  change evQ hV ((algebraMap k[X] (Module.End k[X] _) g) (one₁ (b := b) h1P)) = _
  rw [Module.algebraMap_end_apply, one₁, ← Submodule.Quotient.mk_smul, evQ_mk, ev_smul, ev_iota,
    mul_one]

/-- `χ` is onto when `k[x] = F`. -/
theorem chi_surjective [FiniteDimensional k F] (hxF : IntermediateField.adjoin k {x} = ⊤) :
    Function.Surjective (chi hV A hAV hev h1P) := by
  intro f
  have hint : IsAlgebraic k x := (IsIntegral.of_finite k x).isAlgebraic
  have h2 : Algebra.adjoin k {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint, hxF,
      IntermediateField.top_toSubalgebra]
  have hf : f ∈ (aeval x : k[X] →ₐ[k] F).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, h2]; exact Algebra.mem_top
  obtain ⟨g, rfl⟩ := hf
  exact ⟨algebraMap k[X] (opAlg A hAV) g, chi_algebraMap hV A hAV hev h1P g⟩

/-- `𝔪 = ker χ` is a maximal ideal of `𝒜` with residue field `F`. -/
theorem ker_chi_isMaximal [FiniteDimensional k F] (hxF : IntermediateField.adjoin k {x} = ⊤) :
    (RingHom.ker (chi hV A hAV hev h1P)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (chi_surjective hV A hAV hev h1P hxF)

end Character

section Finite

variable (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)

include hsat in
/-- `𝓜 = M / V` is torsion free (`V` is saturated). -/
theorem isTorsionFree_quot : Module.IsTorsionFree k[X] ((Fin l → k[X]) ⧸ V) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun g q h => ?_
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
      exact (Submodule.Quotient.mk_eq_zero V).mpr (hsat g hg m h)

include hsat in
/-- `𝓜` is free of finite rank over `k[z]`. -/
theorem free_quot : Module.Free k[X] ((Fin l → k[X]) ⧸ V) := by
  haveI := isTorsionFree_quot hsat
  exact Module.free_of_finite_type_torsion_free' (R := k[X])

include hsat in
/-- `𝒜` is finite over `k[z]`. -/
theorem finite_opAlg (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
    (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) : Module.Finite k[X] (opAlg A hAV) := by
  haveI := free_quot hsat
  haveI : Module.Finite k[X] (Module.End k[X] ((Fin l → k[X]) ⧸ V)) :=
    Module.Finite.linearMap _ _ _ _
  exact Module.Finite.of_injective (opAlg A hAV).val.toLinearMap Subtype.val_injective

include hsat in
/-- `𝒜` is torsion free over `k[z]`. -/
theorem isTorsionFree_opAlg (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X]))
    (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) : Module.IsTorsionFree k[X] (opAlg A hAV) := by
  haveI := isTorsionFree_quot hsat
  refine Module.IsTorsionFree.of_smul_eq_zero (R := k[X]) (M := opAlg A hAV) fun g a h => ?_
  by_cases hg : g = 0
  · exact Or.inl hg
  · right
    apply Subtype.ext
    refine LinearMap.ext fun q => ?_
    have h2 : g • ((a : Module.End k[X] ((Fin l → k[X]) ⧸ V)) q) = 0 := by
      have := congrArg (fun a : opAlg A hAV => (a : Module.End k[X] ((Fin l → k[X]) ⧸ V)) q) h
      simpa using this
    rcases (smul_eq_zero.mp h2) with h3 | h3
    · exact absurd h3 hg
    · simpa using h3

end Finite

section MinimalPrime

open scoped IsMulCommutative

variable (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)
  (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
  [IsMulCommutative (opAlg A hAV)]

include hsat in
/-- A minimal prime of `𝒜` is the annihilator of a nonzero element of `𝓜` (it is an associated
prime of the faithful finite module `𝓜`). -/
theorem exists_annihilator_eq (𝔭 : Ideal (opAlg A hAV)) (h𝔭 : 𝔭 ∈ minimalPrimes (opAlg A hAV)) :
    ∃ q : (Fin l → k[X]) ⧸ V, q ≠ 0 ∧
      ∀ a : opAlg A hAV, a ∈ 𝔭 ↔ (a : Module.End k[X] ((Fin l → k[X]) ⧸ V)) q = 0 := by
  haveI := finite_opAlg hsat A hAV
  haveI : Algebra.FiniteType k[X] (opAlg A hAV) := inferInstance
  haveI : IsNoetherianRing (opAlg A hAV) := Algebra.FiniteType.isNoetherianRing k[X] (opAlg A hAV)
  haveI : Module.Finite (opAlg A hAV) ((Fin l → k[X]) ⧸ V) :=
    Module.Finite.of_restrictScalars_finite k[X] _ _
  have hfaith : Module.annihilator (opAlg A hAV) ((Fin l → k[X]) ⧸ V) = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Module.mem_annihilator] at ha
    rw [Submodule.mem_bot]
    exact Subtype.ext (LinearMap.ext fun q => ha q)
  have hmin : 𝔭 ∈ (Module.annihilator (opAlg A hAV) ((Fin l → k[X]) ⧸ V)).minimalPrimes := by
    rw [hfaith]; exact h𝔭
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    (opAlg A hAV) ((Fin l → k[X]) ⧸ V) hmin
  obtain ⟨q, hq⟩ := (isAssociatedPrime_iff.mp hass).2
  have hiff : ∀ a : opAlg A hAV, a ∈ 𝔭 ↔ (a : Module.End k[X] ((Fin l → k[X]) ⧸ V)) q = 0 := by
    intro a
    rw [hq, Submodule.mem_colon_singleton, Submodule.mem_bot]
    rfl
  refine ⟨q, fun h0 => ?_, hiff⟩
  have hp := (isAssociatedPrime_iff.mp hass).1
  apply hp.ne_top
  rw [eq_top_iff]
  intro a _
  rw [hiff, h0, map_zero]

include hsat in
/-- A minimal prime meets `k[z]` only in `0`. -/
theorem algebraMap_mem_minimal_iff (𝔭 : Ideal (opAlg A hAV)) (h𝔭 : 𝔭 ∈ minimalPrimes (opAlg A hAV))
    (g : k[X]) : algebraMap k[X] (opAlg A hAV) g ∈ 𝔭 ↔ g = 0 := by
  obtain ⟨q, hq0, hq⟩ := exists_annihilator_eq hsat A hAV 𝔭 h𝔭
  constructor
  · intro hg
    have h1 := (hq _).mp hg
    have h2 : g • q = 0 := by
      rw [← h1]; rfl
    haveI := isTorsionFree_quot hsat
    exact (smul_eq_zero.mp h2).resolve_right hq0
  · rintro rfl
    rw [map_zero]; exact 𝔭.zero_mem

end MinimalPrime

end Castelnuovo.LocalAlg
