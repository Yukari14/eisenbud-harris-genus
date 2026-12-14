import Castelnuovo.LocalInt

/-!
# Section 3: the commutative algebra `𝒜`, a minimal prime, and `K = Frac(𝒜/𝔭)`

`CA` is `𝒜` with its commutative ring structure (a type synonym, so that ideals, quotients and
fraction fields have a single ring structure to refer to).
-/

namespace Castelnuovo.LocalAlg

open Module Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {x : F} {P : Submodule k F} {l : ℕ} {b : Basis (Fin l) k P}
variable {V : Submodule k[X] (Fin l → k[X])} {S' : Submodule k F}

/-- `𝒜` as a commutative ring. -/
def CA (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V) : Type :=
  opAlg A hAV

noncomputable instance CA.instCommRing {A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])}
    {hAV : ∀ y, ∀ m ∈ V, A y m ∈ V} [hc : IsMulCommutative (opAlg A hAV)] : CommRing (CA A hAV) :=
  { (inferInstance : Ring (opAlg A hAV)) with mul_comm := fun a b => hc.is_comm.comm a b }

variable (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
  [hc : IsMulCommutative (opAlg A hAV)]

/-- The identification `𝒜 = CA`. -/
noncomputable def toCA : opAlg A hAV →+* CA A hAV where
  toFun a := a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of `CA` on `𝓜`. -/
noncomputable def CA.toEnd : CA A hAV →+* Module.End k[X] ((Fin l → k[X]) ⧸ V) where
  toFun a := Subtype.val (show ↥(opAlg A hAV) from a)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance CA.instAlgebra : Algebra k[X] (CA A hAV) :=
  ((toCA A hAV).comp (algebraMap k[X] (opAlg A hAV))).toAlgebra

noncomputable instance CA.instModule : Module (CA A hAV) ((Fin l → k[X]) ⧸ V) :=
  Module.compHom _ (CA.toEnd A hAV)

theorem CA.smul_def (a : CA A hAV) (q : (Fin l → k[X]) ⧸ V) : a • q = CA.toEnd A hAV a q := rfl

theorem CA.algebraMap_toEnd (g : k[X]) (q : (Fin l → k[X]) ⧸ V) :
    CA.toEnd A hAV (algebraMap k[X] (CA A hAV) g) q = g • q := by
  change (algebraMap k[X] (Module.End k[X] ((Fin l → k[X]) ⧸ V)) g) q = g • q
  rw [Module.algebraMap_end_apply]

instance CA.instIsScalarTower : IsScalarTower k[X] (CA A hAV) ((Fin l → k[X]) ⧸ V) := by
  refine ⟨fun g a q => ?_⟩
  rw [Algebra.smul_def, CA.smul_def, CA.smul_def, map_mul, Module.End.mul_apply,
    CA.algebraMap_toEnd]

variable (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)

include hsat in
theorem CA.finite : Module.Finite k[X] (CA A hAV) := by
  haveI := finite_opAlg hsat A hAV
  let e : opAlg A hAV →ₗ[k[X]] CA A hAV :=
    { toFun := toCA A hAV
      map_add' := fun _ _ => rfl
      map_smul' := fun g a => by
        change toCA A hAV (g • a) = algebraMap k[X] (CA A hAV) g * toCA A hAV a
        rw [Algebra.smul_def]; rfl }
  exact Module.Finite.of_surjective e (fun a => ⟨a, rfl⟩)

include hsat in
/-- A minimal prime of `𝒜` is the annihilator of a nonzero element of `𝓜`. -/
theorem CA.exists_annihilator_eq (𝔭 : Ideal (CA A hAV)) (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV)) :
    ∃ q : (Fin l → k[X]) ⧸ V, q ≠ 0 ∧ ∀ a : CA A hAV, a ∈ 𝔭 ↔ a • q = 0 := by
  haveI := CA.finite A hAV hsat
  haveI : Algebra.FiniteType k[X] (CA A hAV) := inferInstance
  haveI : IsNoetherianRing (CA A hAV) := Algebra.FiniteType.isNoetherianRing k[X] (CA A hAV)
  haveI : Module.Finite k[X] ((Fin l → k[X]) ⧸ V) := inferInstance
  haveI : Module.Finite (CA A hAV) ((Fin l → k[X]) ⧸ V) :=
    Module.Finite.of_restrictScalars_finite k[X] _ _
  have hfaith : Module.annihilator (CA A hAV) ((Fin l → k[X]) ⧸ V) = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Module.mem_annihilator] at ha
    rw [Submodule.mem_bot]
    have h0 : CA.toEnd A hAV a = 0 := LinearMap.ext fun q => ha q
    exact Subtype.ext h0
  have hmin : 𝔭 ∈ (Module.annihilator (CA A hAV) ((Fin l → k[X]) ⧸ V)).minimalPrimes := by
    rw [hfaith]; exact h𝔭
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    (CA A hAV) ((Fin l → k[X]) ⧸ V) hmin
  obtain ⟨q, hq⟩ := (isAssociatedPrime_iff.mp hass).2
  have hiff : ∀ a : CA A hAV, a ∈ 𝔭 ↔ a • q = 0 := by
    intro a
    rw [hq, Submodule.mem_colon_singleton, Submodule.mem_bot]
  refine ⟨q, fun h0 => ?_, hiff⟩
  have hp := (isAssociatedPrime_iff.mp hass).1
  apply hp.ne_top
  rw [eq_top_iff]
  intro a _
  rw [hiff, h0, smul_zero]

include hsat in
/-- A minimal prime meets `k[z]` only in `0`. -/
theorem CA.algebraMap_mem_minimal_iff (𝔭 : Ideal (CA A hAV)) (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV))
    (g : k[X]) : algebraMap k[X] (CA A hAV) g ∈ 𝔭 ↔ g = 0 := by
  obtain ⟨q, hq0, hq⟩ := CA.exists_annihilator_eq A hAV hsat 𝔭 h𝔭
  constructor
  · intro hg
    have h1 := (hq _).mp hg
    have h2 : g • q = 0 := by
      rw [← h1, CA.smul_def, CA.algebraMap_toEnd]
    haveI := isTorsionFree_quot hsat
    exact (smul_eq_zero.mp h2).resolve_right hq0
  · rintro rfl
    rw [map_zero]; exact 𝔭.zero_mem

end Castelnuovo.LocalAlg
