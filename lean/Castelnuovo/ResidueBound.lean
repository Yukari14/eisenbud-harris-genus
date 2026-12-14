import Mathlib

/-!
# Section 3: `b ≤ D`

Source: `linear_ranges.tex`, Section 3: "Each such field occurs as a composition factor of
`𝓜 ⊗ k(z)` because the action is faithful. In particular `b ≤ D`."

Field form. Over a field `L` (here `k(z)`), a commutative finite-dimensional `L`-algebra `A`
acting faithfully on a finite-dimensional `L`-space `M`: every residue field `A / 𝔪` has
`L`-dimension at most `dim_L M`.

Proof: `A` is artinian, so every prime is minimal over `0 = ann M`; minimal primes of the
annihilator of a finite module are associated primes; so `𝔪 = ann(x)` for some `x ∈ M`, and
`a ↦ a x` embeds `A / 𝔪` into `M`.
-/

namespace Castelnuovo.ResidueBound

open Module

theorem finrank_quotient_le {L A M : Type*} [Field L] [CommRing A] [Algebra L A]
    [FiniteDimensional L A] [AddCommGroup M] [Module L M] [Module A M] [IsScalarTower L A M]
    [FiniteDimensional L M] (hfaith : Module.annihilator A M = ⊥) (m : Ideal A)
    [hm : m.IsPrime] : finrank L (A ⧸ m) ≤ finrank L M := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite L A
  haveI : Module.Finite A M := Module.Finite.of_restrictScalars_finite L A M
  -- `m` is a minimal prime of `ann M = ⊥`
  have hmin : m ∈ (Module.annihilator A M).minimalPrimes := by
    rw [hfaith]
    refine ⟨⟨hm, bot_le⟩, fun q ⟨hq, _⟩ hqm => ?_⟩
    have hqmax : q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q
    exact (hqmax.eq_of_le hm.ne_top hqm).symm.le
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A M hmin
  obtain ⟨x, hx⟩ := (isAssociatedPrime_iff.mp hass).2
  -- `A / m ↪ M`, `a ↦ a x`
  have hker : m ≤ LinearMap.ker (LinearMap.toSpanSingleton A M x) := by
    intro a ha
    rw [hx] at ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    simpa [Submodule.mem_colon_singleton] using ha
  let φ : (A ⧸ m) →ₗ[A] M := m.liftQ (LinearMap.toSpanSingleton A M x) hker
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff]
    intro y hy
    obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hx]
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha'
    simpa [Submodule.mem_colon_singleton] using ha'
  exact LinearMap.finrank_le_finrank_of_injective (f := φ.restrictScalars L) hinj

end Castelnuovo.ResidueBound
