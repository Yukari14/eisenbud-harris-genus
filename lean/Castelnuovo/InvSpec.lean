import Castelnuovo.GenericPencil

/-!
# Specialization of finitely many algebraic elements to a `k`-point

Let `R = k[X_σ]`, `K₀ = Frac R`, `Ω = K₀^alg`. Given finitely many elements `X, Z ⊆ Ω`
(the elements of `Z` nonzero) and a nonzero `q ∈ R`, we find `t ∈ k^σ` with `q(t) ≠ 0` such
that for every algebraically closed `k'` there is a `k`-subalgebra `B ⊆ Ω` containing `R`,
`X`, `Z`, and a `k`-algebra map `ψ : B → k'` extending `p ↦ p(t)` on `R` and nonzero on `Z`.

Proof: clear denominators (`exists_integral_multiple`), localize `R` at a common multiple `h`,
use going-up for the integral extension `R_h ⊆ R_h[X, Z, Z⁻¹]` over the maximal ideal
`ker (ev_t)`, and embed the residue field (algebraic over `k`) into `k'`.
-/

namespace Castelnuovo.Inverse

open Castelnuovo.GenericPencil Polynomial

theorem exists_spec {k : Type} [Field k] [CharZero k] {σ : Type} [Fintype σ]
    (X Z : Finset (AlgebraicClosure (K0 σ k))) (hZ : ∀ z ∈ Z, z ≠ 0)
    {q : MvPolynomial σ k} (hq : q ≠ 0) :
    ∃ t : σ → k, MvPolynomial.eval t q ≠ 0 ∧
      ∀ (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
        ∃ (B : Subalgebra k (AlgebraicClosure (K0 σ k))) (ψ : B →ₐ[k] k'),
          (∀ p : MvPolynomial σ k,
            ∃ hp : algebraMap (K0 σ k) (AlgebraicClosure (K0 σ k))
                (algebraMap (MvPolynomial σ k) (K0 σ k) p) ∈ B,
              ψ ⟨_, hp⟩ = algebraMap k k' (MvPolynomial.eval t p)) ∧
          (∀ x ∈ X, x ∈ B) ∧ (∀ z ∈ Z, ∃ hz : z ∈ B, ψ ⟨z, hz⟩ ≠ 0) := by
  classical
  -- Step 1: clearing denominators.
  have hc : ∀ x : AlgebraicClosure (K0 σ k), ∃ c : MvPolynomial σ k,
      c ≠ 0 ∧ IsIntegral (MvPolynomial σ k) (c • x) := fun x => by
    have hx : IsAlgebraic (MvPolynomial σ k) x :=
      (IsFractionRing.isAlgebraic_iff (MvPolynomial σ k) (K0 σ k)
        (AlgebraicClosure (K0 σ k))).2 (Algebra.IsAlgebraic.isAlgebraic x)
    exact hx.exists_integral_multiple
  choose c hc0 hci using hc
  obtain ⟨h, hh, hqh, hXh, hZh⟩ : ∃ h : MvPolynomial σ k, h ≠ 0 ∧ q ∣ h ∧
      (∀ x ∈ X, c x ∣ h) ∧ (∀ z ∈ Z, c z ∣ h ∧ c z⁻¹ ∣ h) := by
    refine ⟨q * ((∏ x ∈ X, c x) * ∏ z ∈ Z, (c z * c z⁻¹)), ?_, dvd_mul_right _ _, ?_, ?_⟩
    · refine mul_ne_zero hq (mul_ne_zero ?_ ?_)
      · exact Finset.prod_ne_zero_iff.2 fun x _ => hc0 x
      · exact Finset.prod_ne_zero_iff.2 fun z _ => mul_ne_zero (hc0 z) (hc0 z⁻¹)
    · intro x hx
      exact ((Finset.dvd_prod_of_mem c hx).mul_right _).mul_left _
    · intro z hz
      have hd := (Finset.dvd_prod_of_mem (fun z => c z * c z⁻¹) hz).mul_left
        (∏ x ∈ X, c x) |>.mul_left q
      exact ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩
  obtain ⟨t, ht⟩ := Castelnuovo.Sym.exists_eval_ne_zero hh
  refine ⟨t, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := hqh
    rw [map_mul] at ht
    exact left_ne_zero_of_mul ht
  intro k' _ _ _
  -- Step 2: the localization `R_h`, its map to `Ω` and the evaluation at `t`.
  have hι : Function.Injective (fun p : MvPolynomial σ k =>
      algebraMap (K0 σ k) (AlgebraicClosure (K0 σ k)) (algebraMap (MvPolynomial σ k) (K0 σ k) p)) :=
    (algebraMap (K0 σ k) (AlgebraicClosure (K0 σ k))).injective.comp
      (IsFractionRing.injective (MvPolynomial σ k) (K0 σ k))
  have hRΩ : ∀ p : MvPolynomial σ k, algebraMap (MvPolynomial σ k) (AlgebraicClosure (K0 σ k)) p =
      algebraMap (K0 σ k) (AlgebraicClosure (K0 σ k)) (algebraMap (MvPolynomial σ k) (K0 σ k) p) :=
    fun p => IsScalarTower.algebraMap_apply (MvPolynomial σ k) (K0 σ k) _ p
  obtain ⟨ιh, hιh⟩ : ∃ f : Localization.Away h →+* AlgebraicClosure (K0 σ k),
      ∀ p, f (algebraMap (MvPolynomial σ k) (Localization.Away h) p) =
        algebraMap (MvPolynomial σ k) (AlgebraicClosure (K0 σ k)) p := by
    have hu : IsUnit (algebraMap (MvPolynomial σ k) (AlgebraicClosure (K0 σ k)) h) := by
      refine Ne.isUnit ?_
      rw [hRΩ]
      exact fun e => hh (hι (e.trans (by simp)))
    exact ⟨IsLocalization.Away.lift h hu, IsLocalization.Away.lift_eq h hu⟩
  obtain ⟨ev, hev⟩ : ∃ f : Localization.Away h →+* k,
      ∀ p, f (algebraMap (MvPolynomial σ k) (Localization.Away h) p) = MvPolynomial.eval t p :=
    ⟨IsLocalization.Away.lift h (g := MvPolynomial.eval t) (Ne.isUnit ht),
      IsLocalization.Away.lift_eq h _⟩
  have hιh_inj : ∀ a : Localization.Away h, ιh a = 0 → a = 0 := by
    intro a ha
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) a
    have e := congrArg ιh (IsLocalization.mk'_spec (Localization.Away h) p s)
    rw [map_mul, ha, zero_mul, hιh, hRΩ] at e
    have hp : p = 0 := hι (by beta_reduce; rw [← e]; simp)
    change IsLocalization.mk' (Localization.Away h) p s = 0
    rw [hp, IsLocalization.mk'_zero]
  letI : Algebra (Localization.Away h) (AlgebraicClosure (K0 σ k)) := ιh.toAlgebra
  haveI : IsScalarTower (MvPolynomial σ k) (Localization.Away h) (AlgebraicClosure (K0 σ k)) :=
    IsScalarTower.of_algebraMap_eq fun p => (hιh p).symm
  -- Step 3: the integral extension `B₁ = R_h[x : c x ∣ h]`.
  have hint : ∀ x : AlgebraicClosure (K0 σ k), c x ∣ h → IsIntegral (Localization.Away h) x := by
    intro x hx
    have hu : IsUnit (algebraMap (MvPolynomial σ k) (Localization.Away h) (c x)) :=
      IsLocalization.Away.isUnit_of_dvd h hx
    have key := ((hci x).tower_top (A := Localization.Away h)).mul
      (isIntegral_algebraMap (x := (↑hu.unit⁻¹ : Localization.Away h)))
    have e : c x • x * algebraMap (Localization.Away h) (AlgebraicClosure (K0 σ k))
        (↑hu.unit⁻¹ : Localization.Away h) = x := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial σ k)
        (Localization.Away h) (AlgebraicClosure (K0 σ k)), mul_comm (algebraMap _ _ _) x,
        mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
    rwa [e] at key
  obtain ⟨B₁, hGB, hB₁int⟩ : ∃ B₁ : Subalgebra (Localization.Away h) (AlgebraicClosure (K0 σ k)),
      (∀ x, c x ∣ h → x ∈ B₁) ∧ Algebra.IsIntegral (Localization.Away h) B₁ :=
    ⟨Algebra.adjoin _ {x | c x ∣ h}, fun x hx => Algebra.subset_adjoin hx,
      Algebra.IsIntegral.adjoin fun x hx => hint x hx⟩
  -- Step 4: going up over the maximal ideal `ker ev`.
  have hsurj : Function.Surjective ev := fun a =>
    ⟨algebraMap (MvPolynomial σ k) (Localization.Away h) (MvPolynomial.C a), by
      rw [hev, MvPolynomial.eval_C]⟩
  haveI hm : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
  have hker : RingHom.ker (algebraMap (Localization.Away h) B₁) ≤ RingHom.ker ev := by
    intro a ha
    rw [RingHom.mem_ker] at ha
    have : ιh a = 0 := congrArg Subtype.val ha
    rw [hιh_inj a this]
    exact zero_mem _
  obtain ⟨Q, hQmax, hQ⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := B₁) (RingHom.ker ev) hker
  letI : Field (B₁ ⧸ Q) := Ideal.Quotient.field Q
  letI : Algebra k (B₁ ⧸ Q) := ((Ideal.Quotient.mk Q).comp ((algebraMap (Localization.Away h) B₁).comp
    ((algebraMap (MvPolynomial σ k) (Localization.Away h)).comp MvPolynomial.C))).toAlgebra
  have hkey : ∀ a : Localization.Away h,
      algebraMap k (B₁ ⧸ Q) (ev a) = Ideal.Quotient.mk Q (algebraMap (Localization.Away h) B₁ a) := by
    intro a
    change Ideal.Quotient.mk Q (algebraMap (Localization.Away h) B₁
      (algebraMap (MvPolynomial σ k) (Localization.Away h) (MvPolynomial.C (ev a)))) = _
    rw [Ideal.Quotient.eq, ← map_sub]
    have hmem : algebraMap (MvPolynomial σ k) (Localization.Away h) (MvPolynomial.C (ev a)) - a ∈
        Q.under (Localization.Away h) := by
      rw [hQ, RingHom.mem_ker, map_sub, hev, MvPolynomial.eval_C, sub_self]
    exact hmem
  haveI : Algebra.IsIntegral k (B₁ ⧸ Q) := by
    constructor
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpm, hpb⟩ := Algebra.IsIntegral.isIntegral (R := Localization.Away h) b
    refine ⟨p.map ev, hpm.map ev, ?_⟩
    rw [eval₂_map]
    have hcomp : (algebraMap k (B₁ ⧸ Q)).comp ev =
        (Ideal.Quotient.mk Q).comp (algebraMap (Localization.Away h) B₁) :=
      RingHom.ext hkey
    rw [hcomp, ← hom_eval₂, hpb, map_zero]
  -- Step 5: embed the residue field into `k'`.
  haveI : Module.IsTorsionFree k (B₁ ⧸ Q) := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree k k' := DivisionSemiring.to_moduleIsTorsionFree
  let ψF : (B₁ ⧸ Q) →ₐ[k] k' := IsAlgClosed.lift
  let ψ₀ : B₁ →+* k' := ψF.toRingHom.comp (Ideal.Quotient.mk Q)
  have hψ₀ : ∀ a : Localization.Away h,
      ψ₀ (algebraMap (Localization.Away h) B₁ a) = algebraMap k k' (ev a) := by
    intro a
    change ψF (Ideal.Quotient.mk Q (algebraMap (Localization.Away h) B₁ a)) = _
    rw [← hkey, AlgHom.commutes]
  have hcongr : ∀ (a b : AlgebraicClosure (K0 σ k)) (ha : a ∈ B₁) (hb : b ∈ B₁), a = b →
      ψ₀ ⟨a, ha⟩ = ψ₀ ⟨b, hb⟩ := by
    rintro a b ha hb rfl
    rfl
  have hR : ∀ p : MvPolynomial σ k,
      ∃ hp : algebraMap (MvPolynomial σ k) (AlgebraicClosure (K0 σ k)) p ∈ B₁,
        ψ₀ ⟨_, hp⟩ = algebraMap k k' (MvPolynomial.eval t p) := by
    intro p
    have hp : algebraMap (MvPolynomial σ k) (AlgebraicClosure (K0 σ k)) p ∈ B₁ := by
      rw [← hιh p]
      exact B₁.algebraMap_mem _
    refine ⟨hp, ?_⟩
    have e : (⟨_, hp⟩ : B₁) =
        algebraMap (Localization.Away h) B₁ (algebraMap (MvPolynomial σ k) (Localization.Away h) p) :=
      Subtype.ext (hιh p).symm
    rw [e, hψ₀, hev]
  let B : Subalgebra k (AlgebraicClosure (K0 σ k)) :=
    { B₁.toSubsemiring with
      algebraMap_mem' := fun a => by
        have e : algebraMap k (AlgebraicClosure (K0 σ k)) a =
            algebraMap (MvPolynomial σ k) (AlgebraicClosure (K0 σ k)) (MvPolynomial.C a) := by
          rw [← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (AlgebraicClosure (K0 σ k))]
        change _ ∈ B₁
        rw [e]
        exact (hR _).1 }
  let ψ : B →ₐ[k] k' :=
    { toFun := fun x => ψ₀ ⟨x.val, x.property⟩
      map_one' := ψ₀.map_one
      map_mul' := fun x y => ψ₀.map_mul ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      map_zero' := ψ₀.map_zero
      map_add' := fun x y => ψ₀.map_add ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      commutes' := fun a => by
        obtain ⟨hp, e⟩ := hR (MvPolynomial.C a)
        refine (hcongr _ _ _ hp ?_).trans (e.trans ?_)
        · rw [← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (AlgebraicClosure (K0 σ k))]
          rfl
        · rw [MvPolynomial.eval_C] }
  refine ⟨B, ψ, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨hp, e⟩ := hR p
    have hp' : algebraMap (K0 σ k) (AlgebraicClosure (K0 σ k))
        (algebraMap (MvPolynomial σ k) (K0 σ k) p) ∈ B := by
      change _ ∈ B₁
      rw [← hRΩ]
      exact hp
    exact ⟨hp', (hcongr _ _ _ hp (hRΩ p).symm).trans e⟩
  · intro x hx
    exact hGB x (hXh x hx)
  · intro z hz
    refine ⟨hGB z (hZh z hz).1, fun H => ?_⟩
    have hz' : z⁻¹ ∈ B₁ := hGB _ (hZh z hz).2
    have e1 : (⟨z, hGB z (hZh z hz).1⟩ * ⟨z⁻¹, hz'⟩ : B₁) = 1 :=
      Subtype.ext (mul_inv_cancel₀ (hZ z hz))
    have e2 := congrArg ψ₀ e1
    change ψ₀ ⟨z, _⟩ = 0 at H
    rw [map_mul, H, zero_mul, map_one] at e2
    exact zero_ne_one e2

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.exists_spec
