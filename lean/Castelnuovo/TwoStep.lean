import Mathlib

/-!
# The two-step dimension argument (proof of Lemma `twostep`)

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Section 5, proof of
Lemma `twostep`.

Let `A` be a field, finite-dimensional over a subfield `K` (in the paper the degree `d'` field
of a point). If a subspace `X` minimizes `dim UX / dim X` among its own subspaces, then

  `dim U²X · dim X ≤ (dim UX)²`,

i.e. `dim U²X ≤ ρ² dim X` with `ρ = dim UX / dim X`. This is a Plünnecke–Petridis type
inequality for products of subspaces.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open Submodule Module

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [FiniteDimensional K A]

/-- `u₁ Y + ⋯ + u_k Y` for a list `[u₁, …, u_k]`. -/
def sumMul (Y : Submodule K A) : List A → Submodule K A
  | [] => ⊥
  | u :: us => sumMul Y us ⊔ Y.map (LinearMap.mulLeft K u)

theorem finrank_map_mulLeft {u : A} (hu : u ≠ 0) (p : Submodule K A) :
    finrank K (p.map (LinearMap.mulLeft K u)) = finrank K p := by
  have hinj : Function.Injective (LinearMap.mulLeft K u) := fun a b h => by
    simpa [LinearMap.mulLeft_apply, hu] using h
  exact (Submodule.equivMapOfInjective _ hinj p).finrank_eq.symm

/-- Multiplying a member of `u₁X + ⋯ + u_kX` by `v ∈ U` lands in `u₁(UX) + ⋯ + u_k(UX)`. -/
theorem mul_mem_sumMul {U X : Submodule K A} {v : A} (hv : v ∈ U) :
    ∀ (us : List A) {w : A}, w ∈ sumMul X us → v * w ∈ sumMul (U * X) us
  | [], w, hw => by
    simp only [sumMul, Submodule.mem_bot] at hw ⊢
    rw [hw, mul_zero]
  | u :: us, w, hw => by
    simp only [sumMul] at hw ⊢
    obtain ⟨w₁, hw₁, w₂, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    refine Submodule.mem_sup.2 ⟨v * w₁, mul_mem_sumMul hv us hw₁, u * (v * x), ⟨v * x,
      mul_mem_mul hv hx, rfl⟩, ?_⟩
    simp only [LinearMap.mulLeft_apply]
    ring

/-- `span {u₁, …, u_k} · Y = u₁Y + ⋯ + u_kY`. -/
theorem sumMul_eq (Y : Submodule K A) :
    ∀ us : List A, sumMul Y us = span K {a | a ∈ us} * Y
  | [] => by simp [sumMul]
  | u :: us => by
    have hset : {a | a ∈ u :: us} = {u} ∪ {a | a ∈ us} := by
      ext a; simp
    rw [sumMul, sumMul_eq Y us, hset, Submodule.span_union, Submodule.sup_mul,
      sup_comm ((K ∙ u) * Y)]
    congr 1
    ext y
    rw [Submodule.mem_span_singleton_mul, Submodule.mem_map]
    simp [LinearMap.mulLeft_apply]

/-- The inductive estimate. -/
theorem two_step_aux {U X : Submodule K A}
    (hmin : ∀ X' ≤ X, finrank K (U * X) * finrank K X' ≤ finrank K (U * X') * finrank K X) :
    ∀ us : List A, (∀ u ∈ us, u ≠ 0) →
      finrank K (sumMul (U * X) us) * finrank K X ≤ finrank K (U * X) * finrank K (sumMul X us)
  | [], _ => by
    show finrank K ↥(⊥ : Submodule K A) * _ ≤ _ * finrank K ↥(⊥ : Submodule K A)
    rw [finrank_bot]; simp
  | u :: us, hus => by
    show finrank K ↥(sumMul (U * X) us ⊔ (U * X).map (LinearMap.mulLeft K u) : Submodule K A) *
        finrank K X ≤
      finrank K (U * X) * finrank K ↥(sumMul X us ⊔ X.map (LinearMap.mulLeft K u) : Submodule K A)
    have hu : u ≠ 0 := hus u List.mem_cons_self
    have ih := two_step_aux hmin us fun w hw => hus w (List.mem_cons_of_mem u hw)
    set V := sumMul X us
    set V' := sumMul (U * X) us
    set f := LinearMap.mulLeft K u
    set Xu := X ⊓ V.comap f
    -- the new summand meets the old ones in `u · Xu`
    have hinter : V ⊓ X.map f = Xu.map f := by
      rw [inf_comm, Submodule.map_inf_eq_map_inf_comap]
    have hN := Submodule.finrank_sup_add_finrank_inf_eq V (X.map f)
    rw [hinter, finrank_map_mulLeft hu, finrank_map_mulLeft hu] at hN
    -- `u · (U Xu)` lies in both `V'` and `u · (UX)`
    have hsub : (U * Xu).map f ≤ V' ⊓ (U * X).map f := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, ⟨y, (mul_le_mul' le_rfl (inf_le_left : Xu ≤ X) : U * Xu ≤ U * X) hy, rfl⟩⟩
      refine Submodule.mul_induction_on (C := fun y => f y ∈ V') hy ?_ ?_
      · intro v hv x hx
        have : f (v * x) = v * (u * x) := by
          simp only [f, LinearMap.mulLeft_apply]; ring
        rw [this]
        exact mul_mem_sumMul hv us hx.2
      · intro y z hy hz
        rw [map_add]
        exact add_mem hy hz
    have hN' := Submodule.finrank_sup_add_finrank_inf_eq V' ((U * X).map f)
    have hle := Submodule.finrank_mono hsub
    rw [finrank_map_mulLeft hu] at hN' hle
    have hm := hmin Xu inf_le_left
    -- arithmetic
    set a := finrank K X
    set b := finrank K (U * X)
    set N := finrank K ↥(V ⊔ X.map f : Submodule K A)
    set N' := finrank K ↥(V' ⊔ (U * X).map f : Submodule K A)
    have h1 : (N' + finrank K (U * Xu)) * a ≤ (finrank K V' + b) * a :=
      Nat.mul_le_mul_right a (by omega)
    have h2 : b * (N + finrank K Xu) = b * (finrank K V + a) := by rw [hN]
    nlinarith [h1, h2, ih, hm]

/-- **Two-step dimension argument.** If `X` minimizes `dim UX / dim X` among its subspaces,
then `dim U²X · dim X ≤ (dim UX)²`. -/
theorem two_step (U X : Submodule K A)
    (hmin : ∀ X' ≤ X, finrank K (U * X) * finrank K X' ≤ finrank K (U * X') * finrank K X) :
    finrank K (U * (U * X)) * finrank K X ≤ finrank K (U * X) ^ 2 := by
  set b := Module.finBasis K U
  set us : List A := List.ofFn fun i => (b i : A)
  have hus : ∀ u ∈ us, u ≠ 0 := by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    exact fun h => b.ne_zero i (Subtype.ext h)
  have hspan : span K {a | a ∈ us} = U := by
    have hset : {a | a ∈ us} = U.subtype '' Set.range b := by
      ext a
      simp [us, List.mem_ofFn, Set.mem_range]
    rw [hset, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have h := two_step_aux hmin us hus
  rw [sumMul_eq, sumMul_eq, hspan] at h
  rw [sq]
  exact h

end Castelnuovo
