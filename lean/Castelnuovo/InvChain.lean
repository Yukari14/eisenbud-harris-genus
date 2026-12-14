import Mathlib

/-!
# The quadratic inverse theorem: good chains

Source: `eh_large_ranges.tex`, §4, Lemma `lem:flag` (rank flag) and §`ss:batches`.

A *good chain* from `S` to `W` is a sequence `y₁, …, yₙ ∈ W` with `S + ⟨y₁, …, yₙ⟩ = W` such
that every `yᵢ` has a nonzero denominator `fᵢ ∈ S` with `fᵢ yᵢ ∈ S · (S + ⟨y_j : j < i⟩)`.
The rank flag produces one over an algebraic closure (`GoodChainBar`, stated in the tensor
model `k' ⊗_k F`); the batches consume it.
-/

namespace Castelnuovo.Inverse

open Module
open scoped TensorProduct

section General

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A good chain from `S` to `W`. -/
def GoodChain (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A]
    (S W : Submodule K A) : Prop :=
  ∃ (n : ℕ) (y : Fin n → A), (∀ i, y i ∈ W) ∧ S ⊔ Submodule.span K (Set.range y) = W ∧
    ∀ i, ∃ f ∈ S, f ≠ 0 ∧ f * y i ∈ S * (S ⊔ Submodule.span K (y '' Set.Iio i))

/-- Good chains are transported by injective algebra maps. -/
theorem GoodChain.map {A' : Type*} [CommRing A'] [Algebra K A'] {S W : Submodule K A}
    (h : GoodChain K S W) (φ : A →ₐ[K] A') (hφ : Function.Injective φ) :
    GoodChain K (S.map φ.toLinearMap) (W.map φ.toLinearMap) := by
  obtain ⟨n, y, hyW, hspan, hf⟩ := h
  refine ⟨n, fun i => φ (y i), fun i => Submodule.mem_map_of_mem (hyW i), ?_, fun i => ?_⟩
  · rw [← hspan, Submodule.map_sup, Submodule.map_span, ← Set.range_comp]
    rfl
  · obtain ⟨f, hfS, hf0, hfy⟩ := hf i
    refine ⟨φ f, Submodule.mem_map_of_mem hfS, fun h0 => hf0 (hφ (by rw [h0, map_zero])), ?_⟩
    have h1 := Submodule.mem_map_of_mem (f := φ.toLinearMap) hfy
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_span, ← Set.image_comp] at h1
    simpa [map_mul] using h1

/-- Multiplying a good chain by a unit. -/
theorem GoodChain.map_mulLeft {S W : Submodule K A} (h : GoodChain K S W) (u : Aˣ) :
    GoodChain K (S.map (LinearMap.mulLeft K (u : A))) (W.map (LinearMap.mulLeft K (u : A))) := by
  obtain ⟨n, y, hyW, hspan, hf⟩ := h
  have hinj : Function.Injective (LinearMap.mulLeft K (u : A)) := fun x x' hxx' => by
    simpa using congrArg (fun z => (↑u⁻¹ : A) * z) hxx'
  have hmapmul : ∀ X Y : Submodule K A, X.map (LinearMap.mulLeft K (u : A)) *
      Y.map (LinearMap.mulLeft K (u : A)) =
      (X * Y).map (LinearMap.mulLeft K ((u : A) * u)) := by
    intro X Y
    apply le_antisymm
    · rw [Submodule.mul_le]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      refine ⟨x * z, Submodule.mul_mem_mul hx hz, ?_⟩
      simp only [LinearMap.mulLeft_apply]; ring
    · rintro _ ⟨w, hw, rfl⟩
      refine Submodule.mul_induction_on hw (fun x hx z hz => ?_) (fun w w' hw hw' => ?_)
      · have : LinearMap.mulLeft K ((u : A) * u) (x * z) = ((u : A) * x) * ((u : A) * z) := by
          simp only [LinearMap.mulLeft_apply]; ring
        rw [this]
        exact Submodule.mul_mem_mul ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
      · rw [map_add]; exact add_mem hw hw'
  refine ⟨n, fun i => (u : A) * y i, fun i => ⟨y i, hyW i, rfl⟩, ?_, fun i => ?_⟩
  · rw [← hspan, Submodule.map_sup, Submodule.map_span, ← Set.range_comp]
    rfl
  · obtain ⟨f, hfS, hf0, hfy⟩ := hf i
    refine ⟨(u : A) * f, ⟨f, hfS, rfl⟩, fun h0 => hf0 (hinj (by simpa using h0)), ?_⟩
    have e1 : (u : A) * f * ((u : A) * y i) = LinearMap.mulLeft K ((u : A) * u) (f * y i) := by
      simp only [LinearMap.mulLeft_apply]; ring
    have e2 : Submodule.span K ((fun j => (u : A) * y j) '' Set.Iio i) =
        (Submodule.span K (y '' Set.Iio i)).map (LinearMap.mulLeft K (u : A)) := by
      rw [Submodule.map_span, ← Set.image_comp]; rfl
    rw [e1, e2, ← Submodule.map_sup, hmapmul]
    exact Submodule.mem_map_of_mem hfy

end General

section Bar

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The image `k' ⊗ X` of a `k`-subspace `X ≤ F` in `k' ⊗_k F`. -/
noncomputable def bc (k' : Type) [Field k'] [Algebra k k'] (X : Submodule k F) :
    Submodule k' (k' ⊗[k] F) :=
  Submodule.span k' ((Algebra.TensorProduct.includeRight : F →ₐ[k] k' ⊗[k] F) '' (X : Set F))

/-- A good chain from `k' ⊗ S` to `k' ⊗ W` over every algebraically closed algebraic `k'/k`. -/
def GoodChainBar (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    (S W : Submodule k F) : Prop :=
  ∀ (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'] [Algebra.IsIntegral k k'],
    GoodChain k' (bc k' S) (bc k' W)

end Bar

end Castelnuovo.Inverse
