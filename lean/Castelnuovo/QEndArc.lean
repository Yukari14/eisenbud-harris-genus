import Castelnuovo.QEndJet
import Castelnuovo.QTanTangent

/-!
# Theorem Q, end of §8: second-order arcs

For `ξ` with `value2 ξ = 0` on `I₂ ∩ singAt p` (the conclusion of `SecondOrder`) there is `η` with
`value2 ξ + deriv η p = 0` on `I₂` (`exists_eta`). No further input is needed: a quadric `Q ∈ I₂`
on which every `deriv η p` vanishes is, after splitting `W = L·1 ⊕ W(-p)`,
`Q = 1 ⊗ y - y ⊗ 1 + R` with `R ∈ I₂ ∩ singAt p`, and `value2 ξ Q = value2 ξ R`.

With `η`, `s ↦ s(p) + ε ξ_p(s) + ε² η_p(s)` is an arc into `L[ε]/(ε³)` killing `I₂` (`gj2_arc_I2`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Castelnuovo.Q.End

open Module TensorProduct Polynomial Castelnuovo.Q.Six

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

section Eta

variable (W : Submodule L (Γ → L)) (hW : (1 : Γ → L) ∈ W) (p : Γ)

/-- `a ⊗ b ↦ a(p) b + b(p) a`, so that `deriv η p = η ∘ fmap`. -/
noncomputable def fmap : W ⊗[L] W →ₗ[L] W :=
  TensorProduct.lift ((LinearMap.lsmul L W).compl₁₂ (ev W p) LinearMap.id +
    ((LinearMap.lsmul L W).compl₁₂ (ev W p) LinearMap.id).flip)

theorem fmap_tmul (a b : W) :
    fmap W p (a ⊗ₜ b) = (a : Γ → L) p • b + (b : Γ → L) p • a := by
  simp [fmap, ev]

theorem deriv_eq (η : Module.Dual L W) (Q : W ⊗[L] W) : deriv W η p Q = η (fmap W p Q) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [deriv, fmap_tmul, ev]; ring
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- `Q ↦` its part in `W(-p) ⊗ W(-p)`. -/
noncomputable def Rmap : W ⊗[L] W →ₗ[L] W ⊗[L] W :=
  TensorProduct.map (vanIncl W p ∘ₗ proj0 W hW p) (vanIncl W p ∘ₗ proj0 W hW p)

theorem vanIncl_proj0 (a : W) :
    vanIncl W p (proj0 W hW p a) = a - (a : Γ → L) p • (⟨1, hW⟩ : W) := rfl

theorem Rmap_mem (Q : W ⊗[L] W) : Rmap W hW p Q ∈ singAt W p := by
  rw [Rmap, TensorProduct.map_comp]
  exact ⟨_, rfl⟩

theorem value2_Rmap (ξ : Module.Dual L W) (Q : W ⊗[L] W) :
    value2 W ξ Q = value2 W ξ (Rmap W hW p Q) + ξ ⟨1, hW⟩ * ξ (fmap W p Q) -
      ξ ⟨1, hW⟩ ^ 2 * mulMap W Q p := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hv : ∀ a b : W, value2 W ξ (a ⊗ₜ b) = ξ a * ξ b := fun a b => by simp [value2]
    rw [Rmap, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply, vanIncl_proj0,
      vanIncl_proj0, hv, hv, fmap_tmul, mulMap_tmul']
    simp only [map_sub, map_smul, map_add, smul_eq_mul, Pi.mul_apply]
    ring
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply] at hx hy ⊢
    rw [hx, hy]; ring

theorem mulMap_Rmap (Q : W ⊗[L] W) :
    mulMap W (Rmap W hW p Q) = mulMap W Q - (fmap W p Q : Γ → L) + mulMap W Q p • 1 := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [Rmap, TensorProduct.map_tmul, LinearMap.comp_apply, vanIncl_proj0, fmap_tmul,
      mulMap_tmul']
    funext q
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add, Pi.mul_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.one_apply, mul_one]
    ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, Submodule.coe_add, Pi.add_apply, add_smul]
    abel

/-- **Second-order coefficients exist** given only the conclusion of `SecondOrder`. -/
theorem exists_eta (hW : (1 : Γ → L) ∈ W) (ξ : Module.Dual L W)
    (h2 : ∀ G ∈ I2 W ⊓ singAt W p, value2 W ξ G = 0) :
    ∃ η : Module.Dual L W, ∀ Q ∈ I2 W, value2 W ξ Q + deriv W η p Q = 0 := by
  let g : I2 W →ₗ[L] W := fmap W p ∘ₗ (I2 W).subtype
  let φ : Module.Dual L (I2 W) := -(value2 W ξ ∘ₗ (I2 W).subtype)
  have hφ : φ ∈ LinearMap.range g.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨Q, hQ⟩ hker
    have hf : fmap W p Q = 0 := hker
    have hm : mulMap W Q = 0 := hQ
    have hR : Rmap W hW p Q ∈ I2 W := by
      show mulMap W (Rmap W hW p Q) = 0
      rw [mulMap_Rmap, hm, hf]; simp
    have := value2_Rmap W hW p ξ Q
    rw [h2 _ ⟨hR, Rmap_mem W hW p Q⟩, hf, hm, map_zero, Pi.zero_apply] at this
    simp only [φ, LinearMap.neg_apply, LinearMap.comp_apply, Submodule.subtype_apply, this]
    simp
  obtain ⟨η, hη⟩ := hφ
  refine ⟨η, fun Q hQ => ?_⟩
  have := LinearMap.congr_fun hη ⟨Q, hQ⟩
  simp only [LinearMap.dualMap_apply, g, φ, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.neg_apply] at this
  rw [deriv_eq, this, add_neg_cancel]

end Eta

section Arc

variable (W : Submodule L (Γ → L)) (ξ η : Γ → Module.Dual L W)

/-- The arc `s ↦ s(p) + ε ξ_p(s) + ε² η_p(s)` into `L[ε]/(ε³)`. -/
noncomputable def arc : W →ₗ[L] (Γ → T3 L) :=
  LinearMap.pi fun p => (Algebra.linearMap L (T3 L)) ∘ₗ ev W p +
    (ξ p).smulRight (ε3 : T3 L) + (η p).smulRight ((ε3 : T3 L) ^ 2)

theorem arc_apply (s : W) (p : Γ) :
    arc W ξ η s p = algebraMap L (T3 L) ((s : Γ → L) p) + algebraMap L (T3 L) (ξ p s) * ε3 +
      algebraMap L (T3 L) (η p s) * ε3 ^ 2 := by
  simp [arc, ev, Algebra.smul_def]

theorem ev3_arc (s : W) (p : Γ) : ev3 (arc W ξ η s p) = (s : Γ → L) p := by
  rw [arc_apply, map_add, map_add, map_mul, map_mul, map_pow, ev3_eps]
  simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem gj2_arc (Q : W ⊗[L] W) (p : Γ) :
    gj2 (arc W ξ η) Q p = algebraMap L (T3 L) (mulMap W Q p) +
      algebraMap L (T3 L) (deriv W (ξ p) p Q) * ε3 +
      algebraMap L (T3 L) (value2 W (ξ p) Q + deriv W (η p) p Q) * ε3 ^ 2 := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hd : ∀ ζ : Module.Dual L W,
        deriv W ζ p (a ⊗ₜ b) = (a : Γ → L) p * ζ b + ζ a * (b : Γ → L) p := fun ζ => by
      simp [deriv, ev]
    have hv : value2 W (ξ p) (a ⊗ₜ b) = ξ p a * ξ p b := by simp [value2]
    rw [gj2_tmul, Pi.mul_apply, arc_apply, arc_apply, mulMap_tmul', hd, hd, hv]
    simp only [map_add, map_mul, Pi.mul_apply]
    linear_combination (algebraMap L (T3 L) (ξ p a) * algebraMap L (T3 L) (η p b) +
      algebraMap L (T3 L) (η p a) * algebraMap L (T3 L) (ξ p b) +
      algebraMap L (T3 L) (η p a) * algebraMap L (T3 L) (η p b) * ε3) * eps3_cube (L := L)
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply] at hx hy ⊢
    rw [hx, hy]; ring

/-- The arc kills `I₂`: order 0 because `Q ∈ I₂`, order 1 because `ξ_p` is tangent, order 2 by the
choice of `η_p`. -/
theorem gj2_arc_I2 (hξ : ∀ p, ξ p ∈ tangent W p)
    (hη : ∀ p, ∀ Q ∈ I2 W, value2 W (ξ p) Q + deriv W (η p) p Q = 0) :
    ∀ Q ∈ I2 W, gj2 (arc W ξ η) Q = 0 := by
  intro Q hQ
  funext p
  have hm : mulMap W Q = 0 := hQ
  rw [gj2_arc, hm, hξ p Q hQ, hη p Q hQ]
  simp

variable (α : W) (hα : ∀ p, (α : Γ → L) p ≠ 0)

include hα in
theorem arc_unit (p : Γ) : IsUnit (arc W ξ η α p) :=
  isUnit_of_ev3 (by rw [ev3_arc]; exact hα p)

/-- `1 / arc(α)`. -/
noncomputable def uinv : Γ → T3 L := fun p => ↑((arc_unit W ξ η α hα p).unit⁻¹)

/-- The jet of `s/α` along the arc. -/
noncomputable def jet : W →ₗ[L] (Γ → T3 L) :=
  LinearMap.mulRight L (uinv W ξ η α hα) ∘ₗ arc W ξ η

theorem jet_apply (s : W) (p : Γ) : jet W ξ η α hα s p = arc W ξ η s p * uinv W ξ η α hα p := rfl

theorem jet_self : jet W ξ η α hα α = 1 := by
  funext p
  rw [jet_apply, uinv, IsUnit.mul_val_inv, Pi.one_apply]

theorem gj2_jet (Q : W ⊗[L] W) :
    gj2 (jet W ξ η α hα) Q = gj2 (arc W ξ η) Q * (uinv W ξ η α hα * uinv W ξ η α hα) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [gj2_tmul, gj2_tmul]
    funext p
    simp only [Pi.mul_apply, jet_apply]
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]

theorem ev3_jet (s : W) (p : Γ) :
    ev3 (jet W ξ η α hα s p) = (s : Γ → L) p / (α : Γ → L) p := by
  have h1 : (α : Γ → L) p * ev3 (uinv W ξ η α hα p) = 1 := by
    rw [← ev3_arc W ξ η α p, ← map_mul, uinv, IsUnit.mul_val_inv, map_one]
  rw [jet_apply, map_mul, ev3_arc, eq_div_iff (hα p), mul_assoc, mul_comm (ev3 _), h1, mul_one]

/-- At `p`, a form `x` vanishing at `p` with `ξ_p(x) ≠ 0` has jet `ε w` with `w` a unit. -/
theorem jet_eps (p : Γ) (x : W) (hx0 : (x : Γ → L) p = 0) (hxξ : ξ p x ≠ 0) :
    ∃ w : T3 L, ev3 w ≠ 0 ∧ jet W ξ η α hα x p = ε3 * w := by
  have h1 : (α : Γ → L) p * ev3 (uinv W ξ η α hα p) = 1 := by
    rw [← ev3_arc W ξ η α p, ← map_mul, uinv, IsUnit.mul_val_inv, map_one]
  refine ⟨(algebraMap L (T3 L) (ξ p x) + algebraMap L (T3 L) (η p x) * ε3) *
    uinv W ξ η α hα p, ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, ev3_eps, mul_zero, add_zero, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
    refine mul_ne_zero hxξ fun h => ?_
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  · rw [jet_apply, arc_apply, hx0, map_zero, zero_add]
    ring

end Arc

end Castelnuovo.Q.End
