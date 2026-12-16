import Castelnuovo.QSixDefs

/-!
# Theorem Q, §6: jets of order one at the marked points

For tangent directions `ξ_p` and a linear form `α` nonzero on `Γ`, the value of `s/α` in
`𝒪_{X,p}/𝔪_p² ≅ L[ε]` is `s(p)/α(p) + ε (ξ_p(s) α(p) - s(p) ξ_p(α))/α(p)²`. This is `jα`.
These jets kill `I₂` because the `ξ_p` are tangent, hence they are defined on `A = T(W)/(I₂)`.

The main result here is the rank formula `rank (W^{⊗3} → ∏_p L[ε]) = d + m₃`
(the identity `χ = d + m₃` of Proposition `s6-m3`, read on `D₂ = ∏_p 𝒪_{X,p}/𝔪_p²`).

`L[ε]` is `AdjoinRoot (X²)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.Q.Six

open Module TensorProduct Polynomial

/-- The dual numbers `L[ε] = L[X]/(X²)`. -/
abbrev Dn (L : Type*) [Field L] := AdjoinRoot (X ^ 2 : L[X])

variable {L : Type*} [Field L]

/-- `ε`. -/
noncomputable def εD : Dn L := AdjoinRoot.root (X ^ 2 : L[X])

theorem eps_sq : (εD : Dn L) * εD = 0 := by
  have := AdjoinRoot.eval₂_root (X ^ 2 : L[X])
  simpa [sq, εD] using this

theorem eps_ne : (εD : Dn L) ≠ 0 := by
  rw [εD, ← AdjoinRoot.mk_X, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have := Polynomial.natDegree_le_of_dvd h X_ne_zero
  simp at this

/-- The power basis `1, ε`. -/
noncomputable def pbD : PowerBasis L (Dn L) := AdjoinRoot.powerBasis' (monic_X_pow 2)

instance : Module.Finite L (Dn L) := pbD.finite

theorem finrank_Dn : finrank L (Dn L) = 2 := by rw [pbD.finrank]; simp [pbD]

/-- The constant term `L[ε] → L`. -/
noncomputable def φ0 : Dn L →ₐ[L] L :=
  AdjoinRoot.liftAlgHom (X ^ 2 : L[X]) (AlgHom.id L L) (0 : L) (by simp)

/-- `a + b ε`. -/
noncomputable def dn (a b : L) : Dn L := algebraMap L (Dn L) a + algebraMap L (Dn L) b * εD

theorem dn_mul (a b c d : L) : dn a b * dn c d = dn (a * c) (a * d + b * c) := by
  simp only [dn, map_mul, map_add]
  linear_combination (algebraMap L (Dn L) b * algebraMap L (Dn L) d) * eps_sq (L := L)

theorem dn_add (a b c d : L) : dn a b + dn c d = dn (a + c) (b + d) := by
  simp only [dn, map_add]; ring

theorem dn_smul (c a b : L) : c • dn a b = dn (c * a) (c * b) := by
  simp only [dn, Algebra.smul_def, map_mul]; ring

theorem dn_zero : dn (0 : L) 0 = 0 := by simp [dn]

theorem dn_one : dn (1 : L) 0 = 1 := by simp [dn]

theorem algebraMap_dn (a : L) : algebraMap L (Dn L) a = dn a 0 := by simp [dn]

theorem φ0_dn (a b : L) : φ0 (dn a b) = a := by simp [dn, φ0, εD]

theorem dn_eq_zero {a b : L} : dn a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a = 0 := by simpa [φ0_dn] using congrArg φ0 h
    refine ⟨ha, ?_⟩
    subst ha
    simp only [dn, map_zero, zero_add] at h
    by_contra hb
    have : (algebraMap L (Dn L) b⁻¹ * algebraMap L (Dn L) b) * εD = 0 := by rw [mul_assoc, h, mul_zero]
    rw [← map_mul, inv_mul_cancel₀ hb, map_one, one_mul] at this
    exact eps_ne this
  · rintro ⟨rfl, rfl⟩; exact dn_zero

/-- `(a, b) ↦ a + b ε`, a linear isomorphism. -/
noncomputable def dnL : (L × L) →ₗ[L] Dn L where
  toFun x := dn x.1 x.2
  map_add' x y := by rw [dn_add]; rfl
  map_smul' c x := by rw [dn_smul]; rfl

theorem exists_dn (z : Dn L) : ∃ a b, z = dn a b := by
  have hinj : Function.Injective (dnL (L := L)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := (dn_eq_zero (a := x.1) (b := x.2)).1 hx
    exact Prod.ext this.1 this.2
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_Dn]; simp) : Function.Injective (dnL (L := L)) ↔ _).1 hinj
  obtain ⟨x, hx⟩ := hsurj z
  exact ⟨x.1, x.2, hx.symm⟩

theorem dn_isUnit {a : L} (ha : a ≠ 0) (b : L) : IsUnit (dn a b) := by
  refine isUnit_iff_exists_inv.2 ⟨dn a⁻¹ (-b / a ^ 2), ?_⟩
  rw [dn_mul, ← dn_one]
  congr 1
  · exact mul_inv_cancel₀ ha
  · field_simp; ring

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- `(W ⊗ W) ⊗ W` is an additive group (the generic instance is not found for nested tensor
products of submodules). -/
noncomputable scoped instance acg2 (W : Submodule L (Γ → L)) : AddCommGroup (W ⊗[L] W) :=
  Module.addCommMonoidToAddCommGroup L

noncomputable scoped instance acg3 (W : Submodule L (Γ → L)) : AddCommGroup (W ⊗[L] W ⊗[L] W) :=
  Module.addCommMonoidToAddCommGroup L

theorem mulMap_tmul' (W : Submodule L (Γ → L)) (a b : W) :
    mulMap W (a ⊗ₜ b) = (a : Γ → L) * (b : Γ → L) := by
  simp [mulMap]

theorem mulMap3_tmul' (W : Submodule L (Γ → L)) (Q : W ⊗[L] W) (c : W) :
    mulMap3 W (Q ⊗ₜ c) = mulMap W Q * (c : Γ → L) := by
  simp [mulMap3]

theorem evev_eq (W : Submodule L (Γ → L)) (p : Γ) (Q : W ⊗[L] W) :
    TensorProduct.lift ((LinearMap.mul L L).compl₁₂ (ev W p) (ev W p)) Q = mulMap W Q p := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mulMap, ev]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]

theorem deriv3_tmul (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) (p : Γ)
    (Q : W ⊗[L] W) (c : W) :
    deriv3 W ξ p (Q ⊗ₜ c) = deriv W ξ p Q * (c : Γ → L) p + mulMap W Q p * ξ c := by
  have := evev_eq W p Q
  simp only [deriv3, LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', this]
  simp [ev]

theorem deriv_tmul (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) (p : Γ) (a b : W) :
    deriv W ξ p (a ⊗ₜ b) = (a : Γ → L) p * ξ b + ξ a * (b : Γ → L) p := by
  simp [deriv, ev]

section Jet

variable (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) (α : W)

/-- The normalized jet: the value of `s/α` in `𝒪_{X,p}/𝔪_p²`. -/
noncomputable def jα : W →ₗ[L] (Γ → Dn L) where
  toFun s p := dn ((s : Γ → L) p / (α : Γ → L) p)
    ((ξ p s * (α : Γ → L) p - (s : Γ → L) p * ξ p α) / (α : Γ → L) p ^ 2)
  map_add' s t := by
    funext p
    simp only [Submodule.coe_add, Pi.add_apply, map_add, dn_add]
    congr 1 <;> ring
  map_smul' c s := by
    funext p
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply, dn_smul]
    congr 1 <;> ring

theorem jα_apply (s : W) (p : Γ) : jα W ξ α s p = dn ((s : Γ → L) p / (α : Γ → L) p)
    ((ξ p s * (α : Γ → L) p - (s : Γ → L) p * ξ p α) / (α : Γ → L) p ^ 2) := rfl

theorem jα_self {α : W} (hα : ∀ p, (α : Γ → L) p ≠ 0) : jα W ξ α α = 1 := by
  funext p
  rw [jα_apply, div_self (hα p), Pi.one_apply, ← dn_one]
  congr 1; ring

/-- The jet on the tensor algebra. -/
noncomputable def jT : TensorAlgebra L W →ₐ[L] (Γ → Dn L) := TensorAlgebra.lift L (jα W ξ α)

/-- The jet on quadrics. -/
noncomputable def j2 : W ⊗[L] W →ₗ[L] (Γ → Dn L) :=
  TensorProduct.lift ((LinearMap.mul L (Γ → Dn L)).compl₁₂ (jα W ξ α) (jα W ξ α))

/-- The jet on cubics. -/
noncomputable def j3 : W ⊗[L] W ⊗[L] W →ₗ[L] (Γ → Dn L) :=
  TensorProduct.lift ((LinearMap.mul L (Γ → Dn L)).compl₁₂ (j2 W ξ α) (jα W ξ α))

theorem j2_tmul (a b : W) : j2 W ξ α (a ⊗ₜ b) = jα W ξ α a * jα W ξ α b := by simp [j2]

theorem j3_tmul (Q : W ⊗[L] W) (c : W) : j3 W ξ α (Q ⊗ₜ c) = j2 W ξ α Q * jα W ξ α c := by
  simp [j3]

theorem jT_tι2 (Q : W ⊗[L] W) : jT W ξ α (tι2 W Q) = j2 W ξ α Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tι2, jT, j2_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem j2_apply (Q : W ⊗[L] W) (p : Γ) :
    j2 W ξ α Q p = dn (mulMap W Q p / (α : Γ → L) p ^ 2)
      ((deriv W (ξ p) p Q * (α : Γ → L) p - 2 * mulMap W Q p * ξ p α) / (α : Γ → L) p ^ 3) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp [dn_zero]
  | tmul a b =>
    rw [j2_tmul, Pi.mul_apply, jα_apply, jα_apply, dn_mul, mulMap_tmul', deriv_tmul,
      Pi.mul_apply]
    congr 1 <;> ring
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, hx, hy, dn_add, map_add, map_add, Pi.add_apply]
    congr 1 <;> ring

theorem j3_apply (T : W ⊗[L] W ⊗[L] W) (p : Γ) :
    j3 W ξ α T p = dn (mulMap3 W T p / (α : Γ → L) p ^ 3)
      ((deriv3 W (ξ p) p T * (α : Γ → L) p - 3 * mulMap3 W T p * ξ p α) /
        (α : Γ → L) p ^ 4) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [dn_zero]
  | tmul Q c =>
    rw [j3_tmul, Pi.mul_apply, j2_apply, jα_apply, dn_mul, mulMap3_tmul', deriv3_tmul,
      Pi.mul_apply]
    congr 1 <;> ring
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, hx, hy, dn_add, map_add, map_add, Pi.add_apply]
    congr 1 <;> ring

variable {W ξ}

/-- Tangency makes the jets kill the quadrics through `Γ`. -/
theorem j2_I2 (hξ : ∀ p, ξ p ∈ tangent W p) {Q : W ⊗[L] W} (hQ : Q ∈ I2 W) :
    j2 W ξ α Q = 0 := by
  funext p
  have h0 : mulMap W Q p = 0 := by rw [LinearMap.mem_ker.1 hQ]; rfl
  rw [j2_apply, h0, hξ p Q hQ]
  simp [dn_zero]

theorem jT_rel (hξ : ∀ p, ξ p ∈ tangent W p) ⦃x y : TensorAlgebra L W⦄ (h : Arel W x y) :
    jT W ξ α x = jT W ξ α y := by
  obtain ⟨Q, hQ, rfl, rfl⟩ := h
  rw [jT_tι2, j2_I2 α hξ hQ, map_zero]

theorem j3_assoc (c : W) (R : W ⊗[L] W) :
    j3 W ξ α ((TensorProduct.assoc L W W W).symm (c ⊗ₜ R)) = jα W ξ α c * j2 W ξ α R := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [j3_tmul, j2_tmul]; ring
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]

theorem relA3_le (hξ : ∀ p, ξ p ∈ tangent W p) : relA3 W ≤ LinearMap.ker (j3 W ξ α) := by
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul Q c => simp [j3_tmul, j2_I2 α hξ Q.2]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c Q =>
      obtain ⟨Q, hQ⟩ := Q
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, Submodule.subtype_apply]
      rw [j3_assoc, j2_I2 α hξ hQ, mul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Jet

/-! ### Rank of a pair of maps -/

theorem finrank_range_prod {V X Y : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup X] [Module L X] [AddCommGroup Y] [Module L Y] (f : V →ₗ[L] X) (g : V →ₗ[L] Y) :
    finrank L (LinearMap.range (f.prod g)) =
      finrank L (LinearMap.range f) +
        finrank L (LinearMap.range (g ∘ₗ (LinearMap.ker f).subtype)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.prod g)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 := LinearMap.finrank_range_add_finrank_ker (g ∘ₗ (LinearMap.ker f).subtype)
  have h4 : finrank L (LinearMap.ker (g ∘ₗ (LinearMap.ker f).subtype)) =
      finrank L (LinearMap.ker (f.prod g)) := by
    rw [LinearMap.ker_prod, LinearMap.ker_comp, ← Submodule.map_comap_subtype]
    exact (Submodule.finrank_map_subtype_eq _ _).symm
  omega

theorem finrank_range_comp_inj {V X Y : Type*} [AddCommMonoid V] [Module L V]
    [AddCommMonoid X] [Module L X] [AddCommMonoid Y] [Module L Y] (f : V →ₗ[L] X) (U : X →ₗ[L] Y)
    (hU : Function.Injective U) :
    finrank L (LinearMap.range (U ∘ₗ f)) = finrank L (LinearMap.range f) := by
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective U hU _).finrank_eq.symm

/-- `range mulMap3 ⊇ W³`. -/
theorem pow3_le_range (W : Submodule L (Γ → L)) : W ^ 3 ≤ LinearMap.range (mulMap3 W) := by
  rw [pow_succ, Submodule.mul_le]
  intro a ha c hc
  obtain ⟨Q, rfl⟩ : ∃ Q : W ⊗[L] W, mulMap W Q = a := by
    rw [sq] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy; exact ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, by simp [mulMap_tmul']⟩
    · rintro x y ⟨Q, rfl⟩ ⟨R, rfl⟩; exact ⟨Q + R, map_add _ _ _⟩
  exact ⟨Q ⊗ₜ ⟨c, hc⟩, by simp [mulMap3_tmul']⟩

/-- The pointwise change of coordinates `(u, v) ↦ u/α³ + ε (vα - 3uξα)/α⁴`. -/
noncomputable def Ucrd {W : Submodule L (Γ → L)} (ξ : Γ → Module.Dual L W) (α : W) :
    ((Γ → L) × (Γ → L)) →ₗ[L] (Γ → Dn L) where
  toFun x p := dn (x.1 p / (α : Γ → L) p ^ 3)
    ((x.2 p * (α : Γ → L) p - 3 * x.1 p * ξ p α) / (α : Γ → L) p ^ 4)
  map_add' x y := by
    funext p; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dn_add]; congr 1 <;> ring
  map_smul' c x := by
    funext p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      dn_smul]
    congr 1 <;> ring

theorem Ucrd_apply {W : Submodule L (Γ → L)} (ξ : Γ → Module.Dual L W) (α : W)
    (x : (Γ → L) × (Γ → L)) (p : Γ) : Ucrd ξ α x p = dn (x.1 p / (α : Γ → L) p ^ 3)
      ((x.2 p * (α : Γ → L) p - 3 * x.1 p * ξ p α) / (α : Γ → L) p ^ 4) := rfl

theorem Ucrd_inj {W : Submodule L (Γ → L)} (ξ : Γ → Module.Dual L W) {α : W}
    (hα : ∀ p, (α : Γ → L) p ≠ 0) : Function.Injective (Ucrd ξ α) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := fun p => dn_eq_zero.1 ((Ucrd_apply ξ α x p).symm.trans (congrFun hx p))
  have h1 : x.1 = 0 := by
    funext p
    have := (h p).1
    rwa [div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hα p))] at this
  have h2 : x.2 = 0 := by
    funext p
    have := (h p).2
    rw [h1, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hα p))] at this
    simpa [hα p] using this
  exact Prod.ext h1 h2

theorem j3_eq_Ucrd {W : Submodule L (Γ → L)} (ξ : Γ → Module.Dual L W) (α : W) :
    j3 W ξ α = Ucrd ξ α ∘ₗ ((mulMap3 W).prod (LinearMap.pi fun p => deriv3 W (ξ p) p)) := by
  apply LinearMap.ext; intro T; funext p
  rw [j3_apply, LinearMap.comp_apply, Ucrd_apply]; rfl

/-- **`χ = d + m₃`**: the rank of the cubic jets is `d + m₃` when `W³ = L^Γ`. -/
theorem finrank_range_j3 {W : Submodule L (Γ → L)} (ξ : Γ → Module.Dual L W) {α : W}
    (hα : ∀ p, (α : Γ → L) p ≠ 0) (hcube : W ^ 3 = ⊤) :
    finrank L (LinearMap.range (j3 W ξ α)) = Fintype.card Γ + m3 W ξ := by
  rw [j3_eq_Ucrd]
  refine (finrank_range_comp_inj _ _ (Ucrd_inj ξ hα)).trans ?_
  refine (finrank_range_prod _ _).trans ?_
  have htop : LinearMap.range (mulMap3 W) = ⊤ := top_le_iff.1 (hcube ▸ pow3_le_range W)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
  rfl

end Castelnuovo.Q.Six
