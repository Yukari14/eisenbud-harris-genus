import Castelnuovo.QSixJet
import Castelnuovo.QSixTorsion

/-!
# Theorem Q, §6.1: the presentation by matrices of degree at most one

Paper: `sec6.tex`, (eq:s6-Ls), (eq:s6-J0), Lemmas `s6-stable`, `s6-JD`.

`M = L[t] ⊗ A₂`, written in a basis of `A₂ = W ⊗ W / I₂` as `Fin h → L[X]`. Cubic generation
gives, for `s ∈ W` and `u ∈ A₂`, a decomposition `u s = v α + v' β` in `A₃`, chosen linearly
(a right inverse `σ` of `(v, v') ↦ v α + v' β`); `L_s u = v + t v'`. We do not normalize
`L_α = 1`, `L_β = t`: they hold modulo the columns `𝒦_D`, which is all the proof uses.

`J` is the `L[t]`-span of the columns `𝒦_D` (degree ≤ 1) and of the vectors `G` of degree ≤ 4
(Lemma `s6-JD`(a)). We show that `J` is stable under every `L_s` (Lemma `s6-stable`) and that the
jet map `E : M → ∏_p L[ε]`, `t^n u ↦ (β/α)^n u/α²`, kills `J` (Lemma `s6-JD`(b)).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.Q.Six

open Module TensorProduct Polynomial

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- `A₂ = (W ⊗ W)/I₂ ≅ W²`. -/
abbrev A2 (W : Submodule L (Γ → L)) := (W ⊗[L] W) ⧸ I2 W

/-- `A₃ = W^{⊗3}/(I₂ ⊗ W + W ⊗ I₂)`. -/
abbrev A3 (W : Submodule L (Γ → L)) := (W ⊗[L] W ⊗[L] W) ⧸ relA3 W

theorem rT_mem (W : Submodule L (Γ → L)) {Q : W ⊗[L] W} (hQ : Q ∈ I2 W) (c : W) :
    Q ⊗ₜ[L] c ∈ relA3 W :=
  Submodule.mem_sup_left ⟨⟨Q, hQ⟩ ⊗ₜ c, by simp⟩

/-- Multiplication `A₂ × W → A₃`. -/
noncomputable def mul1 (W : Submodule L (Γ → L)) : A2 W →ₗ[L] W →ₗ[L] A3 W :=
  (I2 W).liftQ ((TensorProduct.mk L (W ⊗[L] W) W).compr₂ (relA3 W).mkQ) (by
    intro Q hQ
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.compr₂_apply, mk_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 (rT_mem W hQ c))

theorem mul1_mk (W : Submodule L (Γ → L)) (Q : W ⊗[L] W) (c : W) :
    mul1 W (Submodule.Quotient.mk Q) c = Submodule.Quotient.mk (Q ⊗ₜ c) := rfl

/-! ### Jets with values in an arbitrary commutative `L`-algebra -/

section Gen

variable {R : Type*} [CommRing R] [Algebra L R] {W : Submodule L (Γ → L)}
  (j : W →ₗ[L] (Γ → R))

/-- The jet on quadrics. -/
noncomputable def gj2 : W ⊗[L] W →ₗ[L] (Γ → R) :=
  TensorProduct.lift ((LinearMap.mul L (Γ → R)).compl₁₂ j j)

/-- The jet on cubics. -/
noncomputable def gj3 : W ⊗[L] W ⊗[L] W →ₗ[L] (Γ → R) :=
  TensorProduct.lift ((LinearMap.mul L (Γ → R)).compl₁₂ (gj2 j) j)

/-- The jet on the tensor algebra. -/
noncomputable def gjT : TensorAlgebra L W →ₐ[L] (Γ → R) := TensorAlgebra.lift L j

theorem gj2_tmul (a b : W) : gj2 j (a ⊗ₜ b) = j a * j b := by simp [gj2]

theorem gj3_tmul (Q : W ⊗[L] W) (c : W) : gj3 j (Q ⊗ₜ c) = gj2 j Q * j c := by simp [gj3]

theorem gjT_ι (s : W) : gjT j (TensorAlgebra.ι L s) = j s := TensorAlgebra.lift_ι_apply _ _

theorem gjT_tι2 (Q : W ⊗[L] W) : gjT j (tι2 W Q) = gj2 j Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tι2, gjT, gj2_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem gj3_assoc (c : W) (Q : W ⊗[L] W) :
    gj3 j ((TensorProduct.assoc L W W W).symm (c ⊗ₜ Q)) = j c * gj2 j Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [gj3_tmul, gj2_tmul]; ring
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]

variable {j}

theorem grelA3_le (hj2 : ∀ Q ∈ I2 W, gj2 j Q = 0) : relA3 W ≤ LinearMap.ker (gj3 j) := by
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul Q c => simp [gj3_tmul, hj2 Q.1 Q.2]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c Q =>
      obtain ⟨Q, hQ⟩ := Q
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, Submodule.subtype_apply]
      rw [gj3_assoc, hj2 Q hQ, mul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem gjT_rel (hj2 : ∀ Q ∈ I2 W, gj2 j Q = 0) ⦃x y : TensorAlgebra L W⦄ (h : Arel W x y) :
    gjT j x = gjT j y := by
  obtain ⟨Q, hQ, rfl, rfl⟩ := h
  rw [gjT_tι2, hj2 Q hQ, map_zero]

theorem gjT_A0 (hj2 : ∀ Q ∈ I2 W, gj2 j Q = 0) {g : TensorAlgebra L W}
    (hg : RingQuot.mkAlgHom L (Arel W) g = 0) : gjT j g = 0 := by
  have h := RingQuot.liftAlgHom_mkAlgHom_apply L (gjT j) (gjT_rel hj2) g
  rw [hg, map_zero] at h
  exact h.symm

end Gen

/-- The data of §6: the pair `(α, β)` of (eq:21), `h = dim A₂`, and a jet `jα : W → R^Γ` with
values in a local `L`-algebra `R` (in the paper `R = 𝒪_{X,p}` truncated): `jα(s)_p` is the value
of `s/α` along a (truncated) arc of `X` through `p`. `jα α = 1`, the jet kills `I₂`, the constant
term of `jα(s)_p` is `s(p)/α(p)`, and elements with nonzero constant term are units. -/
structure Data (L Γ R : Type*) [Field L] [Fintype Γ] [DecidableEq Γ] [CommRing R] [Algebra L R]
    where
  W : Submodule L (Γ → L)
  α : W
  β : W
  hα : ∀ p, (α : Γ → L) p ≠ 0
  cub : ∀ T : W ⊗[L] W ⊗[L] W, ∃ F G : W ⊗[L] W, ∃ R ∈ relA3 W,
    T = F ⊗ₜ[L] α + G ⊗ₜ[L] β + R
  h : ℕ
  hh : finrank L (A2 W) = h
  jα : W →ₗ[L] (Γ → R)
  jα_self : jα α = 1
  hj2 : ∀ Q ∈ I2 W, gj2 jα Q = 0
  ev0 : R →ₐ[L] L
  ev0_j : ∀ s p, ev0 (jα s p) = (s : Γ → L) p / (α : Γ → L) p
  unit : ∀ z : R, ev0 z ≠ 0 → IsUnit z

namespace Data

variable {R : Type*} [CommRing R] [Algebra L R] (D : Data L Γ R)

/-- `(v, v') ↦ v α + v' β`. -/
noncomputable def P : A2 D.W × A2 D.W →ₗ[L] A3 D.W :=
  LinearMap.coprod ((mul1 D.W).flip D.α) ((mul1 D.W).flip D.β)

theorem P_apply (w : A2 D.W × A2 D.W) : D.P w = mul1 D.W w.1 D.α + mul1 D.W w.2 D.β := rfl

theorem P_surj : LinearMap.range D.P = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨F, G, R, hR, rfl⟩ := D.cub T
  refine ⟨(Submodule.Quotient.mk F, Submodule.Quotient.mk G), ?_⟩
  rw [P_apply, mul1_mk, mul1_mk, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero _).2 hR, add_zero]

/-- A linear right inverse of `P` (the bilinear choice in (eq:s6-Ls)). -/
noncomputable def σ : A3 D.W →ₗ[L] A2 D.W × A2 D.W :=
  Classical.choose (D.P.exists_rightInverse_of_surjective D.P_surj)

theorem Pσ (z : A3 D.W) : D.P (D.σ z) = z :=
  LinearMap.congr_fun (Classical.choose_spec (D.P.exists_rightInverse_of_surjective D.P_surj)) z

/-- The jet on `A₂`. -/
noncomputable def Et : A2 D.W →ₗ[L] (Γ → R) :=
  (I2 D.W).liftQ (gj2 D.jα) (fun Q hQ => LinearMap.mem_ker.2 (D.hj2 Q hQ))

/-- The jet on `A₃`. -/
noncomputable def j3b : A3 D.W →ₗ[L] (Γ → R) :=
  (relA3 D.W).liftQ (gj3 D.jα) (grelA3_le D.hj2)

/-- `t ↦ β/α`. -/
noncomputable def τ : Γ → R := D.jα D.β

theorem Et_mk (Q : D.W ⊗[L] D.W) : D.Et (Submodule.Quotient.mk Q) = gj2 D.jα Q := rfl

theorem j3b_mul1 (u : A2 D.W) (s : D.W) :
    D.j3b (mul1 D.W u s) = D.Et u * D.jα s := by
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [mul1_mk, Et_mk, j3b, Submodule.liftQ_apply, gj3_tmul]

theorem j3b_P (w : A2 D.W × A2 D.W) : D.j3b (D.P w) = D.Et w.1 + D.τ * D.Et w.2 := by
  rw [P_apply, map_add, j3b_mul1, j3b_mul1, D.jα_self, mul_one, mul_comm]; rfl

/-! ### The free module `M` and the matrices `L_s` -/

/-- A basis of `A₂`. -/
noncomputable def bA : Basis (Fin D.h) L (A2 D.W) := Module.finBasisOfFinrankEq L (A2 D.W) D.hh

/-- `A₂ → M`, `u ↦ 1 ⊗ u`. -/
noncomputable def ι₀ : A2 D.W →ₗ[L] (Fin D.h → L[X]) where
  toFun u j := C (D.bA.repr u j)
  map_add' u v := by funext j; simp
  map_smul' c u := by funext j; simp [Polynomial.smul_C]

theorem ι₀_bA (j : Fin D.h) : D.ι₀ (D.bA j) = Pi.single j 1 := by
  funext i
  simp only [ι₀, LinearMap.coe_mk, AddHom.coe_mk, Basis.repr_self, Pi.single_apply,
    Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem C_smul' (a : L) (m : Fin D.h → L[X]) : (C a : L[X]) • m = a • m := by
  funext j; simp [Polynomial.smul_eq_C_mul]

theorem m_expand (m : Fin D.h → L[X]) : m = ∑ j, m j • D.ι₀ (D.bA j) := by
  funext i
  simp only [ι₀_bA, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem map_mem_of_ι₀ (f : Module.End L[X] (Fin D.h → L[X])) (N : Submodule L[X] (Fin D.h → L[X]))
    (hf : ∀ u, f (D.ι₀ u) ∈ N) (m : Fin D.h → L[X]) : f m ∈ N := by
  rw [D.m_expand m, map_sum]
  exact Submodule.sum_mem _ fun j _ => by rw [LinearMap.map_smul]; exact N.smul_mem _ (hf _)

/-- Extension of an `L`-linear map `A₂ → M` to an `L[t]`-linear endomorphism of `M`. -/
noncomputable def extL : (A2 D.W →ₗ[L] (Fin D.h → L[X])) →ₗ[L] Module.End L[X] (Fin D.h → L[X]) where
  toFun φ :=
    { toFun := fun m => ∑ j, m j • φ (D.bA j)
      map_add' := fun m n => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c m => by simp [Finset.smul_sum, mul_smul] }
  map_add' φ ψ := by
    refine LinearMap.ext fun m => ?_
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem extL_ι₀ (φ : A2 D.W →ₗ[L] (Fin D.h → L[X])) (u : A2 D.W) : D.extL φ (D.ι₀ u) = φ u := by
  show ∑ j, D.ι₀ u j • φ (D.bA j) = φ u
  simp only [ι₀, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [← D.bA.sum_repr u, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, ← C_smul']

/-- `(v, v') ↦ v + t v'`. -/
noncomputable def κ : A2 D.W × A2 D.W →ₗ[L] (Fin D.h → L[X]) where
  toFun w := D.ι₀ w.1 + (X : L[X]) • D.ι₀ w.2
  map_add' w w' := by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
  map_smul' c w := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
    rw [smul_comm]

theorem κ_apply (w : A2 D.W × A2 D.W) : D.κ w = D.ι₀ w.1 + (X : L[X]) • D.ι₀ w.2 := rfl

/-- The matrices `L_s` of (eq:s6-Ls). -/
noncomputable def Lmap : D.W →ₗ[L] Module.End L[X] (Fin D.h → L[X]) :=
  D.extL ∘ₗ (LinearMap.llcomp L (A2 D.W) (A3 D.W) (Fin D.h → L[X]) (D.κ ∘ₗ D.σ)) ∘ₗ
    (mul1 D.W).flip

theorem Lmap_ι₀ (s : D.W) (u : A2 D.W) : D.Lmap s (D.ι₀ u) = D.κ (D.σ (mul1 D.W u s)) := by
  simp [Lmap, extL_ι₀]

/-- `Q ↦ Q(L)`. -/
noncomputable def L₂ : D.W ⊗[L] D.W →ₗ[L] Module.End L[X] (Fin D.h → L[X]) :=
  TensorProduct.lift ((LinearMap.mul L (Module.End L[X] (Fin D.h → L[X]))).compl₁₂ D.Lmap D.Lmap)

theorem L₂_tmul (a b : D.W) : D.L₂ (a ⊗ₜ b) = D.Lmap a * D.Lmap b := by simp [L₂]

/-- Ordered products of three matrices. -/
noncomputable def Ψ : D.W ⊗[L] D.W ⊗[L] D.W →ₗ[L] Module.End L[X] (Fin D.h → L[X]) :=
  TensorProduct.lift ((LinearMap.mul L (Module.End L[X] (Fin D.h → L[X]))).compl₁₂ D.L₂ D.Lmap)

theorem Ψ_tmul (Q : D.W ⊗[L] D.W) (c : D.W) : D.Ψ (Q ⊗ₜ c) = D.L₂ Q * D.Lmap c := by simp [Ψ]

theorem Ψ_assoc (c : D.W) (Q : D.W ⊗[L] D.W) :
    D.Ψ ((TensorProduct.assoc L D.W D.W D.W).symm (c ⊗ₜ Q)) = D.Lmap c * D.L₂ Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Ψ_tmul, L₂_tmul, mul_assoc]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]

/-- The action of the tensor algebra through the matrices. -/
noncomputable def Φ : TensorAlgebra L D.W →ₐ[L] Module.End L[X] (Fin D.h → L[X]) :=
  TensorAlgebra.lift L D.Lmap

theorem Φ_tι2 (Q : D.W ⊗[L] D.W) : D.Φ (tι2 D.W Q) = D.L₂ Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tι2, Φ, L₂_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The jet map `E : M → ∏_p L[ε]` -/

/-- `E(t^n u) = (β/α)^n · u/α²` in `∏_p 𝒪_{X,p}/𝔪_p²`. -/
noncomputable def E : (Fin D.h → L[X]) →ₗ[L] (Γ → R) where
  toFun m := ∑ j, aeval D.τ (m j) * D.Et (D.bA j)
  map_add' m n := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by simp [Finset.smul_sum, smul_mul_assoc]

theorem E_apply (m : Fin D.h → L[X]) : D.E m = ∑ j, aeval D.τ (m j) * D.Et (D.bA j) := rfl

theorem E_smul (q : L[X]) (m : Fin D.h → L[X]) : D.E (q • m) = aeval D.τ q * D.E m := by
  simp only [E_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem E_ι₀ (u : A2 D.W) : D.E (D.ι₀ u) = D.Et u := by
  rw [E_apply]
  conv_rhs => rw [← D.bA.sum_repr u, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ι₀, aeval_C, Algebra.smul_def]

theorem E_κ (w : A2 D.W × A2 D.W) : D.E (D.κ w) = D.j3b (D.P w) := by
  rw [κ_apply, map_add, E_smul, E_ι₀, E_ι₀, aeval_X, j3b_P]

theorem E_comp (f : Module.End L[X] (Fin D.h → L[X])) (g : Γ → R)
    (hf : ∀ u, D.E (f (D.ι₀ u)) = g * D.Et u) (m : Fin D.h → L[X]) :
    D.E (f m) = g * D.E m := by
  conv_lhs => rw [D.m_expand m]
  rw [map_sum, map_sum, E_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, E_smul, hf]
  ring

theorem E_L (s : D.W) (m : Fin D.h → L[X]) :
    D.E (D.Lmap s m) = D.jα s * D.E m := by
  refine D.E_comp _ _ (fun u => ?_) m
  rw [Lmap_ι₀, E_κ, Pσ, j3b_mul1, mul_comm]

theorem E_Φ (g : TensorAlgebra L D.W) (m : Fin D.h → L[X]) :
    D.E (D.Φ g m) = gjT D.jα g * D.E m := by
  induction g using TensorAlgebra.induction generalizing m with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.map_smul,
      Algebra.smul_def]
  | ι s =>
    rw [Φ, TensorAlgebra.lift_ι_apply, gjT, TensorAlgebra.lift_ι_apply, E_L]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, mul_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_mul]

/-! ### Degrees -/

/-- Vectors whose coordinates have degree at most `n`. -/
def Deg (h n : ℕ) : Submodule L (Fin h → L[X]) where
  carrier := {m | ∀ j, (m j).natDegree ≤ n}
  add_mem' ha hb j := (natDegree_add_le _ _).trans (max_le (ha j) (hb j))
  zero_mem' j := by simp
  smul_mem' c m hm j := (natDegree_smul_le c (m j)).trans (hm j)

theorem Deg_mono {h a b : ℕ} (hab : a ≤ b) : Deg (L := L) h a ≤ Deg h b :=
  fun _ hm j => (hm j).trans hab

theorem smul_Deg {h a b : ℕ} {q : L[X]} (hq : q.natDegree ≤ a) {v : Fin h → L[X]}
    (hv : v ∈ Deg (L := L) h b) : q • v ∈ Deg (L := L) h (a + b) := fun j =>
  (natDegree_mul_le).trans (add_le_add hq (hv j))

theorem ι₀_Deg (u : A2 D.W) : D.ι₀ u ∈ Deg (L := L) D.h 0 := fun j => by simp [ι₀]

theorem κ_Deg (w : A2 D.W × A2 D.W) : D.κ w ∈ Deg (L := L) D.h 1 := by
  rw [κ_apply]
  refine add_mem (Deg_mono (Nat.zero_le 1) (D.ι₀_Deg _)) ?_
  simpa using smul_Deg (natDegree_X_le) (D.ι₀_Deg w.2)

theorem L_Deg (s : D.W) {n : ℕ} {m : Fin D.h → L[X]} (hm : m ∈ Deg (L := L) D.h n) :
    D.Lmap s m ∈ Deg (L := L) D.h (n + 1) := by
  rw [D.m_expand m, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [LinearMap.map_smul, Lmap_ι₀]
  exact smul_Deg (hm j) (D.κ_Deg _)

theorem L₂_Deg (Q : D.W ⊗[L] D.W) {n : ℕ} {m : Fin D.h → L[X]} (hm : m ∈ Deg (L := L) D.h n) :
    D.L₂ Q m ∈ Deg (L := L) D.h (n + 2) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [L₂_tmul, Module.End.mul_apply]; exact D.L_Deg a (D.L_Deg b hm)
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy

/-! ### The columns `𝒦_D` and the module `J^D` -/

/-- `𝒦_D`: pairs `(v, v')` with `(α v + β v')|_D = 0` (eq:s6-LD), read on `D₂`. -/
noncomputable def K : Submodule L (A2 D.W × A2 D.W) := LinearMap.ker (D.j3b ∘ₗ D.P)

/-- `k = dim 𝒦_D`. -/
noncomputable def k : ℕ := finrank L D.K

/-- A basis of `𝒦_D`. -/
noncomputable def bK : Basis (Fin D.k) L D.K := Module.finBasis L D.K

/-- Coordinates of `v`. -/
noncomputable def v (i : Fin D.k) : Fin D.h → L := ⇑(D.bA.repr ((D.bK i : A2 D.W × A2 D.W).1))

/-- Coordinates of `v'`. -/
noncomputable def v' (i : Fin D.k) : Fin D.h → L := ⇑(D.bA.repr ((D.bK i : A2 D.W × A2 D.W).2))

/-- The columns `v + t v'` of degree one. -/
noncomputable def cc (i : Fin D.k) : Fin D.h → L[X] := fun j => C (D.v i j) + X * C (D.v' i j)

theorem cc_eq (i : Fin D.k) : D.cc i = D.κ (D.bK i) := by
  funext j; simp [cc, κ_apply, ι₀, v, v']

/-- The generators `Q(L) u`, `Q ∈ I₂` (they include the commutators `[L_a, L_b] u`). -/
noncomputable def G0 : Set (Fin D.h → L[X]) := {m | ∃ Q ∈ I2 D.W, ∃ u, m = D.L₂ Q (D.ι₀ u)}

/-- Generators of `J₀`. -/
noncomputable def B : Set (Fin D.h → L[X]) := Set.range D.cc ∪ D.G0

noncomputable def G1 : Set (Fin D.h → L[X]) := {m | ∃ a, ∃ g ∈ D.B, m = D.Lmap a g}

noncomputable def G2 : Set (Fin D.h → L[X]) := {m | ∃ a b, ∃ g ∈ D.B, m = D.Lmap a (D.Lmap b g)}

/-- The generators of degree at most four (Lemma `s6-JD`(a)). -/
noncomputable def G : Set (Fin D.h → L[X]) := D.G0 ∪ D.G1 ∪ D.G2

/-- `J^D = J^D_2`. -/
noncomputable def J : Submodule L[X] (Fin D.h → L[X]) := Submodule.span L[X] (Set.range D.cc ∪ D.G)

/-- `J^D_0`. -/
noncomputable def J0 : Submodule L[X] (Fin D.h → L[X]) := Submodule.span L[X] D.B

theorem G_deg : ∀ g ∈ D.G, ∀ j, (g j).natDegree ≤ 4 := by
  have hB : ∀ g ∈ D.B, g ∈ Deg (L := L) D.h 2 := by
    rintro g (⟨i, rfl⟩ | ⟨Q, -, u, rfl⟩)
    · rw [cc_eq]; exact Deg_mono (by norm_num) (D.κ_Deg _)
    · exact D.L₂_Deg Q (D.ι₀_Deg u)
  rintro g ((hg | ⟨a, g, hg, rfl⟩) | ⟨a, b, g, hg, rfl⟩) j
  · exact Deg_mono (by norm_num) (hB g (Or.inr hg)) j
  · exact Deg_mono (by norm_num) (D.L_Deg a (hB g hg)) j
  · exact D.L_Deg a (D.L_Deg b (hB g hg)) j

theorem B_sub : D.B ⊆ Set.range D.cc ∪ D.G := by
  rintro g (hg | hg)
  · exact Or.inl hg
  · exact Or.inr (Or.inl (Or.inl hg))

theorem J0_le : D.J0 ≤ D.J := Submodule.span_mono D.B_sub

theorem L_J0 (a : D.W) {g : Fin D.h → L[X]} (hg : g ∈ D.J0) : D.Lmap a g ∈ D.J := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Or.inr (Or.inl (Or.inr ⟨a, x, hx, rfl⟩)))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul q x _ hx => rw [LinearMap.map_smul]; exact D.J.smul_mem q hx

theorem LL_J0 (a b : D.W) {g : Fin D.h → L[X]} (hg : g ∈ D.J0) :
    D.Lmap a (D.Lmap b g) ∈ D.J := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Or.inr (Or.inr ⟨a, b, x, hx, rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | smul q x _ hx => rw [LinearMap.map_smul, LinearMap.map_smul]; exact D.J.smul_mem q hx

theorem L₂_J0 (F : D.W ⊗[L] D.W) {g : Fin D.h → L[X]} (hg : g ∈ D.J0) : D.L₂ F g ∈ D.J := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [L₂_tmul, Module.End.mul_apply]; exact D.LL_J0 a b hg
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy

theorem L₂_I2 {Q : D.W ⊗[L] D.W} (hQ : Q ∈ I2 D.W) (m : Fin D.h → L[X]) : D.L₂ Q m ∈ D.J0 :=
  D.map_mem_of_ι₀ _ _ (fun u => Submodule.subset_span (Or.inr ⟨Q, hQ, u, rfl⟩)) m

theorem κ_K {w : A2 D.W × A2 D.W} (hw : w ∈ D.K) : D.κ w ∈ D.J0 := by
  have : D.κ w = ∑ i, D.bK.repr ⟨w, hw⟩ i • D.cc i := by
    have h := congrArg (fun z : D.K => D.κ (z : A2 D.W × A2 D.W)) (D.bK.sum_repr ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [cc_eq]
  rw [this]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))

theorem Lα_sub (m : Fin D.h → L[X]) : D.Lmap D.α m - m ∈ D.J0 := by
  have := D.map_mem_of_ι₀ (D.Lmap D.α - 1) D.J0 (fun u => ?_) m
  · simpa using this
  rw [LinearMap.sub_apply, Module.End.one_apply, Lmap_ι₀,
    show D.ι₀ u = D.κ (u, 0) by simp [κ_apply], ← map_sub]
  refine D.κ_K ?_
  rw [K, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, Pσ, map_sub, P_apply]
  simp

theorem Lβ_sub (m : Fin D.h → L[X]) : D.Lmap D.β m - (X : L[X]) • m ∈ D.J0 := by
  have := D.map_mem_of_ι₀ (D.Lmap D.β - (X : L[X]) • 1) D.J0 (fun u => ?_) m
  · simpa using this
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Lmap_ι₀,
    show (X : L[X]) • D.ι₀ u = D.κ (0, u) by simp [κ_apply], ← map_sub]
  refine D.κ_K ?_
  rw [K, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, Pσ, map_sub, P_apply]
  simp

theorem Ψ_rel {R : D.W ⊗[L] D.W ⊗[L] D.W} (hR : R ∈ relA3 D.W) (m : Fin D.h → L[X]) :
    D.Ψ R m ∈ D.J := by
  obtain ⟨y, ⟨x, rfl⟩, z, ⟨x', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hR
  clear hR
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ ?_
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul Q c =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, Ψ_tmul, Module.End.mul_apply]
      exact D.J0_le (D.L₂_I2 Q.2 _)
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hx hy
  · induction x' using TensorProduct.induction_on with
    | zero => simp
    | tmul c Q =>
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, Submodule.subtype_apply]
      rw [Ψ_assoc, Module.End.mul_apply]
      exact D.L_J0 c (D.L₂_I2 Q.2 _)
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hx hy

/-- **Lemma `s6-stable`**, (eq:s6-three): `L_s L_a L_b ≡ F(L) + t G(L)` modulo `J₁`. -/
theorem key3 (s a b : D.W) {g : Fin D.h → L[X]} (hg : g ∈ D.J0) :
    D.Lmap s (D.Lmap a (D.Lmap b g)) ∈ D.J := by
  obtain ⟨F, G, R, hR, hT⟩ := D.cub ((s ⊗ₜ a) ⊗ₜ b)
  have h1 : D.Lmap s (D.Lmap a (D.Lmap b g)) = D.Ψ ((s ⊗ₜ a) ⊗ₜ b) g := by
    rw [Ψ_tmul, L₂_tmul, Module.End.mul_apply, Module.End.mul_apply]
  rw [h1, hT, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Ψ_tmul, Ψ_tmul,
    Module.End.mul_apply, Module.End.mul_apply]
  refine add_mem (add_mem ?_ ?_) (D.Ψ_rel hR g)
  · have : D.L₂ F (D.Lmap D.α g) = D.L₂ F g + D.L₂ F (D.Lmap D.α g - g) := by
      rw [map_sub]; abel
    rw [this]
    exact add_mem (D.L₂_J0 F hg) (D.L₂_J0 F (D.Lα_sub g))
  · have : D.L₂ G (D.Lmap D.β g) =
        (X : L[X]) • D.L₂ G g + D.L₂ G (D.Lmap D.β g - (X : L[X]) • g) := by
      rw [map_sub, LinearMap.map_smul]; abel
    rw [this]
    exact add_mem (D.J.smul_mem _ (D.L₂_J0 G hg)) (D.L₂_J0 G (D.Lβ_sub g))

/-- `J = J₂` is stable under every `L_s` (Lemma `s6-stable`). -/
theorem stab (s : D.W) {m : Fin D.h → L[X]} (hm : m ∈ D.J) : D.Lmap s m ∈ D.J := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ((hx | ⟨a, g, hg, rfl⟩) | ⟨a, b, g, hg, rfl⟩)
    · exact Submodule.subset_span (Or.inr (Or.inl (Or.inr ⟨s, x, Or.inl hx, rfl⟩)))
    · exact Submodule.subset_span (Or.inr (Or.inl (Or.inr ⟨s, x, Or.inr hx, rfl⟩)))
    · exact Submodule.subset_span (Or.inr (Or.inr ⟨s, a, g, hg, rfl⟩))
    · exact D.key3 s a b (Submodule.subset_span hg)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul q x _ hx => rw [LinearMap.map_smul]; exact D.J.smul_mem q hx

theorem Φ_J (g : TensorAlgebra L D.W) {m : Fin D.h → L[X]} (hm : m ∈ D.J) : D.Φ g m ∈ D.J := by
  induction g using TensorAlgebra.induction generalizing m with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact Submodule.smul_of_tower_mem _ r hm
  | ι s => rw [Φ, TensorAlgebra.lift_ι_apply]; exact D.stab s hm
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha (hb hm)
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha hm) (hb hm)

/-- The jet map kills `J^D` (proof of Lemma `s6-JD`(b)). -/
theorem E_J {m : Fin D.h → L[X]} (hm : m ∈ D.J) : D.E m = 0 := by
  have hB : ∀ g ∈ D.B, D.E g = 0 := by
    rintro g (⟨i, rfl⟩ | ⟨Q, hQ, u, rfl⟩)
    · rw [cc_eq, E_κ]
      exact LinearMap.mem_ker.1 (D.bK i).2
    · rw [← Φ_tι2, E_Φ, gjT_tι2, D.hj2 Q hQ, zero_mul]
  induction hm using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ((hx | ⟨a, g, hg, rfl⟩) | ⟨a, b, g, hg, rfl⟩)
    · exact hB x (Or.inl hx)
    · exact hB x (Or.inr hx)
    · rw [E_L, hB g hg, mul_zero]
    · rw [E_L, E_L, hB g hg, mul_zero, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul q x _ hx => rw [E_smul, hx, mul_zero]

end Data

end Castelnuovo.Q.Six
