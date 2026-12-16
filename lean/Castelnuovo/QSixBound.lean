import Castelnuovo.QSixMat

/-!
# Theorem Q, §6: the length bound and `3 m₃ ≥ 2h - d`

Paper: `sec6.tex`, Lemma `s6-JD`(b)–(d), Propositions `s6-length` and `s6-m3`, read on
`D₂ = ∏_p 𝒪_{X,p}/𝔪_p²` instead of `D = ∏_p 𝒪_{X,p}` (so `N = 2` is not needed).

* Isolation gives, for each `p`, a form `f_p` with `f_p(p) ≠ 0` killed in `A` by a power of
  every linear form through `p`. Through the action of `A` on `M/J` (the matrices commute and
  satisfy the quadrics modulo `J`), `(t - β(p)/α(p))ⁿ f_p(L) m ∈ J`: the vectors `f_p(L) m` are
  torsion modulo `J`. Their jets fill `∏_p L[ε]`.
* `QSixTorsion.torsion_count` then gives `dim D₂ + 3 dim 𝒦_D ≤ 4h`, i.e.
  `2d + 3(2h - χ₂) ≤ 4h` with `χ₂ = d + m₃` (`finrank_range_j3`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.Q.Six

open Module TensorProduct Polynomial

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Data

variable {R : Type*} [CommRing R] [Algebra L R] (D : Data L Γ R)

/-- The constant term of the jet of a form of degree `e` is `f(p)/α(p)^e`. -/
theorem ev0_jT {e : ℕ} {f : TensorAlgebra L D.W}
    (hf : f ∈ LinearMap.range (TensorAlgebra.ι L (M := D.W)) ^ e) (p : Γ) :
    D.ev0 (gjT D.jα f p) = evTA D.W f p / (D.α : Γ → L) p ^ e := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp only [AlgHom.commutes, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      pow_zero, div_one]
  | add x y i _ _ hx hy => rw [map_add, Pi.add_apply, map_add, hx, hy, map_add, Pi.add_apply,
      add_div]
  | mem_mul m hm i x _ hx =>
    obtain ⟨s, rfl⟩ := hm
    have hev : evTA D.W (TensorAlgebra.ι L s) = (s : Γ → L) := TensorAlgebra.lift_ι_apply _ _
    rw [map_mul, Pi.mul_apply, map_mul, hx, gjT_ι, D.ev0_j, map_mul, Pi.mul_apply, hev, pow_succ]
    ring

theorem ev0_j2 (Q : D.W ⊗[L] D.W) (p : Γ) :
    D.ev0 (gj2 D.jα Q p) = mulMap D.W Q p / (D.α : Γ → L) p ^ 2 := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [gj2_tmul, Pi.mul_apply, map_mul, D.ev0_j, D.ev0_j, mulMap_tmul', Pi.mul_apply]
    ring
  | add x y hx hy => rw [map_add, Pi.add_apply, map_add, hx, hy, map_add, Pi.add_apply, add_div]

theorem Φ_ι (s : D.W) : D.Φ (TensorAlgebra.ι L s) = D.Lmap s := TensorAlgebra.lift_ι_apply _ _

/-! ### The action of `A` on `M/J` -/

/-- `L_s` on `M/J`. -/
noncomputable def Lq : D.W →ₗ[L] Module.End L[X] ((Fin D.h → L[X]) ⧸ D.J) where
  toFun s := D.J.mapQ D.J (D.Lmap s) (fun _ hm => D.stab s hm)
  map_add' s t := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
    simp [Submodule.mapQ_apply]
  map_smul' c s := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
    simp [Submodule.mapQ_apply, Submodule.Quotient.mk_smul]

/-- The tensor algebra acting on `M/J`. -/
noncomputable def Tq : TensorAlgebra L D.W →ₐ[L] Module.End L[X] ((Fin D.h → L[X]) ⧸ D.J) :=
  TensorAlgebra.lift L D.Lq

theorem Tq_mk (g : TensorAlgebra L D.W) (m : Fin D.h → L[X]) :
    D.Tq g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (D.Φ g m) := by
  induction g using TensorAlgebra.induction generalizing m with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, Submodule.Quotient.mk_smul]
  | ι s =>
    rw [Tq, TensorAlgebra.lift_ι_apply, Φ_ι]
    rfl
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, hb, ha, map_mul, Module.End.mul_apply]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply,
      Submodule.Quotient.mk_add]

theorem Tq_rel ⦃x y : TensorAlgebra L D.W⦄ (h : Arel D.W x y) : D.Tq x = D.Tq y := by
  obtain ⟨Q, hQ, rfl, rfl⟩ := h
  rw [map_zero]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Tq_mk, Φ_tι2, LinearMap.zero_comp,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact D.J0_le (D.L₂_I2 hQ m)

/-- Relations of `A` act by zero modulo `J` (the module structure of Lemma `s6-quotient`). -/
theorem mem_of_A0 {g : TensorAlgebra L D.W} (hg : RingQuot.mkAlgHom L (Arel D.W) g = 0)
    (m : Fin D.h → L[X]) : D.Φ g m ∈ D.J := by
  have h := RingQuot.liftAlgHom_mkAlgHom_apply L D.Tq D.Tq_rel g
  rw [hg, map_zero] at h
  have h2 := D.Tq_mk g m
  rw [← h, LinearMap.zero_apply] at h2
  exact (Submodule.Quotient.mk_eq_zero _).1 h2.symm

/-- **Torsion.** If `f xⁿ = 0` in `A` for `x = β - b α`, then `(t - b)ⁿ f(L) m ∈ J`. -/
theorem tors (f : TensorAlgebra L D.W) (b : L) (n : ℕ)
    (hf : RingQuot.mkAlgHom L (Arel D.W) (f * TensorAlgebra.ι L (D.β - b • D.α) ^ n) = 0)
    (m : Fin D.h → L[X]) : (X - C b) ^ n • D.Φ f m ∈ D.J := by
  obtain ⟨x, hx⟩ : ∃ x : D.W, x = D.β - b • D.α := ⟨_, rfl⟩
  rw [← hx] at hf
  have base : ∀ m, D.Lmap x m - (X - C b) • m ∈ D.J := by
    intro m
    have : D.Lmap x m - (X - C b) • m =
        (D.Lmap D.β m - (X : L[X]) • m) - b • (D.Lmap D.α m - m) := by
      simp only [hx, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_smul,
        smul_sub, D.C_smul']
      abel
    rw [this]
    exact sub_mem (D.J0_le (D.Lβ_sub m)) (Submodule.smul_of_tower_mem _ b (D.J0_le (D.Lα_sub m)))
  have iter : ∀ n m, (D.Lmap x ^ n) m - (X - C b) ^ n • m ∈ D.J := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      have : (D.Lmap x ^ (n + 1)) m - (X - C b) ^ (n + 1) • m =
          D.Lmap x ((D.Lmap x ^ n) m - (X - C b) ^ n • m) +
            (D.Lmap x ((X - C b) ^ n • m) - (X - C b) • ((X - C b) ^ n • m)) := by
        rw [pow_succ', Module.End.mul_apply, pow_succ', mul_smul, LinearMap.map_sub (D.Lmap x)]
        abel
      rw [this]
      exact add_mem (D.stab x (ih m)) (base _)
  have hΦ : D.Φ f ((D.Lmap x ^ n) m) ∈ D.J := by
    have := D.mem_of_A0 hf m
    rwa [map_mul, map_pow, Module.End.mul_apply, Φ_ι] at this
  have h2 := D.Φ_J f (iter n m)
  rw [map_sub, LinearMap.map_smul] at h2
  have := sub_mem hΦ h2
  rwa [sub_sub_cancel] at this

/-! ### Counting -/

theorem Et_inj : Function.Injective D.Et := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [Et_mk] at hu
  rw [Submodule.Quotient.mk_eq_zero]
  show mulMap D.W Q = 0
  funext p
  have h := D.ev0_j2 Q p
  rw [congrFun hu p, Pi.zero_apply, map_zero, eq_comm, div_eq_zero_iff,
    or_iff_left (pow_ne_zero _ (D.hα p))] at h
  exact h

theorem v'_indep : LinearIndependent L D.v' := by
  let f : D.K →ₗ[L] (Fin D.h → L) :=
    D.bA.equivFun.toLinearMap ∘ₗ LinearMap.snd L (A2 D.W) (A2 D.W) ∘ₗ D.K.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨⟨w1, w2⟩, hw⟩ h0
    have h2 : w2 = 0 := D.bA.equivFun.injective (by simpa [f] using h0)
    subst h2
    have h1 : w1 = 0 := by
      have := LinearMap.mem_ker.1 hw
      rw [LinearMap.comp_apply, j3b_P, map_zero, mul_zero, add_zero] at this
      exact D.Et_inj (this.trans (map_zero _).symm)
    subst h1
    rfl
  have := D.bK.linearIndependent.map' f hf
  convert this using 1
  funext i
  simp [f, v', Basis.equivFun_apply]

/-- `dim 𝒦_D ≥ w` (Lemma `s6-JD`(c)): the vectors `βx - t αx` lie in `𝒦_D`. -/
theorem k_ge : finrank L D.W ≤ D.k := by
  let g : D.W →ₗ[L] A2 D.W × A2 D.W :=
    LinearMap.prod ((I2 D.W).mkQ ∘ₗ TensorProduct.mk L D.W D.W D.β)
      (-((I2 D.W).mkQ ∘ₗ TensorProduct.mk L D.W D.W D.α))
  have hgK : ∀ x, g x ∈ D.K := by
    intro x
    rw [K, LinearMap.mem_ker, LinearMap.comp_apply, j3b_P]
    show D.Et (Submodule.Quotient.mk (D.β ⊗ₜ x)) +
        D.τ * D.Et (-(Submodule.Quotient.mk (D.α ⊗ₜ x))) = 0
    rw [map_neg, Et_mk, Et_mk, gj2_tmul, gj2_tmul, D.jα_self, τ]
    ring
  let g' : D.W →ₗ[L] D.K := g.codRestrict D.K hgK
  have hinj : Function.Injective g' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h2 : (Submodule.Quotient.mk (D.α ⊗ₜ x) : A2 D.W) = 0 := by
      have := congrArg (fun z : D.K => (z : A2 D.W × A2 D.W).2) hx
      simpa [g', g] using this
    rw [Submodule.Quotient.mk_eq_zero] at h2
    have h3 : mulMap D.W (D.α ⊗ₜ x) = 0 := h2
    rw [mulMap_tmul'] at h3
    apply Subtype.ext; funext p
    have := congrFun h3 p
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (D.hα p)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **The length bound** (Proposition `s6-length`, read on `R^Γ`): if the marked points are
isolated and the jets of `A₂` fill `R` at every point, then `dim R^Γ + 3 dim 𝒦 ≤ 4h`. -/
theorem count [Module.Finite L R]
    (iso : ∀ p, ∃ (e : ℕ) (f : TensorAlgebra L D.W),
      f ∈ LinearMap.range (TensorAlgebra.ι L (M := D.W)) ^ e ∧ evTA D.W f p ≠ 0 ∧
      ∀ x : D.W, (x : Γ → L) p = 0 →
        ∃ n : ℕ, RingQuot.mkAlgHom L (Arel D.W) (f * TensorAlgebra.ι L x ^ n) = 0)
    (sep : ∀ p q, p ≠ q → ∃ z : D.W, (z : Γ → L) p = 0 ∧ (z : Γ → L) q ≠ 0)
    (hR : ∀ p, Function.Surjective fun u : A2 D.W => D.Et u p) :
    finrank L (Γ → R) + 3 * D.k ≤ 4 * D.h := by
  choose e f hfe hev hkill using iso
  let y : Γ × Fin D.h → (Fin D.h → L[X]) := fun pj => D.Φ (f pj.1) (D.ι₀ (D.bA pj.2))
  -- the jet of `f_p` vanishes off `p` ...
  have hjT0 : ∀ p q, q ≠ p → gjT D.jα (f p) q = 0 := by
    intro p q hqp
    obtain ⟨z, hzp, hzq⟩ := sep p q (Ne.symm hqp)
    obtain ⟨n, hn⟩ := hkill p z hzp
    have h0 := congrFun (gjT_A0 D.hj2 hn) q
    rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, gjT_ι] at h0
    have hu : IsUnit (D.jα z q) := D.unit _ (by rw [D.ev0_j]; exact div_ne_zero hzq (D.hα q))
    exact (hu.pow n).mul_left_eq_zero.1 h0
  -- ... and is a unit at `p`
  have hunit : ∀ p, IsUnit (gjT D.jα (f p) p) := fun p =>
    D.unit _ (by rw [D.ev0_jT (hfe p)]; exact div_ne_zero (hev p) (pow_ne_zero _ (D.hα p)))
  have hEy : ∀ p (u : A2 D.W),
      D.E (D.Φ (f p) (D.ι₀ u)) = Pi.single p (gjT D.jα (f p) p * D.Et u p) := by
    intro p u
    funext q
    rw [E_Φ, E_ι₀, Pi.mul_apply]
    by_cases hq : q = p
    · subst hq; simp
    · rw [hjT0 p q hq, zero_mul, Pi.single_eq_of_ne hq]
  -- the jets of the torsion vectors fill `R^Γ`
  have hspan : Submodule.span L (Set.range (D.E ∘ y)) = ⊤ := by
    rw [eq_top_iff]
    intro F _
    rw [← Finset.univ_sum_single F]
    refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨u, hu⟩ := hR p ((↑((hunit p).unit⁻¹) : R) * F p)
    have hF : Pi.single p (F p) = D.E (D.Φ (f p) (D.ι₀ u)) := by
      rw [hEy]
      simp only at hu
      rw [hu, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hF, ← D.bA.sum_repr u, map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul D.ι₀, LinearMap.map_smul_of_tower, map_smul D.E]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, j), rfl⟩)
  -- torsion modulo `J`
  have hy : ∀ i, ∃ φ : L[X], φ ≠ 0 ∧ φ • y i ∈
      Submodule.span L[X] (Set.range (fun i j => C (D.v i j) + X * C (D.v' i j)) ∪ D.G) := by
    rintro ⟨p, i⟩
    set b := (D.β : Γ → L) p / (D.α : Γ → L) p
    obtain ⟨n, hn⟩ := hkill p (D.β - b • D.α) (by
      simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        b]
      field_simp [D.hα p]
      ring)
    exact ⟨(X - C b) ^ n, pow_ne_zero _ (X_sub_C_ne_zero b), D.tors (f p) b n hn _⟩
  exact torsion_count (L := L) (h := D.h) (k := D.k) (ι := Γ × Fin D.h) (D := Γ → R)
    D.v D.v' D.v'_indep D.G D.G_deg D.E (fun _ hx => D.E_J hx) y hy hspan

end Data

end Castelnuovo.Q.Six
