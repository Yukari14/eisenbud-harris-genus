import Castelnuovo.PtsCAlg
import Castelnuovo.TangentDefs

/-!
# Theorem `pts`, case (C): the cotangent space at a point from the tangent dimension

`exists_cotangent`: let `v` be a configuration of points in `Ω^{n+1}` (char `≠ 2`) whose quadratic
base scheme has tangent space of dimension `≤ 2` at `v i` (`tang`, Lemma `tangent`), with
`v i 0 = 1`. For a map `φ : Ω[X₀,…,Xₙ] → K` killing `X₀ - 1` and every quadric through the points,
and injective on linear forms, there is `t` vanishing at `v i` with `φ t ≠ 0` such that the maximal
ideal of `v i` is contained in `(t) + 𝔪² + ker φ`.
-/

namespace Castelnuovo.PtsC

open MvPolynomial Module

section Taylor

variable {Ω : Type*} [Field Ω] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `Y m = X m - v m`. -/
noncomputable def Yv (v : σ → Ω) (m : σ) : MvPolynomial σ Ω := X m - C (v m)

theorem eval_Yv (v : σ → Ω) (m : σ) : eval v (Yv v m) = 0 := by simp [Yv]

theorem Yv_mem (v : σ → Ω) (m : σ) : Yv v m ∈ RingHom.ker (eval v) := eval_Yv v m

/-- The remainder of the first-order Taylor expansion at `v`. -/
noncomputable def taylorRest (v : σ → Ω) (f : MvPolynomial σ Ω) : MvPolynomial σ Ω :=
  f - C (eval v f) - ∑ m, C (eval v (pderiv m f)) * Yv v m

theorem taylorRest_mem (v : σ → Ω) (f : MvPolynomial σ Ω) :
    taylorRest v f ∈ RingHom.ker (eval v) ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [taylorRest, pderiv_C]
  | add p q hp hq =>
    have : taylorRest v (p + q) = taylorRest v p + taylorRest v q := by
      simp only [taylorRest, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    set S := ∑ m, C (eval v (pderiv m p)) * Yv v m with hS
    have hsum : ∑ m, C (eval v (pderiv m (p * X i))) * Yv v m =
        C (v i) * S + C (eval v p) * Yv v i := by
      have h1 : ∀ m, C (eval v (pderiv m (p * X i))) * Yv v m =
          C (v i) * (C (eval v (pderiv m p)) * Yv v m) +
            (if m = i then C (eval v p) * Yv v i else 0) := by
        intro m
        rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, eval_X]
        by_cases hm : m = i
        · subst hm; simp [Pi.single_apply]; ring
        · simp [Pi.single_apply, Ne.symm hm, hm]; ring
      rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
    have : taylorRest v (p * X i) = taylorRest v p * X i + S * Yv v i := by
      simp only [taylorRest]
      rw [hsum, ← hS]
      simp only [map_mul, eval_X, Yv]
      ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul
      (Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Yv_mem v m)) (Yv_mem v i)

theorem eq_taylor (v : σ → Ω) (f : MvPolynomial σ Ω) :
    f = C (eval v f) + ∑ m, C (eval v (pderiv m f)) * Yv v m + taylorRest v f := by
  simp only [taylorRest]; ring

end Taylor

section Quad

variable {Ω : Type*} [Field Ω] {n : ℕ}

/-- Half the polar form on basis vectors. -/
noncomputable def bq (q : QuadraticForm Ω (Fin (n + 1) → Ω)) (a b : Fin (n + 1)) : Ω :=
  QuadraticMap.polar q (Pi.single a 1) (Pi.single b 1) / 2

/-- The polynomial of a quadratic form. -/
noncomputable def quadPoly (q : QuadraticForm Ω (Fin (n + 1) → Ω)) :
    MvPolynomial (Fin (n + 1)) Ω :=
  ∑ a, ∑ b, C (bq q a b) * X a * X b

theorem bq_comm (q : QuadraticForm Ω (Fin (n + 1) → Ω)) (a b : Fin (n + 1)) :
    bq q a b = bq q b a := by
  simp only [bq, QuadraticMap.polar_comm]

theorem polar_expand (q : QuadraticForm Ω (Fin (n + 1) → Ω)) (x y : Fin (n + 1) → Ω) :
    QuadraticMap.polar q x y =
      ∑ a, ∑ b, x a * y b * QuadraticMap.polar q (Pi.single a 1) (Pi.single b 1) := by
  have hx : x = ∑ a, x a • (Pi.single a 1 : Fin (n + 1) → Ω) := by
    ext j; simp [Pi.single_apply]
  have hy : y = ∑ b, y b • (Pi.single b 1 : Fin (n + 1) → Ω) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx, hy, ← QuadraticMap.polarBilin_apply_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  first | ring1 | (rw [QuadraticMap.polar_comm]; ring1)

theorem eval_quadPoly (h2 : (2 : Ω) ≠ 0) (q : QuadraticForm Ω (Fin (n + 1) → Ω))
    (x : Fin (n + 1) → Ω) : eval x (quadPoly q) = q x := by
  have h := polar_expand q x x
  rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
  have : q x = (∑ a, ∑ b, x a * x b * QuadraticMap.polar q (Pi.single a 1) (Pi.single b 1)) / 2 := by
    rw [← h]; field_simp
  rw [this, Finset.sum_div]
  simp only [quadPoly, map_sum, map_mul, eval_C, eval_X, bq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem polar_single (h2 : (2 : Ω) ≠ 0) (q : QuadraticForm Ω (Fin (n + 1) → Ω))
    (w : Fin (n + 1) → Ω) (b : Fin (n + 1)) :
    QuadraticMap.polar q w (Pi.single b 1) = ∑ a, (bq q a b + bq q b a) * w a := by
  rw [polar_expand]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [Pi.single_apply, hc]) (by simp),
    ← bq_comm q a b]
  simp only [bq, Pi.single_eq_same, mul_one]
  field_simp
  ring

end Quad

section Cotangent

variable {Ω : Type*} [Field Ω] {n : ℕ}

/-- The linear polynomial of a functional, centred at `v`. -/
noncomputable def dif (v : Fin (n + 1) → Ω) (ℓ : Module.Dual Ω (Fin (n + 1) → Ω)) :
    MvPolynomial (Fin (n + 1)) Ω :=
  ∑ m, C (ℓ (Pi.single m 1)) * Yv v m

theorem dif_add (v : Fin (n + 1) → Ω) (ℓ ℓ' : Module.Dual Ω (Fin (n + 1) → Ω)) :
    dif v (ℓ + ℓ') = dif v ℓ + dif v ℓ' := by
  simp only [dif, LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem dif_smul (v : Fin (n + 1) → Ω) (c : Ω) (ℓ : Module.Dual Ω (Fin (n + 1) → Ω)) :
    dif v (c • ℓ) = C c * dif v ℓ := by
  simp only [dif, LinearMap.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem dif_proj (v : Fin (n + 1) → Ω) (m : Fin (n + 1)) :
    dif v (LinearMap.proj m) = Yv v m := by
  simp only [dif, LinearMap.proj_apply]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ m) h

theorem eval_dif (v : Fin (n + 1) → Ω) (ℓ : Module.Dual Ω (Fin (n + 1) → Ω)) :
    eval v (dif v ℓ) = 0 := by
  simp [dif, eval_Yv]

theorem dif_mem (v : Fin (n + 1) → Ω) (ℓ : Module.Dual Ω (Fin (n + 1) → Ω)) :
    dif v ℓ ∈ RingHom.ker (eval v) := eval_dif v ℓ

theorem dif_eq (v : Fin (n + 1) → Ω) (ℓ : Module.Dual Ω (Fin (n + 1) → Ω)) :
    dif v ℓ = ∑ m, C (ℓ (Pi.single m 1)) * X m - C (ℓ v) := by
  have hv : ℓ v = ∑ m, ℓ (Pi.single m 1) * v m := by
    have : v = ∑ m, v m • (Pi.single m 1 : Fin (n + 1) → Ω) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hv, map_sum]
  simp only [dif, Yv, mul_sub, Finset.sum_sub_distrib, map_mul]

theorem quadPoly_taylor (h2 : (2 : Ω) ≠ 0) (q : QuadraticForm Ω (Fin (n + 1) → Ω))
    (w : Fin (n + 1) → Ω) :
    quadPoly q = C (q w) + dif w (QuadraticMap.polarBilin q w) +
      ∑ a, ∑ b, C (bq q a b) * Yv w a * Yv w b := by
  have hX : ∀ a, (X a : MvPolynomial (Fin (n + 1)) Ω) = Yv w a + C (w a) := fun a => by
    simp [Yv]
  have e1 : quadPoly q = ∑ a, ∑ b, (C (bq q a b) * Yv w a * Yv w b +
      C (bq q a b) * C (w b) * Yv w a + C (bq q a b) * C (w a) * Yv w b +
      C (bq q a b * w a * w b)) := by
    unfold quadPoly
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hX a, hX b, map_mul, map_mul]; ring
  have e2 : (C (q w) : MvPolynomial (Fin (n + 1)) Ω) = ∑ a, ∑ b, C (bq q a b * w a * w b) := by
    rw [← eval_quadPoly h2 q w]
    simp only [quadPoly, map_sum, map_mul, eval_C, eval_X]
  have e3 : dif w (QuadraticMap.polarBilin q w) = ∑ a, ∑ b, (C (bq q a b) * C (w b) * Yv w a +
      C (bq q a b) * C (w a) * Yv w b) := by
    unfold dif
    have : ∀ b, C ((QuadraticMap.polarBilin q w) (Pi.single b 1)) * Yv w b =
        ∑ a, (C (bq q a b) * C (w a) * Yv w b + C (bq q b a) * C (w a) * Yv w b) := by
      intro b
      rw [QuadraticMap.polarBilin_apply_apply, polar_single h2, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_add]; ring
    rw [Finset.sum_congr rfl fun b _ => this b]
    simp only [Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_comm
  rw [e1, e3, e2]
  simp only [Finset.sum_add_distrib]
  abel

variable {K : Type*} [Field K] (κ : Ω →+* K)

/-- **The cotangent space from the tangent dimension.** -/
theorem exists_cotangent (h2 : (2 : Ω) ≠ 0) (hn : 1 ≤ n) {ι : Type*} (v : ι → Fin (n + 1) → Ω)
    (i : ι) (hv0 : v i 0 = 1) (htang : finrank Ω (tang Ω v i) ≤ 2)
    (φ : MvPolynomial (Fin (n + 1)) Ω →+* K) (hφC : ∀ c, φ (C c) = κ c)
    (hq : ∀ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) → φ (quadPoly q) = 0)
    (h0 : φ (X 0) = 1) (hlin : ∀ c : Fin (n + 1) → Ω, φ (∑ m, C (c m) * X m) = 0 → c = 0) :
    ∃ t, eval (v i) t = 0 ∧
      RingHom.ker (eval (v i)) ≤ Ideal.span {t} ⊔ RingHom.ker (eval (v i)) ^ 2 ⊔ RingHom.ker φ ∧
      φ t ≠ 0 := by
  classical
  set w := v i with hw
  set m := RingHom.ker (eval w) with hm
  set E : Ideal (MvPolynomial (Fin (n + 1)) Ω) := m ^ 2 ⊔ RingHom.ker φ with hE
  -- reduction: it suffices that every `Y_m` lies in `(t) + E`
  have hred : ∀ t : MvPolynomial (Fin (n + 1)) Ω, (∀ j, Yv w j ∈ Ideal.span {t} ⊔ E) →
      m ≤ Ideal.span {t} ⊔ m ^ 2 ⊔ RingHom.ker φ := by
    intro t hY f hf
    have hf0 : eval w f = 0 := hf
    rw [eq_taylor w f, hf0, map_zero, zero_add, sup_assoc]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hY j)) ?_
    exact Ideal.mem_sup_right (Ideal.mem_sup_left (taylorRest_mem w f))
  -- the differentials of the equations
  let Sq : Set (Module.Dual Ω (Fin (n + 1) → Ω)) :=
    {ℓ | ∃ q : QuadraticForm Ω (Fin (n + 1) → Ω), (∀ s, q (v s) = 0) ∧
      ℓ = QuadraticMap.polarBilin q w}
  let D : Submodule Ω (Module.Dual Ω (Fin (n + 1) → Ω)) :=
    Submodule.span Ω (Sq ∪ {LinearMap.proj 0})
  have hD : ∀ ℓ ∈ D, dif w ℓ ∈ E := by
    intro ℓ hℓ
    induction hℓ using Submodule.span_induction with
    | mem ℓ hℓ =>
      rcases hℓ with ⟨q, hqv, rfl⟩ | hℓ
      · have hqw : q w = 0 := hqv i
        have e3 := quadPoly_taylor h2 q w
        rw [hqw, map_zero, zero_add] at e3
        have e4 : dif w (QuadraticMap.polarBilin q w) =
            quadPoly q - ∑ a, ∑ b, C (bq q a b) * Yv w a * Yv w b := by
          rw [e3]; ring
        rw [e4]
        refine Ideal.sub_mem _ (Ideal.mem_sup_right (hq q hqv)) (Ideal.mem_sup_left ?_)
        refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
        rw [pow_two, mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Yv_mem w a) (Yv_mem w b))
      · rw [Set.mem_singleton_iff] at hℓ
        rw [hℓ, dif_proj]
        refine Ideal.mem_sup_right ?_
        show φ (X 0 - C (w 0)) = 0
        rw [map_sub, h0]
        show 1 - φ (C (w 0)) = 0
        rw [hv0, map_one, map_one, sub_self]
    | zero =>
      have : dif w 0 = 0 := by simp [dif]
      rw [this]; exact Ideal.zero_mem _
    | add ℓ ℓ' _ _ h h' => rw [dif_add]; exact Ideal.add_mem _ h h'
    | smul c ℓ _ h => rw [dif_smul]; exact Ideal.mul_mem_left _ _ h
  -- `dim D ≥ n`
  have hcoann : D.dualCoannihilator ≤ tang Ω v i ⊓ LinearMap.ker (LinearMap.proj 0) := by
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    refine ⟨fun q hqv => ?_, ?_⟩
    · have := hx _ (Submodule.subset_span (Or.inl ⟨q, hqv, rfl⟩))
      simpa using this
    · have := hx _ (Submodule.subset_span (Or.inr rfl))
      simpa using this
  have hwt : w ∈ tang Ω v i := by
    intro q hqv
    rw [QuadraticMap.polar_self, hqv i, smul_zero]
  have hlt : tang Ω v i ⊓ LinearMap.ker (LinearMap.proj 0) < tang Ω v i := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : w ∈ tang Ω v i ⊓ LinearMap.ker (LinearMap.proj (R := Ω) (φ := fun _ => Ω) 0) :=
      by rw [h]; exact hwt
    have h1 := (Submodule.mem_inf.mp this).2
    rw [LinearMap.mem_ker, LinearMap.proj_apply, hv0] at h1
    exact one_ne_zero h1
  have hfin1 := Submodule.finrank_lt_finrank_of_lt hlt
  have hfin2 := Submodule.finrank_mono hcoann
  have hfin3 := Subspace.finrank_add_finrank_dualCoannihilator_eq D
  rw [Module.finrank_fin_fun] at hfin3
  by_cases hDtop : D = ⊤
  · -- every `Y_j` is in `E`
    have hY : ∀ j, Yv w j ∈ E := fun j => by
      rw [← dif_proj]; exact hD _ (hDtop ▸ Submodule.mem_top)
    have h1 : (1 : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine ⟨Yv w 1, eval_Yv w 1, hred _ fun j => Ideal.mem_sup_right (hY j), fun h => ?_⟩
    have hs : ∀ a : Fin (n + 1),
        (∑ j, C ((Pi.single a 1 : Fin (n + 1) → Ω) j) * X j : MvPolynomial (Fin (n + 1)) Ω) =
          X a := by
      intro a
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp
    have hc := hlin (Pi.single 1 1 - w 1 • Pi.single 0 1) (by
      have e : (∑ j, C ((Pi.single 1 1 - w 1 • Pi.single 0 1 : Fin (n + 1) → Ω) j) * X j) =
          X 1 - C (w 1) * X 0 := by
        have : ∀ j, C ((Pi.single 1 1 - w 1 • Pi.single 0 1 : Fin (n + 1) → Ω) j) * X j =
            C ((Pi.single 1 1 : Fin (n + 1) → Ω) j) * X j -
              C (w 1) * (C ((Pi.single 0 1 : Fin (n + 1) → Ω) j) * X j) := by
          intro j
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]; ring
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hs, hs]
      rw [e, map_sub, map_mul, h0, mul_one, hφC]
      have : φ (Yv w 1) = φ (X 1) - κ (w 1) := by
        rw [Yv, map_sub, hφC]
      rw [← this, h])
    have := congrFun hc 1
    simp [Pi.single_apply, h1] at this
  · obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ D := by
      by_contra hcon; push_neg at hcon; exact hDtop (eq_top_iff.mpr fun x _ => hcon x)
    have hsup : D ⊔ Submodule.span Ω {τ} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hlt2 : D < D ⊔ Submodule.span Ω {τ} :=
        lt_of_le_of_ne le_sup_left fun h => hτ (h ▸ Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self τ))
      have := Submodule.finrank_lt_finrank_of_lt hlt2
      have hle := Submodule.finrank_le (D ⊔ Submodule.span Ω {τ})
      rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hle ⊢
      omega
    refine ⟨dif w τ, eval_dif w τ, hred _ fun j => ?_, fun hφt => ?_⟩
    · have hj : (LinearMap.proj j : Module.Dual Ω (Fin (n + 1) → Ω)) ∈
          D ⊔ Submodule.span Ω {τ} := hsup ▸ Submodule.mem_top
      obtain ⟨d, hd, e, he, hde⟩ := Submodule.mem_sup.mp hj
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he
      rw [← dif_proj, ← hde, dif_add, dif_smul]
      exact Ideal.add_mem _ (Ideal.mem_sup_right (hD d hd)) (Ideal.mem_sup_left
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    · -- `τ` would be a multiple of `X₀`
      have hc := hlin (fun j => τ (Pi.single j 1) - if j = 0 then τ w else 0) (by
        have e : (∑ j, C (τ (Pi.single j 1) - if j = 0 then τ w else 0) * X j) =
            dif w τ + C (τ w) * (1 - X 0) := by
          rw [dif_eq]
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          simp [apply_ite C, ite_mul, Finset.sum_ite_eq']
          ring
        rw [e, map_add, hφt, map_mul, map_sub, h0, map_one, sub_self, mul_zero, add_zero])
      apply hτ
      have : τ = τ w • (LinearMap.proj 0 : Module.Dual Ω (Fin (n + 1) → Ω)) := by
        refine (Pi.basisFun Ω (Fin (n + 1))).ext fun j => ?_
        rw [Pi.basisFun_apply]
        have := congrFun hc j
        simp only [Pi.zero_apply, sub_eq_zero] at this
        rw [this]
        simp [Pi.single_apply, eq_comm]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

end Cotangent

end Castelnuovo.PtsC
