import Castelnuovo.QSecU4

/-!
# Theorem Q, §8.4: Proposition `s8-direct` in dual form

With `(g, λ) ∈ 𝒱_I` and `v` from Lemma `s8-separate`, the symmetric bilinear form on `W(-p)`
`Ψ(x, y) = ∑_{q ∉ H} x y v g / a - ∑_{q ∈ Σ} c_q D_q(x, y) - λ_p ξ_p(x) ξ_p(y)`,
`c_q = λ_q ξ_q(v) - v(q) g(q)`, `D_q(x, y) = ∑_Γ ϑ_q x y`, vanishes on `a` and on the pairs
`(b_j, b_l)` with `j ∈ I` (eq. (40)); hence it lies in `ℰ_{Σ'}`, and so does `λ_p ξ_p ⊗ ξ_p`.
This replaces the coefficient expansion (39) of the paper.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace U8

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H)

/-- `ξ_p ⊗ ξ_p` on `W(-p)` (normalized). -/
noncomputable def Bxi (p : Γ) : ↥(van S.W {p}) →ₗ[L] ↥(van S.W {p}) →ₗ[L] L :=
  LinearMap.mk₂ L (fun x y => X.xi p x * X.xi p y)
    (fun x x' y => by simp only [Submodule.coe_add, map_add]; ring)
    (fun c x y => by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Submodule.coe_add, map_add]; ring)
    (fun c x y => by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]; ring)

theorem Bxi_apply (p : Γ) (x y : ↥(van S.W {p})) :
    X.Bxi p x y = X.xi p x * X.xi p y := rfl

/-- The function `t = v g / a` off `H`. -/
noncomputable def tt (u : (Γ → L) × (Γ → L)) (v : Γ → L) : Γ → L :=
  fun q => if q ∈ H then 0 else v q * u.1 q / X.F.a q

/-- `c_q = λ_q ξ_q(v) - v(q) g(q)`. -/
noncomputable def cc (u : (Γ → L) × (Γ → L)) (v : Γ → L) (q : Γ) : L :=
  u.2 q * X.xi q v - v q * u.1 q

/-- The form `Ψ`. -/
noncomputable def Psi (p : Γ) (I : Finset Γ) (u : (Γ → L) × (Γ → L)) (v : Γ → L) :
    ↥(van S.W {p}) →ₗ[L] ↥(van S.W {p}) →ₗ[L] L :=
  intBil (van S.W {p}) (X.tt u v) -
    ∑ q ∈ H \ I, X.cc u v q • intBil (van S.W {p}) (X.th q) - u.2 p • X.Bxi p

theorem intBil_th (p q : Γ) (x y : ↥(van S.W {p})) :
    intBil (van S.W {p}) (X.th q) x y =
      X.xi q x * (y : Γ → L) q + (x : Γ → L) q * X.xi q y := by
  rw [intBil_apply, ← X.Θ_mul q (mem_van.1 x.2).1 (mem_van.1 y.2).1, Θ_apply]
  exact Finset.sum_congr rfl fun r _ => by simp only [Pi.mul_apply]; ring

theorem Psi_apply (p : Γ) (I : Finset Γ) (u : (Γ → L) × (Γ → L)) (v : Γ → L)
    (x y : ↥(van S.W {p})) :
    X.Psi p I u v x y = ∑ q, X.tt u v q * (x : Γ → L) q * (y : Γ → L) q -
      ∑ q ∈ H \ I, X.cc u v q * (X.xi q x * (y : Γ → L) q + (x : Γ → L) q * X.xi q y) -
        u.2 p * (X.xi p x * X.xi p y) := by
  simp only [Psi, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    intBil_apply, Bxi_apply]
  congr 2
  exact Finset.sum_congr rfl fun q _ => by rw [← intBil_apply, X.intBil_th]

theorem Psi_symm (p : Γ) (I : Finset Γ) (u : (Γ → L) × (Γ → L)) (v : Γ → L)
    (x y : ↥(van S.W {p})) : X.Psi p I u v x y = X.Psi p I u v y x := by
  rw [Psi_apply, Psi_apply]
  congr 2
  · exact Finset.sum_congr rfl fun q _ => by ring
  · exact Finset.sum_congr rfl fun q _ => by ring
  · ring

/-- `∑_Γ t x y` as a sum over `Hᶜ`. -/
theorem sum_tt (u : (Γ → L) × (Γ → L)) (v f : Γ → L) :
    ∑ q, X.tt u v q * f q = ∑ q ∈ Hᶜ, v q * u.1 q * f q / X.F.a q := by
  rw [← Finset.sum_compl_add_sum H, Finset.sum_eq_zero (s := H) fun q hq => by
    simp [tt, hq], add_zero]
  exact Finset.sum_congr rfl fun q hq => by
    simp only [tt, if_neg (Finset.mem_compl.1 hq)]; ring

variable {X}

theorem Psi_a {p : Γ} {I : Finset Γ} (hI : I ⊆ H) {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.VV I)
    {v : Γ → L} (hv : v ∈ X.Sf) (hvp : v p = 1) (hsep : ∀ q, q ≠ p → u.2 q * v q = 0)
    (hp : p ∈ H) (x y : ↥(van S.W {p})) (hx : (x : Γ → L) = X.F.a) : X.Psi p I u v x y = 0 := by
  have huU := X.VV_le_UU I hu
  have hyW := (mem_van.1 y.2).1
  have hvW := X.Sf_le hv
  rw [Psi_apply, hx, X.xi_a hp, one_mul]
  -- the `T` term
  have e1 : ∑ q, X.tt u v q * X.F.a q * (y : Γ → L) q =
      ∑ q ∈ Hᶜ, u.1 q * ((y : Γ → L) * v) q := by
    rw [show (fun q => X.tt u v q * X.F.a q * (y : Γ → L) q) =
      fun q => X.tt u v q * (X.F.a q * (y : Γ → L) q) from funext fun q => by ring, X.sum_tt]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := X.F.a_ne q (Finset.mem_compl.1 hq)
    simp only [Pi.mul_apply]; field_simp
  have e2 := Finset.sum_compl_add_sum H (fun q => u.1 q * ((y : Γ → L) * v) q)
  rw [int_mul huU hyW hvW] at e2
  have e3 : ∑ q, u.2 q * (X.xi q y * v q + (y : Γ → L) q * X.xi q v) =
      u.2 p * X.xi p y + ∑ q ∈ H \ I, u.2 q * (y : Γ → L) q * X.xi q v := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single p (fun q _ hqp => by
        linear_combination (X.xi q y) * hsep q hqp) (fun h => absurd (Finset.mem_univ p) h),
        hvp, mul_one]
    · rw [← Finset.sum_subset (Finset.subset_univ (H \ I)) (fun q _ hq => by
        rw [lam_zero huU hq]; ring)]
      exact Finset.sum_congr rfl fun q _ => by ring
  have e4 : ∑ q ∈ H, u.1 q * ((y : Γ → L) * v) q =
      ∑ q ∈ H \ I, u.1 q * (y : Γ → L) q * v q := by
    rw [← Finset.sum_sdiff hI, Finset.sum_eq_zero (s := I) fun q hq => by
      rw [g_zero huU hq, zero_mul], add_zero]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  have e5 : ∑ q ∈ H \ I, X.cc u v q * (X.xi q X.F.a * (y : Γ → L) q + X.F.a q * X.xi q y) =
      ∑ q ∈ H \ I, u.2 q * (y : Γ → L) q * X.xi q v - ∑ q ∈ H \ I, u.1 q * (y : Γ → L) q * v q := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqH := (Finset.mem_sdiff.1 hq).1
    rw [X.xi_a hqH, X.F.a_van q hqH, cc]; ring
  rw [e1, e5]
  rw [e3, e4] at e2
  linear_combination e2

theorem Psi_b {p : Γ} {I : Finset Γ} (hI : I ⊆ H) {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.VV I)
    {v : Γ → L} (hv : v ∈ X.Sf) (hvp : v p = 1) (hsep : ∀ q, q ≠ p → u.2 q * v q = 0)
    {j l : Γ} (hj : j ∈ I) (hl : l ∈ H) (hlj : l ≠ j) (hlp : l ≠ p)
    (x y : ↥(van S.W {p})) (hx : (x : Γ → L) = X.F.b j) (hy : (y : Γ → L) = X.F.b l) :
    X.Psi p I u v x y = 0 := by
  have huU := X.VV_le_UU I hu
  have hjH := hI hj
  rw [Psi_apply, hx, hy]
  have e1 : ∑ q, X.tt u v q * X.F.b j q * X.F.b l q =
      ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v q * u.1 q / X.F.a q := by
    rw [show (fun q => X.tt u v q * X.F.b j q * X.F.b l q) =
      fun q => X.tt u v q * (X.F.b j q * X.F.b l q) from funext fun q => by ring, X.sum_tt]
    exact Finset.sum_congr rfl fun q _ => by ring
  have e2 : ∑ q ∈ H \ I, X.cc u v q * (X.xi q (X.F.b j) * X.F.b l q + X.F.b j q * X.xi q (X.F.b l)) =
      if l ∈ H \ I then X.cc u v l * X.xi l (X.F.b j) else 0 := by
    rw [Finset.sum_congr rfl fun q hq => by
      have hq' := Finset.mem_sdiff.1 hq
      rw [X.F.b_other hjH hq'.1 (fun h => hq'.2 (h ▸ hj)), X.F.b_eval l hl q hq'.1]]
    simp only [mul_ite, mul_one, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_ite_eq']
  have e3 : u.2 p * (X.xi p (X.F.b j) * X.xi p (X.F.b l)) =
      ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * v q) := by
    rw [Finset.sum_eq_single p (fun q _ hqp => by
      linear_combination (X.xi q (X.F.b j) * X.xi q (X.F.b l)) * hsep q hqp)
      (fun h => absurd (Finset.mem_univ p) h), hvp, mul_one]
  rw [e1, X.edge hI hu hv hsep hj hl hlj hlp, e2, e3]
  split_ifs with hlS
  · rw [cc]; ring
  · have hlI : l ∈ I := by
      by_contra h; exact hlS (Finset.mem_sdiff.2 ⟨hl, h⟩)
    rw [lam_zero huU hlS, g_zero huU hlI]; ring

/-! ### The basis `a, b_l` of `W(-p)` and the conclusion -/

theorem a_memP {p : Γ} (hp : p ∈ H) : X.F.a ∈ van S.W {p} :=
  mem_van.2 ⟨X.F.a_mem, fun q hq => by rw [Finset.mem_singleton.1 hq]; exact X.F.a_van p hp⟩

theorem b_memP {p l : Γ} (hp : p ∈ H) (hl : l ∈ H.erase p) : X.F.b l ∈ van S.W {p} :=
  mem_van.2 ⟨X.F.b_mem l, fun q hq => by
    rw [Finset.mem_singleton.1 hq]
    exact X.F.b_other (Finset.mem_of_mem_erase hl) hp (Finset.ne_of_mem_erase hl).symm⟩

/-- `b_l` as an element of `W(-p)` (zero for `l ∉ H - p`). -/
noncomputable def xP (p : Γ) (hp : p ∈ H) (l : Γ) : ↥(van S.W {p}) :=
  if h : l ∈ H.erase p then ⟨X.F.b l, X.b_memP hp h⟩ else 0

theorem xP_coe {p : Γ} (hp : p ∈ H) {l : Γ} (hl : l ∈ H.erase p) :
    (X.xP p hp l : Γ → L) = X.F.b l := by
  simp [xP, hl]

theorem xP_eval {p : Γ} (hp : p ∈ H) {i l : Γ} (hi : i ∈ H.erase p) (hl : l ∈ H.erase p) :
    (X.xP p hp i : Γ → L) l = if i = l then 1 else 0 := by
  rw [X.xP_coe hp hi, X.F.b_eval i (Finset.mem_of_mem_erase hi) l (Finset.mem_of_mem_erase hl)]
  simp only [eq_comm]

theorem decP {p : Γ} (hp : p ∈ H) (y : ↥(van S.W {p})) :
    ∃ c : L, y = c • (⟨X.F.a, X.a_memP hp⟩ : ↥(van S.W {p})) +
      ∑ l ∈ H.erase p, (y : Γ → L) l • X.xP p hp l := by
  obtain ⟨c, hc⟩ := X.F.decomp X.hs (mem_van.1 y.2).1
  refine ⟨c, Subtype.ext ?_⟩
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
  conv_lhs => rw [hc]
  congr 1
  rw [← Finset.sum_erase (a := p) H (by
    rw [(mem_van.1 y.2).2 p (Finset.mem_singleton_self p), zero_smul])]
  exact Finset.sum_congr rfl fun l hl => by rw [Submodule.coe_smul, X.xP_coe hp hl]

theorem ppForm_diag_mem (P : Submodule L (Γ → L)) (A : Finset Γ) (l : Γ) :
    ppForm P l l ∈ EA P A := by
  have : ppForm P l l = intBil P (Pi.single l 2) := by
    ext x y
    rw [ppForm_apply, intBil_apply]
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [this]; exact intForms_le_EX P _ (intBil_mem P _)

variable (X)

/-- **Proposition `s8-direct`** (dual form). -/
theorem direct [CharZero L] {p : Γ} {I : Finset Γ} (hp : p ∈ H) (hI : I ⊆ H) (hpI : p ∉ I)
    (hcard : I.card = X.s) :
    sqForm S.W (X.ξ p) p ∈ EA (van S.W {p}) (H \ insert p I) := by
  obtain ⟨u, hu, v, hv, hup, hvp, hsep⟩ := X.separate hp hI hpI hcard
  set A := H.erase p with hA
  set aP : ↥(van S.W {p}) := ⟨X.F.a, X.a_memP hp⟩ with haP
  set Ψ := X.Psi p I u v with hΨ
  have hΨa : ∀ w, Ψ aP w = 0 := fun w => Psi_a hI hu hv hvp hsep hp aP w rfl
  have hΨa' : ∀ w, Ψ w aP = 0 := fun w => by rw [hΨ, Psi_symm]; exact hΨa w
  have hΨb : ∀ j ∈ I, ∀ l ∈ A, l ≠ j → Ψ (X.xP p hp j) (X.xP p hp l) = 0 := by
    intro j hj l hl hlj
    have hjA : j ∈ A := Finset.mem_erase.2 ⟨fun h => hpI (h ▸ hj), hI hj⟩
    exact Psi_b hI hu hv hvp hsep hj (Finset.mem_of_mem_erase hl) hlj
      (Finset.ne_of_mem_erase hl) _ _ (X.xP_coe hp hjA) (X.xP_coe hp hl)
  set Q := ∑ l ∈ A, ∑ m ∈ A, ((2 : L)⁻¹ * Ψ (X.xP p hp l) (X.xP p hp m)) • ppForm (van S.W {p}) l m
    with hQ
  -- `Q ∈ ℰ_{Σ'}`
  have hQmem : Q ∈ EA (van S.W {p}) (H \ insert p I) := by
    refine Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun m hm => ?_
    by_cases hlm : l = m
    · subst hlm; exact Submodule.smul_mem _ _ (ppForm_diag_mem (van S.W {p}) _ l)
    by_cases hlI : l ∈ I
    · rw [hΨb l hlI m hm (Ne.symm hlm), mul_zero, zero_smul]; exact Submodule.zero_mem _
    by_cases hmI : m ∈ I
    · rw [hΨ, Psi_symm, ← hΨ, hΨb m hmI l hl hlm, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    have hl' : l ∈ H \ insert p I := Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hl,
      by rw [Finset.mem_insert]; push_neg; exact ⟨Finset.ne_of_mem_erase hl, hlI⟩⟩
    have hm' : m ∈ H \ insert p I := Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hm,
      by rw [Finset.mem_insert]; push_neg; exact ⟨Finset.ne_of_mem_erase hm, hmI⟩⟩
    exact Submodule.smul_mem _ _ (pol_mem_EA' (van S.W {p}) hl' hm' (ppForm (van S.W {p}) l m) (fun x y => rfl))
  -- `Ψ = Q`
  have hQa : ∀ w, Q aP w = 0 := by
    intro w
    simp only [hQ, LinearMap.sum_apply, LinearMap.smul_apply, ppForm_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun m hm => by
      rw [show (aP : Γ → L) = X.F.a from rfl, X.F.a_van l (Finset.mem_of_mem_erase hl),
        X.F.a_van m (Finset.mem_of_mem_erase hm)]; ring
  have hQa' : ∀ w, Q w aP = 0 := by
    intro w
    simp only [hQ, LinearMap.sum_apply, LinearMap.smul_apply, ppForm_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun m hm => by
      rw [show (aP : Γ → L) = X.F.a from rfl, X.F.a_van l (Finset.mem_of_mem_erase hl),
        X.F.a_van m (Finset.mem_of_mem_erase hm)]; ring
  have hQx : ∀ i ∈ A, ∀ j ∈ A, Q (X.xP p hp i) (X.xP p hp j) =
      (2 : L)⁻¹ * Ψ (X.xP p hp i) (X.xP p hp j) + (2 : L)⁻¹ * Ψ (X.xP p hp j) (X.xP p hp i) := by
    intro i hi j hj
    simp only [hQ, LinearMap.sum_apply, LinearMap.smul_apply, ppForm_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun m hm => by
      rw [X.xP_eval hp hi hl, X.xP_eval hp hj hm, X.xP_eval hp hi hm, X.xP_eval hp hj hl]]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq, hi, hj]
  have hR : Ψ - Q = 0 := by
    refine bil_eq_zero (X.decP hp) _ (fun w => ?_) (fun w => ?_) (fun i hi j hj => ?_)
    · simp only [LinearMap.sub_apply]
      exact sub_eq_zero.2 ((hΨa w).trans (hQa w).symm)
    · simp only [LinearMap.sub_apply]
      exact sub_eq_zero.2 ((hΨa' w).trans (hQa' w).symm)
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, hQx i hi j hj, hΨ, Psi_symm X p I u v
        (X.xP p hp j)]
      have h2 : (2 : L) ≠ 0 := two_ne_zero
      field_simp; ring
  have hΨmem : Ψ ∈ EA (van S.W {p}) (H \ insert p I) := by
    rw [show Ψ = Q from sub_eq_zero.1 hR]; exact hQmem
  -- `λ_p ξ_p ⊗ ξ_p ∈ ℰ_{Σ'}`
  have hB : u.2 p • X.Bxi p = intBil (van S.W {p}) (X.tt u v) +
      (-1 : L) • ∑ q ∈ H \ I, X.cc u v q • intBil (van S.W {p}) (X.th q) + (-1 : L) • Ψ := by
    ext x y
    simp only [hΨ, Psi, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  have h1 : intBil (van S.W {p}) (X.tt u v) ∈ EA (van S.W {p}) (H \ insert p I) :=
    intForms_le_EX _ _ (intBil_mem _ _)
  have h2 : ∑ q ∈ H \ I, X.cc u v q • intBil (van S.W {p}) (X.th q) ∈
      EA (van S.W {p}) (H \ insert p I) :=
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (intForms_le_EX _ _ (intBil_mem _ _))
  have hBmem : u.2 p • X.Bxi p ∈ EA (van S.W {p}) (H \ insert p I) := by
    rw [hB]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ hΨmem)
  have hν : X.ν p ≠ 0 := X.hξa p hp
  have hsq : sqForm S.W (X.ξ p) p = (X.ν p ^ 2 * (u.2 p)⁻¹) • (u.2 p • X.Bxi p) := by
    ext x y
    have hx : X.ξ p (vanIncl S.W p x) = X.ν p * X.xi p x := by
      rw [X.xi_spec p (mem_van.1 x.2).1, mul_inv_cancel_left₀ hν]; rfl
    have hy : X.ξ p (vanIncl S.W p y) = X.ν p * X.xi p y := by
      rw [X.xi_spec p (mem_van.1 y.2).1, mul_inv_cancel_left₀ hν]; rfl
    simp only [sqForm, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
      hx, hy, LinearMap.smul_apply, smul_eq_mul, Bxi_apply]
    field_simp
  rw [hsq]
  exact Submodule.smul_mem _ _ hBmem

end Inp

end U8

end Castelnuovo.Q.Sec
