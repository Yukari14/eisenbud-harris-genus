import Castelnuovo.QSecCost2

/-!
# Theorem Q, §7.2: Proposition `s7-cost` (eq. (27)), tensor-free

`𝒴_Q` (`Ysp`) is the space of pairs `(y, g)` with `y ∈ Y_Q`, `g = y / a` off `H`, and `𝓕_y`
killing `S W W`; `Φ` is its image in the trilinear forms on `W`. Macaulay's bound
(`macaulay`, `QSecMac.lean`) with `Q = W² / SW` gives `3 dim Φ ≤ e² + 2e`; a pair in the kernel
gives `μ = (y / ν) 1_H ⊥ Δ` (`perp_Delta`), and `Δ` has uniform columns (`uniform_Delta`).
Result (`cost`): `3 (rk Y_Q|_H + min (r, m₃)) ≤ 3 r + e² + 2 e`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace C7

/-- `dim ρ(Y) ≤ dim F(Y) + dim ρ(Y ∩ ker F)`. -/
theorem finrank_map_le_map_add {M N P : Type*} [AddCommGroup M] [Module L M]
    [FiniteDimensional L M] [AddCommGroup N] [Module L N] [FiniteDimensional L N]
    [AddCommGroup P] [Module L P] [FiniteDimensional L P]
    (Y : Submodule L M) (F : M →ₗ[L] N) (ρ : M →ₗ[L] P) :
    finrank L (Y.map ρ) ≤ finrank L (Y.map F) + finrank L ((Y ⊓ LinearMap.ker F).map ρ) := by
  have h1 := finrank_map_add_inf_ker F Y
  have h2 := finrank_map_add_inf_ker ρ Y
  have h3 := finrank_map_add_inf_ker ρ (Y ⊓ LinearMap.ker F)
  have h4 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker ρ)
    (inf_le_left : Y ⊓ LinearMap.ker F ≤ Y))
  omega

section Ev3

variable {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

/-- Coordinates of a trilinear form in a basis (the space of trilinear forms has no usable
`AddCommGroup` instance in this Mathlib version, so counting is done in coordinates). -/
noncomputable def ev3 : (V →ₗ[L] V →ₗ[L] V →ₗ[L] L) →ₗ[L]
    (Fin (finrank L V) × Fin (finrank L V) × Fin (finrank L V) → L) where
  toFun φ t := φ (Module.finBasis L V t.1) (Module.finBasis L V t.2.1) (Module.finBasis L V t.2.2)
  map_add' φ ψ := by funext t; simp
  map_smul' c φ := by funext t; simp

theorem ev3_injective : Function.Injective (ev3 (L := L) (V := V)) := by
  intro φ ψ h
  refine (Module.finBasis L V).ext fun a => (Module.finBasis L V).ext fun b =>
    (Module.finBasis L V).ext fun c => ?_
  exact congrFun h (a, b, c)

end Ev3

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H)

/-! ### The trilinear forms -/

/-- `𝓕_y` as a trilinear form on `W`. -/
noncomputable def form3 (y g : Γ → L) : ↥S.W →ₗ[L] ↥S.W →ₗ[L] ↥S.W →ₗ[L] L :=
  LinearMap.mk₂ L (fun x1 x2 : ↥S.W =>
    { toFun := fun x3 : ↥S.W => X.phi y g x1 x2 x3
      map_add' := fun a b => by rw [Submodule.coe_add, phi_add3]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, phi_smul3, RingHom.id_apply, smul_eq_mul] })
    (fun a b x2 => LinearMap.ext fun x3 => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
        phi_add1])
    (fun c a x2 => LinearMap.ext fun x3 => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul,
        phi_smul1, smul_eq_mul])
    (fun x1 a b => LinearMap.ext fun x3 => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
        phi_add2])
    (fun c x1 a => LinearMap.ext fun x3 => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul,
        phi_smul2, smul_eq_mul])

theorem form3_apply (y g : Γ → L) (x1 x2 x3 : ↥S.W) :
    X.form3 y g x1 x2 x3 = X.phi y g x1 x2 x3 := rfl

/-- `(y, g) ↦ 𝓕_y`. -/
noncomputable def formL : ((Γ → L) × (Γ → L)) →ₗ[L] (↥S.W →ₗ[L] ↥S.W →ₗ[L] ↥S.W →ₗ[L] L) where
  toFun u := X.form3 u.1 u.2
  map_add' u v := LinearMap.ext fun x1 => LinearMap.ext fun x2 => LinearMap.ext fun x3 => by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, form3_apply, phi_add_yg]
  map_smul' c u := LinearMap.ext fun x1 => LinearMap.ext fun x2 => LinearMap.ext fun x3 => by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, form3_apply, phi_smul_yg,
      RingHom.id_apply, smul_eq_mul]

theorem formL_apply (u : (Γ → L) × (Γ → L)) (x1 x2 x3 : ↥S.W) :
    X.formL u x1 x2 x3 = X.phi u.1 u.2 x1 x2 x3 := rfl

/-- `𝒴_Q`. -/
def Ysp (Q : Finset Γ) : Submodule L ((Γ → L) × (Γ → L)) where
  carrier := {u | u.1 ∈ X.F.YI X.Sf Q ∅ ∧ (∀ q ∉ H, u.2 q * X.F.a q = u.1 q) ∧
    ∀ s ∈ X.Sf, ∀ w ∈ S.W, ∀ w' ∈ S.W, X.phi u.1 u.2 s w w' = 0}
  add_mem' {u v} hu hv := ⟨Submodule.add_mem _ hu.1 hv.1, fun q hq => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, hu.2.1 q hq, hv.2.1 q hq],
    fun s hs w hw w' hw' => by
      simp only [Prod.fst_add, Prod.snd_add]
      rw [phi_add_yg, hu.2.2 s hs w hw w' hw', hv.2.2 s hs w hw w' hw', add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun q _ => by simp, fun s _ w _ w' _ => by
    simp [phi]⟩
  smul_mem' c u hu := ⟨Submodule.smul_mem _ c hu.1, fun q hq => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        hu.2.1 q hq],
    fun s hs w hw w' hw' => by
      simp only [Prod.smul_fst, Prod.smul_snd]
      rw [phi_smul_yg, hu.2.2 s hs w hw w' hw', mul_zero]⟩

/-! ### The quotient `W² / SW` -/

/-- `SW` inside `W²`. -/
abbrev N2 : Submodule L ↥(S.W ^ 2) := (X.Sf * S.W).comap (S.W ^ 2).subtype

theorem finrank_quot : finrank L (↥(S.W ^ 2) ⧸ X.N2) + finrank L (X.F.Dh X.Sf H) + S.r ≤
    S.h := by
  have h1 := Submodule.finrank_quotient_add_finrank X.N2
  have h2 : finrank L X.N2 = finrank L ↥(X.Sf * S.W) :=
    (Submodule.comapSubtypeEquivOfLe X.SfW_le).finrank_eq
  have h3 := X.finrank_SfW
  have h4 := S.finrank_W2
  unfold Setting.h
  omega

theorem mul_mem_W2 (x y : ↥S.W) : (x : Γ → L) * y ∈ S.W ^ 2 := by
  rw [pow_two]; exact Submodule.mul_mem_mul x.2 y.2

/-- `μ(x, y) = [x y] ∈ W² / SW`. -/
noncomputable def mu : ↥S.W →ₗ[L] ↥S.W →ₗ[L] (↥(S.W ^ 2) ⧸ X.N2) :=
  LinearMap.mk₂ L (fun x y => X.N2.mkQ ⟨(x : Γ → L) * y, mul_mem_W2 x y⟩)
    (fun x x' y => by
      rw [← map_add]; congr 1; apply Subtype.ext; simp [add_mul])
    (fun c x y => by
      rw [← map_smul]; congr 1; apply Subtype.ext; simp)
    (fun x y y' => by
      rw [← map_add]; congr 1; apply Subtype.ext; simp [mul_add])
    (fun c x y => by
      rw [← map_smul]; congr 1; apply Subtype.ext; simp)

theorem mu_apply (x y : ↥S.W) : X.mu x y = X.N2.mkQ ⟨(x : Γ → L) * y, mul_mem_W2 x y⟩ := rfl

/-! ### The functionals in the kernel are orthogonal to `Δ` -/

/-- `1_H / ν`. -/
noncomputable def wH : Γ → L := fun p => if p ∈ H then (X.ν p)⁻¹ else 0

/-- `(y, g) ↦ (y / ν) 1_H`. -/
noncomputable def ρ : ((Γ → L) × (Γ → L)) →ₗ[L] (Γ → L) :=
  (LinearMap.mulLeft L X.wH).comp (LinearMap.fst L (Γ → L) (Γ → L))

theorem ρ_apply (u : (Γ → L) × (Γ → L)) : X.ρ u = X.wH * u.1 := rfl

theorem map_ker_le (Q : Finset Γ) :
    (X.Ysp Q ⊓ LinearMap.ker X.formL).map X.ρ ≤ perp (Delta S.W X.ξ ⊔ LinearMap.ker (eH H)) := by
  rintro μ ⟨u, ⟨-, hker0⟩, rfl⟩
  have hker : X.formL u = 0 := hker0
  have hphi : ∀ x1 x2 x3 : ↥S.W, X.phi u.1 u.2 x1 x2 x3 = 0 := fun x1 x2 x3 => by
    rw [← formL_apply, hker]; rfl
  have hD : ∀ d ∈ Delta S.W X.ξ, ∑ p, X.ρ u p * d p = 0 := by
    refine perp_Delta S.W X.ξ (X.ρ u) (-u.2) (fun x y z => ?_)
    have e1 : ∀ p, X.ρ u p * (X.ξ p x * (y : Γ → L) p * (z : Γ → L) p +
        (x : Γ → L) p * X.ξ p y * (z : Γ → L) p + (x : Γ → L) p * (y : Γ → L) p * X.ξ p z) =
        if p ∈ H then u.1 p * (X.xi p x * (y : Γ → L) p * (z : Γ → L) p +
          (x : Γ → L) p * X.xi p y * (z : Γ → L) p + (x : Γ → L) p * (y : Γ → L) p * X.xi p z)
        else 0 := fun p => by
      rw [ρ_apply, Pi.mul_apply, wH]
      by_cases hp : p ∈ H
      · simp only [if_pos hp, X.xi_spec p x.2, X.xi_spec p y.2, X.xi_spec p z.2,
          Subtype.coe_eta]
        ring
      · simp [hp]
    rw [Finset.sum_congr rfl (fun p _ => e1 p), Finset.sum_ite_mem, Finset.univ_inter]
    have := hphi x y z
    unfold phi at this
    rw [← sub_eq_zero, ← this]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  intro v hv
  obtain ⟨d, hd, k, hk, rfl⟩ := Submodule.mem_sup.1 hv
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hD d hd, zero_add]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [ρ_apply, Pi.mul_apply, wH]
  by_cases hp : p ∈ H
  · have := congrFun (LinearMap.mem_ker.1 hk) ⟨p, hp⟩
    rw [eH_apply, Pi.zero_apply] at this
    rw [this, mul_zero]
  · simp [hp]

theorem finrank_T :
    finrank L (perp (Delta S.W X.ξ ⊔ LinearMap.ker (eH H))) + min S.r (m3 S.W X.ξ) ≤ S.r := by
  have h1 := finrank_perp_add (Delta S.W X.ξ ⊔ LinearMap.ker (eH H))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Delta S.W X.ξ) (LinearMap.ker (eH H))
  rw [inf_ker_eH] at h2
  have h4 := (eH (L := L) H).finrank_range_add_finrank_ker
  have h5 : finrank L (LinearMap.range (eH (L := L) H)) ≤ S.r := by
    have := Submodule.finrank_le (LinearMap.range (eH (L := L) H))
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, X.F.card_H] at this
  have h6 := uniform_Delta S X.hT X.ξ X.hξ H
  rw [X.F.card_H, finrank_Delta] at h6
  rw [finrank_Delta] at h2
  rw [Module.finrank_fintype_fun_eq_card] at h4
  omega

theorem rH_le_map (Y : Submodule L (Γ → L)) :
    rH H Y ≤ finrank L (Y.map (LinearMap.mulLeft L X.wH)) := by
  have h1 := finrank_map_add_inf_ker (LinearMap.mulLeft L X.wH) Y
  have h2 := rH_add H Y
  have h3 : Y ⊓ LinearMap.ker (LinearMap.mulLeft L X.wH) ≤ van Y H := by
    rintro y ⟨hy, hk⟩
    refine mem_van.2 ⟨hy, fun q hq => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hk) q
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, wH, if_pos hq, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (X.hξa q hq))
  have := Submodule.finrank_mono h3
  omega

/-- **Proposition `s7-cost`** (eq. (27)), with `min (r, m₃)` for `dim Δ_H`. -/
theorem cost {Q : Finset Γ} (hC : X.CostHyp Q) :
    3 * (rH H (X.F.YI X.Sf Q ∅) + min S.r (m3 S.W X.ξ)) ≤
      3 * S.r + (S.r + 1 + S.γ - finrank L (X.F.Dh X.Sf H)) ^ 2 +
        2 * (S.r + 1 + S.γ - finrank L (X.F.Dh X.Sf H)) := by
  set Φ := (X.Ysp Q).map X.formL with hΦ
  have hmac := macaulay (V := ↥S.W) X.mu
    (fun x y => by rw [mu_apply, mu_apply]; congr 2; exact mul_comm _ _) Φ
    (fun φ hφ x y z => by
      obtain ⟨u, -, rfl⟩ := Submodule.mem_map.1 hφ
      rw [formL_apply, formL_apply, formL_apply]
      exact ⟨X.phi_comm12 _ _ _ _ _, X.phi_comm23 _ _ _ _ _⟩)
    (fun φ hφ z => by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hφ
      have hle : X.N2 ≤ LinearMap.ker ((X.Psi u.1 u.2 z).comp (S.W ^ 2).subtype) := by
        intro f hf
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        have hf' : (f : Γ → L) ∈ X.Sf * S.W := hf
        show X.Psi u.1 u.2 z (f : Γ → L) = 0
        refine Submodule.mul_induction_on (C := fun t => X.Psi u.1 u.2 z t = 0) hf'
          (fun s hs w hw => ?_) (fun a b ha hb => ?_)
        · rw [← X.phi_eq_Psi _ _ _ (X.Sf_le hs) hw, phi_comm12, phi_comm23]
          exact hu.2.2 s hs w hw z z.2
        · rw [map_add, ha, hb, add_zero]
      refine ⟨X.N2.liftQ _ hle, fun x y => ?_⟩
      rw [mu_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, formL_apply, phi_comm23, phi_comm12]
      exact X.phi_eq_Psi _ _ _ x.2 y.2)
  have hQe := X.finrank_quot
  have hD := X.finrank_Dh_le
  have hcount := finrank_map_le_map_add (X.Ysp Q) ((ev3 (L := L) (V := ↥S.W)).comp X.formL) X.ρ
  have hk : LinearMap.ker ((ev3 (L := L) (V := ↥S.W)).comp X.formL) = LinearMap.ker X.formL := by
    ext u
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [← map_zero (ev3 (L := L) (V := ↥S.W)), (ev3_injective (L := L) (V := ↥S.W)).eq_iff]
  have hΦ' : finrank L Φ = finrank L ((X.Ysp Q).map ((ev3 (L := L) (V := ↥S.W)).comp X.formL)) := by
    rw [Submodule.map_comp]
    exact (Submodule.equivMapOfInjective _ ev3_injective Φ).finrank_eq
  rw [hk, ← hΦ'] at hcount
  have hT := Submodule.finrank_mono (X.map_ker_le Q)
  have hTr := X.finrank_T
  have hY : rH H (X.F.YI X.Sf Q ∅) ≤ finrank L ((X.Ysp Q).map X.ρ) := by
    refine (X.rH_le_map _).trans (Submodule.finrank_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, hg, hφ⟩ := X.exists_g hC hy
    exact ⟨(y, g), ⟨hy, hg, hφ⟩, rfl⟩
  set e := S.r + 1 + S.γ - finrank L (X.F.Dh X.Sf H)
  set e' := finrank L (↥(S.W ^ 2) ⧸ X.N2)
  have hee : e' ≤ e := by unfold Setting.h at hQe; omega
  have h2 : e' ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left hee 2
  omega

end Inp

end C7

end Castelnuovo.Q.Sec
