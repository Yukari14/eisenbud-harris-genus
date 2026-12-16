import Castelnuovo.QSecBasic

/-!
# Theorem Q, §§7–8: tangent vectors and the derivative space `Δ` of the cubics through `Γ`

Source: `sec8.tex` Lemma `s8-t` (eq. (34)); `sec7.tex` §7.2 (the space `Δ` of derivative vectors and
its uniform columns, used in the proof of Proposition `s7-cost`); `sec6.tex` §6.2 (definition of
`m₃`).

* `tangent_iff` — Lemma `s8-t`: `ξ` is tangent at `q` iff some `ϑ` represents the derivative
  `xy ↦ ξ(x) y(q) + x(q) ξ(y)` as `∑_Γ ϑ x y`.
* `Delta` — the image of `I₃(Γ)` under `F ↦ (∂_{ξ_p} F)_p`; `m3 = dim Delta`.
* `perp_Delta` — a functional `μ` for which `∑_p μ_p ∂_{ξ_p}(xyz)` is `Γ`-integral annihilates `Δ`.
* `uniform_Delta` — `Δ` has uniform columns on `Γ`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule TensorProduct

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-! ### Factoring a functional through a linear map to `L^Γ` -/

/-- A functional whose kernel contains `ker f` is `m ↦ ∑ t · f m` for some `t`. -/
theorem exists_dot_of_ker_le {M : Type*} [AddCommMonoid M] [Module L M]
    (f : M →ₗ[L] (Γ → L)) (φ : M →ₗ[L] L) (h : LinearMap.ker f ≤ LinearMap.ker φ) :
    ∃ t : Γ → L, ∀ m, φ m = ∑ p, t p * f m p := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup L
  let φ' : (M ⧸ LinearMap.ker f) →ₗ[L] L := (LinearMap.ker f).liftQ φ h
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (φ'.comp f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨fun p => ψ (fun j => if p = j then 1 else 0), fun m => ?_⟩
  have h1 : φ m = ψ (f m) := by
    have := congrArg (fun k => k ⟨f m, LinearMap.mem_range_self f m⟩) hψ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image] at this
    rw [this]; rfl
  rw [h1, LinearMap.pi_apply_eq_sum_univ ψ (f m)]
  exact Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul, mul_comm]

theorem deriv_tmul (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) (q : Γ) (x y : W) :
    deriv W ξ q (x ⊗ₜ y) = (x : Γ → L) q * ξ y + ξ x * (y : Γ → L) q := by
  simp [deriv, ev]

theorem mulMap_tmul (W : Submodule L (Γ → L)) (x y : W) :
    mulMap W (x ⊗ₜ y) = (x : Γ → L) * (y : Γ → L) := by
  simp [mulMap]

/-- **Lemma `s8-t`**. -/
theorem tangent_iff (W : Submodule L (Γ → L)) (ξ : Module.Dual L W) (q : Γ) :
    ξ ∈ tangent W q ↔ ∃ ϑ : Γ → L, ∀ x y : W,
      ∑ p, ϑ p * (x : Γ → L) p * (y : Γ → L) p = ξ x * (y : Γ → L) q + (x : Γ → L) q * ξ y := by
  constructor
  · intro hξ
    obtain ⟨t, ht⟩ := exists_dot_of_ker_le (mulMap W) (deriv W ξ q) (fun G (hG : G ∈ LinearMap.ker (mulMap W)) => LinearMap.mem_ker.2 (hξ G hG))
    refine ⟨t, fun x y => ?_⟩
    have := ht (x ⊗ₜ y)
    rw [deriv_tmul, mulMap_tmul] at this
    simp only [Pi.mul_apply] at this
    simp_rw [mul_assoc]
    rw [← this]; ring
  · rintro ⟨ϑ, hϑ⟩ G hG
    have e : deriv W ξ q = (dotMap ϑ).comp (mulMap W) := by
      apply TensorProduct.ext'; intro x y
      rw [LinearMap.comp_apply, deriv_tmul, mulMap_tmul, dotMap_apply]
      simp only [Pi.mul_apply]
      simp_rw [← mul_assoc]
      rw [hϑ]; ring
    rw [e, LinearMap.comp_apply, LinearMap.mem_ker.1 hG, map_zero]

/-- The derivative vectors of the cubics through `Γ`. -/
noncomputable def Delta (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) :
    Submodule L (Γ → L) :=
  LinearMap.range ((LinearMap.pi fun p => deriv3 W (ξ p) p).comp (I3 W).subtype)

theorem finrank_Delta (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) :
    finrank L (Delta W ξ) = m3 W ξ := rfl

/-! ### The functionals `μ ↦ ∑_p μ_p ∂_{ξ_p}` on pure cubics -/

/-- `∑_p μ_p ∂_{ξ_p}(xyz)`. -/
def dsum (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) (μ : Γ → L) (x y z : W) : L :=
  ∑ p, μ p * (ξ p x * (y : Γ → L) p * (z : Γ → L) p +
        (x : Γ → L) p * ξ p y * (z : Γ → L) p + (x : Γ → L) p * (y : Γ → L) p * ξ p z)

/-- `∑_Γ t x y z`. -/
def tsum (W : Submodule L (Γ → L)) (t : Γ → L) (x y z : W) : L :=
  ∑ p, t p * (x : Γ → L) p * (y : Γ → L) p * (z : Γ → L) p

theorem deriv3_tmul (W : Submodule L (Γ → L)) (η : Module.Dual L W) (p : Γ) (x y z : W) :
    deriv3 W η p ((x ⊗ₜ y) ⊗ₜ z) = η x * (y : Γ → L) p * (z : Γ → L) p +
        (x : Γ → L) p * η y * (z : Γ → L) p + (x : Γ → L) p * (y : Γ → L) p * η z := by
  simp only [deriv3, TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', deriv_tmul]
  simp [ev]; ring

theorem mulMap3_tmul (W : Submodule L (Γ → L)) (x y z : W) :
    mulMap3 W ((x ⊗ₜ y) ⊗ₜ z) = (x : Γ → L) * (y : Γ → L) * (z : Γ → L) := by
  simp [mulMap3, mulMap_tmul]

theorem sumD_tmul (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) (μ : Γ → L) (x y z : W) :
    (∑ p, μ p • deriv3 W (ξ p) p) ((x ⊗ₜ y) ⊗ₜ z) = dsum W ξ μ x y z := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    deriv3_tmul, dsum]

theorem dot_mulMap3_tmul (W : Submodule L (Γ → L)) (t : Γ → L) (x y z : W) :
    dotMap t (mulMap3 W ((x ⊗ₜ y) ⊗ₜ z)) = tsum W t x y z := by
  simp only [dotMap_apply, mulMap3_tmul, Pi.mul_apply, tsum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Tensor-free description of the annihilator of `Δ`. -/
def FF (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) : Set (Γ → L) :=
  {μ | ∃ t : Γ → L, ∀ x y z : W, dsum W ξ μ x y z = tsum W t x y z}

theorem sumD_eq_of_mem_FF (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) (μ t : Γ → L)
    (h : ∀ x y z : W, dsum W ξ μ x y z = tsum W t x y z) :
    (∑ p, μ p • deriv3 W (ξ p) p) = (dotMap t).comp (mulMap3 W) := by
  apply TensorProduct.ext_threefold; intro x y z
  rw [sumD_tmul, LinearMap.comp_apply, dot_mulMap3_tmul, h]

/-- The hard half: everything orthogonal to `Δ` is in `FF`. -/
theorem mem_FF_of_perp (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) {ν : Γ → L}
    (hν : ν ∈ perp (Delta W ξ)) : ν ∈ FF W ξ := by
  let φ : W ⊗[L] W ⊗[L] W →ₗ[L] L := ∑ p, ν p • deriv3 W (ξ p) p
  have hker : LinearMap.ker (mulMap3 W) ≤ LinearMap.ker φ := by
    intro F hF
    rw [LinearMap.mem_ker]
    have hd : (fun p => deriv3 W (ξ p) p F) ∈ Delta W ξ := LinearMap.mem_range.2 ⟨⟨F, hF⟩, rfl⟩
    have := hν _ hd
    simpa [φ, LinearMap.sum_apply] using this
  obtain ⟨t, ht⟩ := exists_dot_of_ker_le (mulMap3 W) φ hker
  refine ⟨t, fun x y z => ?_⟩
  have := ht ((x ⊗ₜ y) ⊗ₜ z)
  rw [sumD_tmul] at this
  rw [this, ← dot_mulMap3_tmul, dotMap_apply]

/-- The easy half of `Δ^⊥ = {μ : ∑_p μ_p ∂_p is Γ-integral on cubics}`. -/
theorem perp_Delta (W : Submodule L (Γ → L)) (ξ : Γ → Module.Dual L W) (μ t : Γ → L)
    (h : ∀ x y z : W, ∑ p, μ p * (ξ p x * (y : Γ → L) p * (z : Γ → L) p +
        (x : Γ → L) p * ξ p y * (z : Γ → L) p + (x : Γ → L) p * (y : Γ → L) p * ξ p z) =
      ∑ p, t p * (x : Γ → L) p * (y : Γ → L) p * (z : Γ → L) p) :
    ∀ d ∈ Delta W ξ, ∑ p, μ p * d p = 0 := by
  intro d hd
  obtain ⟨⟨F, hF⟩, rfl⟩ := LinearMap.mem_range.1 hd
  have e := sumD_eq_of_mem_FF W ξ μ t h
  have := congrArg (fun φ => φ F) e
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mem_ker.1 hF, map_zero] at this
  simpa using this

/-! ### Transport by the symmetries preserving `W` -/

section Transport

variable {W : Submodule L (Γ → L)} {g : Symm L Γ}

theorem act_mem_of_mapS (hg : g.mapS W = W) {x : Γ → L} (hx : x ∈ W) : g.act x ∈ W :=
  hg ▸ act_mem_mapS g hx

theorem inv_act_mem_of_mapS (hg : g.mapS W = W) {x : Γ → L} (hx : x ∈ W) : (inv g).act x ∈ W := by
  rw [← hg] at hx
  obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 hx
  simpa using hu

/-- `g` acting on `W`. -/
def gW (hg : g.mapS W = W) (x : W) : W := ⟨g.act x, act_mem_of_mapS hg x.2⟩

@[simp] theorem gW_coe (hg : g.mapS W = W) (x : W) : (gW hg x : Γ → L) = g.act x := rfl

theorem gW_surj (hg : g.mapS W = W) (x' : W) : ∃ x, gW hg x = x' :=
  ⟨⟨(inv g).act x', inv_act_mem_of_mapS hg x'.2⟩, Subtype.ext (act_inv_act g x')⟩

/-- Push-forward of a functional on `W`: `(g_* η)(y) = σ (η (g⁻¹ y))`. -/
noncomputable def pushD (hg : g.mapS W = W) (η : Module.Dual L W) : Module.Dual L W where
  toFun y := g.σ (η ⟨(inv g).act y, inv_act_mem_of_mapS hg y.2⟩)
  map_add' y y' := by
    rw [← map_add, ← map_add]
    congr 2
    exact Subtype.ext (by simp [act_add])
  map_smul' c y := by
    have : (⟨(inv g).act ↑(c • y), inv_act_mem_of_mapS hg (c • y).2⟩ : W) =
        g.σ.symm c • ⟨(inv g).act y, inv_act_mem_of_mapS hg y.2⟩ :=
      Subtype.ext (by simp [act_smul, inv])
    rw [this, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
    rfl

theorem pushD_gW (hg : g.mapS W = W) (η : Module.Dual L W) (x : W) :
    pushD hg η (gW hg x) = g.σ (η x) := by
  show g.σ (η _) = _
  congr 2
  exact Subtype.ext (by simp)

theorem pushD_mem_tangent (hg : g.mapS W = W) {η : Module.Dual L W} {p : Γ}
    (hη : η ∈ tangent W p) : pushD hg η ∈ tangent W (g.π p) := by
  obtain ⟨ϑ, hϑ⟩ := (tangent_iff W η p).1 hη
  refine (tangent_iff W _ _).2 ⟨g.act ϑ, fun x' y' => ?_⟩
  obtain ⟨x, rfl⟩ := gW_surj hg x'
  obtain ⟨y, rfl⟩ := gW_surj hg y'
  rw [pushD_gW, pushD_gW, gW_coe, gW_coe, act_apply_π, act_apply_π,
    ← Equiv.sum_comp g.π]
  have := congrArg g.σ (hϑ x y)
  simp only [map_sum, map_mul, map_add] at this
  rw [← this]
  exact Finset.sum_congr rfl fun q _ => by simp

end Transport

theorem ev_mem_tangent (W : Submodule L (Γ → L)) (p : Γ) : ev W p ∈ tangent W p := by
  refine (tangent_iff W _ p).2 ⟨Pi.single p 2, fun x y => ?_⟩
  simp [ev, Pi.single_apply]
  ring

theorem tangent_decomp (S : Setting L Γ) (hT : S.TangentMain) {p : Γ} {ξ : Module.Dual L S.W}
    (h1 : ξ ∈ tangent S.W p) (h2 : ξ ∉ L ∙ ev S.W p) {η : Module.Dual L S.W}
    (hη : η ∈ tangent S.W p) : ∃ a b : L, a • ξ + b • ev S.W p = η := by
  have hev : ev S.W p ≠ 0 := by
    intro h
    have := congrArg (fun φ => φ ⟨1, S.one_mem⟩) h
    simp [ev] at this
  have hli : LinearIndependent L ![ξ, ev S.W p] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases hs : s = 0
    · subst hs
      simp only [zero_smul, zero_add] at hst
      exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hev⟩
    · exfalso
      apply h2
      rw [Submodule.mem_span_singleton]
      refine ⟨-(s⁻¹ * t), ?_⟩
      have e : s • ξ = -(t • ev S.W p) := eq_neg_of_add_eq_zero_left hst
      calc (-(s⁻¹ * t)) • ev S.W p = s⁻¹ • (-(t • ev S.W p)) := by
            rw [smul_neg, smul_smul]; exact neg_smul (s⁻¹ * t) (ev S.W p)
        _ = s⁻¹ • (s • ξ) := by rw [e]
        _ = ξ := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hspan : span L {ξ, ev S.W p} = tangent S.W p := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | hv
      · exact h1
      · rw [Set.mem_singleton_iff] at hv; subst hv; exact ev_mem_tangent _ _
    · rw [(hT p).1, ← Matrix.range_cons_cons_empty ξ (ev S.W p) ![], finrank_span_eq_card hli]
      simp
  rw [← hspan, Submodule.mem_span_pair] at hη
  exact hη

theorem exists_ab (S : Setting L Γ) (hT : S.TangentMain) (ξ : Γ → Module.Dual L S.W)
    (hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p) {g : Symm L Γ} (hg : g.mapS S.W = S.W)
    (p : Γ) : ∃ a b : L, a ≠ 0 ∧ ∀ x : S.W,
      g.σ (ξ p x) = g.σ a * ξ (g.π p) (gW hg x) + g.σ b * g.σ ((x : Γ → L) p) := by
  obtain ⟨α, β, h⟩ := tangent_decomp S hT (hξ (g.π p)).1 (hξ (g.π p)).2
    (pushD_mem_tangent hg (hξ p).1)
  have key : ∀ x : S.W, g.σ (ξ p x) = α * ξ (g.π p) (gW hg x) + β * g.σ ((x : Γ → L) p) := by
    intro x
    have := congrArg (fun φ => φ (gW hg x)) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pushD_gW] at this
    rw [← this]
    simp [ev]
  refine ⟨g.σ.symm α, g.σ.symm β, fun ha => ?_, fun x => by simpa using key x⟩
  have hα : α = 0 := by simpa using congrArg g.σ ha
  apply (hξ p).2
  rw [Submodule.mem_span_singleton]
  refine ⟨g.σ.symm β, LinearMap.ext fun x => ?_⟩
  apply g.σ.injective
  rw [key x, hα]
  simp [ev]

section Key

variable {W : Submodule L (Γ → L)} {ξ : Γ → Module.Dual L W} {g : Symm L Γ}

theorem tsum_add (t t' : Γ → L) (x y z : W) :
    tsum W (t + t') x y z = tsum W t x y z + tsum W t' x y z := by
  simp only [tsum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem tsum_transport (hg : g.mapS W = W) (t : Γ → L) (x y z : W) :
    g.σ (tsum W t x y z) = tsum W (g.act t) (gW hg x) (gW hg y) (gW hg z) := by
  simp only [tsum, gW_coe]
  rw [← Equiv.sum_comp g.π (fun q => g.act t q * g.act x q * g.act y q * g.act z q), map_sum]
  simp [act_apply_π, map_mul]

theorem dsum_transport (hg : g.mapS W = W) (a b : Γ → L)
    (hab : ∀ p (x : W), g.σ (ξ p x) = g.σ (a p) * ξ (g.π p) (gW hg x) + g.σ (b p) * g.σ ((x : Γ → L) p))
    (μ : Γ → L) (x y z : W) :
    g.σ (dsum W ξ μ x y z) = dsum W ξ (g.act (μ * a)) (gW hg x) (gW hg y) (gW hg z) +
      g.σ (tsum W (fun p => 3 * μ p * b p) x y z) := by
  have e1 : dsum W ξ (g.act (μ * a)) (gW hg x) (gW hg y) (gW hg z) =
      ∑ p, g.σ (μ p * a p) * (ξ (g.π p) (gW hg x) * g.σ ((y : Γ → L) p) * g.σ ((z : Γ → L) p) +
        g.σ ((x : Γ → L) p) * ξ (g.π p) (gW hg y) * g.σ ((z : Γ → L) p) +
        g.σ ((x : Γ → L) p) * g.σ ((y : Γ → L) p) * ξ (g.π p) (gW hg z)) := by
    unfold dsum
    rw [← Equiv.sum_comp g.π]
    simp only [gW_coe, act_apply_π, Pi.mul_apply]
  rw [e1, dsum, tsum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_add, map_ofNat, hab p x, hab p y, hab p z]
  ring

/-- Pulling back an element of `FF` along `g`. -/
theorem mem_FF_pull (hg : g.mapS W = W) (a b : Γ → L) (ha : ∀ p, a p ≠ 0)
    (hab : ∀ p (x : W), g.σ (ξ p x) = g.σ (a p) * ξ (g.π p) (gW hg x) + g.σ (b p) * g.σ ((x : Γ → L) p))
    {ν : Γ → L} (hν : ν ∈ FF W ξ) : (inv g).act ν * a⁻¹ ∈ FF W ξ := by
  obtain ⟨t', ht'⟩ := hν
  set μ := (inv g).act ν * a⁻¹ with hμ
  have hμa : g.act (μ * a) = ν := by
    have : μ * a = (inv g).act ν := by
      funext p; simp [μ, mul_assoc, inv_mul_cancel₀ (ha p)]
    rw [this, act_inv_act]
  refine ⟨(inv g).act t' + fun p => 3 * μ p * b p, fun x y z => ?_⟩
  apply g.σ.injective
  rw [dsum_transport hg a b hab μ x y z, hμa, ht', tsum_add, map_add,
    tsum_transport hg ((inv g).act t'), act_inv_act]

end Key

theorem finrank_van_le_map (S : Setting L Γ) (hT : S.TangentMain) (ξ : Γ → Module.Dual L S.W)
    (hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p) (π : Equiv.Perm Γ)
    (hπA : π ∈ alternatingGroup Γ) (Q : Finset Γ) :
    finrank L (van (Delta S.W ξ) Q) ≤ finrank L (van (Delta S.W ξ) (Q.map π.toEmbedding)) := by
  obtain ⟨g, rfl, hg⟩ := S.full' π hπA
  choose a b ha hab using exists_ab S hT ξ hξ hg
  let D : (Γ → L) →ₛₗ[(g.σ : L →+* L)] (Γ → L) := g.actₛₗ.comp (LinearMap.mulLeft L a⁻¹)
  have hD : ∀ d, D d = g.act (a⁻¹ * d) := fun d => rfl
  have hDinj : Function.Injective D := by
    intro d d' h
    rw [hD, hD] at h
    have := act_injective g h
    funext p
    have := congrFun this p
    simp only [Pi.mul_apply, Pi.inv_apply] at this
    exact mul_left_cancel₀ (inv_ne_zero (ha p)) this
  have hmaps : ∀ d ∈ van (Delta S.W ξ) Q, D d ∈ van (Delta S.W ξ) (Q.map g.π.toEmbedding) := by
    intro d hd
    rw [mem_van] at hd ⊢
    refine ⟨?_, fun q hq => ?_⟩
    · rw [← perp_perp (Delta S.W ξ)]
      intro ν hν
      have hνF := mem_FF_of_perp S.W ξ hν
      obtain ⟨t, ht⟩ := mem_FF_pull hg a b ha hab hνF
      have hperp := perp_Delta S.W ξ _ t ht d hd.1
      have hμa : g.act ((inv g).act ν * a⁻¹ * a) = ν := by
        have : (inv g).act ν * a⁻¹ * a = (inv g).act ν := by
          funext p; simp [mul_assoc, inv_mul_cancel₀ (ha p)]
        rw [this, act_inv_act]
      rw [← hμa, hD, dot_act]
      rw [← map_zero g.σ, ← hperp]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      field_simp [ha p]
    · obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.1 hq
      simp [hD, hd.2 q0 hq0]
  have h1 : finrank L (van (Delta S.W ξ) Q) = finrank L ((van (Delta S.W ξ) Q).map D) :=
    finrank_eq_of_semilinear g.σ D.toAddMonoidHom hDinj (fun c x => D.map_smulₛₗ c x) _ _
      (fun x hx => Submodule.mem_map_of_mem hx)
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy; exact ⟨x, hx, rfl⟩)
  rw [h1]
  apply Submodule.finrank_mono
  rintro _ ⟨d, hd, rfl⟩
  exact hmaps d hd

/-- `Δ` has uniform columns on `Γ`, when every `ξ_p` spans the tangent space modulo `ev_p`. -/
theorem uniform_Delta (S : Setting L Γ) (hT : S.TangentMain) (ξ : Γ → Module.Dual L S.W)
    (hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p) (Q : Finset Γ) :
    finrank L (Delta S.W ξ) = finrank L (van (Delta S.W ξ) Q) + min Q.card (finrank L (Delta S.W ξ)) := by
  have key := finrank_van_le_map S hT ξ hξ
  have := uniform_of_perm (Delta S.W ξ) Finset.univ
    (by rw [Finset.card_univ]; have := S.five_le_card; omega) (fun π hπA _ Q _ => ?_)
    (Finset.subset_univ Q)
  · rwa [van_univ, finrank_bot, Nat.sub_zero] at this
  refine le_antisymm ?_ (key π hπA Q)
  have h := key π.symm (inv_mem hπA) (Q.map π.toEmbedding)
  have e : (Q.map π.toEmbedding).map π.symm.toEmbedding = Q := by
    ext x; simp
  rwa [e] at h

end Castelnuovo.Q.Sec
