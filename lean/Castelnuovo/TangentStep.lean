import Castelnuovo.TangentDefs

/-!
# Lemma `tangent`: the projection step

`h_Γ(2) = h_{π(Γ)}(2) + dim T`, where `π` is the projection from the point `Q i` and `T` is the
(affine cone of the) tangent space at `Q i` of the base scheme of the quadrics through the points.

Proof: with `D q = polar q (Q i)` (surjective onto the dual), `ker D` is the space of forms pulled
back from `V ⧸ ⟨Q i⟩`, and `tang = (D (I₂)).dualCoannihilator` where `I₂ = ker evalQ`.
Rank–nullity three times.
-/

namespace Castelnuovo

open Module Submodule

section

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `q ↦ polar q v` as a linear map into the dual. -/
def polarAt (v : V) : QuadraticForm K V →ₗ[K] Module.Dual K V where
  toFun q := QuadraticMap.polarBilin q v
  map_add' q q' := by
    ext τ
    simp [QuadraticMap.polar_add]
  map_smul' c q := by
    ext τ
    simp [QuadraticMap.polar_smul]

theorem polarAt_apply (v τ : V) (q : QuadraticForm K V) :
    polarAt K v q τ = QuadraticMap.polar q v τ := rfl

/-- `q ↦ polar q` as a linear map into bilinear forms. -/
def polarHom : QuadraticForm K V →ₗ[K] LinearMap.BilinForm K V where
  toFun q := QuadraticMap.polarBilin q
  map_add' q q' := by
    ext x y
    simp [QuadraticMap.polar_add]
  map_smul' c q := by
    ext x y
    simp [QuadraticMap.polar_smul]

variable {K}

theorem finiteDimensional_quadraticForm [FiniteDimensional K V] (h2K : (2 : K) ≠ 0) :
    FiniteDimensional K (QuadraticForm K V) := by
  refine FiniteDimensional.of_injective (V₂ := LinearMap.BilinForm K V) (polarHom K (V := V)) ?_
  intro q q' h
  ext x
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h x) x
  simp only [polarHom, LinearMap.coe_mk, AddHom.coe_mk, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h1
  exact mul_left_cancel₀ h2K h1

theorem polarAt_surjective (h2K : (2 : K) ≠ 0) {v : V} (hv : v ≠ 0) :
    Function.Surjective (polarAt K v) := by
  have hex : ¬ ∀ φ : Module.Dual K V, φ v = 0 :=
    mt (Module.forall_dual_apply_eq_zero_iff K v).mp hv
  obtain ⟨g0, hg0⟩ := not_forall.mp hex
  obtain ⟨g, hgv⟩ : ∃ g : Module.Dual K V, g v = 1 :=
    ⟨(g0 v)⁻¹ • g0, by simp [hg0]⟩
  intro f
  refine ⟨QuadraticMap.linMulLin (f - (f v / 2) • g) g, ?_⟩
  ext τ
  have hc : 2 * (f v / 2) = f v := mul_div_cancel₀ (f v) h2K
  simp only [polarAt_apply, QuadraticMap.polar, QuadraticMap.linMulLin_apply, map_add,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hgv]
  linear_combination (-(g τ)) * hc

theorem mem_tang {ι : Type*} (Q : ι → V) (i : ι) (τ : V) :
    τ ∈ tang K Q i ↔
      ∀ q : QuadraticForm K V, (∀ s, q (Q s) = 0) → QuadraticMap.polar q (Q i) τ = 0 :=
  Iff.rfl

theorem tang_eq {ι : Type*} (Q : ι → V) (i : ι) :
    tang K Q i = ((LinearMap.ker (evalQ K Q)).map (polarAt K (Q i))).dualCoannihilator := by
  ext τ
  rw [Submodule.mem_dualCoannihilator, mem_tang]
  constructor
  · intro h φ hφ
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hφ
    rw [polarAt_apply]
    exact h q (fun s => congrFun (LinearMap.mem_ker.mp hq) s)
  · intro h q hq
    have hker : q ∈ LinearMap.ker (evalQ K Q) :=
      LinearMap.mem_ker.mpr (funext fun s => by simpa using hq s)
    have := h (polarAt K (Q i) q) (Submodule.mem_map_of_mem hker)
    rwa [polarAt_apply] at this

theorem range_evalQ_proj (h2K : (2 : K) ≠ 0) {ι : Type*} (Q : ι → V) (i : ι) :
    LinearMap.range (evalQ K (proj (K := K) Q i)) =
      (LinearMap.ker (polarAt K (Q i))).map (evalQ K Q) := by
  ext w
  simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨q', rfl⟩
    refine ⟨q'.comp (K ∙ Q i).mkQ, ?_, rfl⟩
    have h0 : (K ∙ Q i).mkQ (Q i) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.mem_span_singleton_self _
    ext τ
    simp only [polarAt_apply, QuadraticMap.polar, QuadraticMap.comp_apply, map_add, h0,
      zero_add, QuadraticMap.map_zero, sub_zero, sub_self, LinearMap.zero_apply]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨σ, hσ⟩ := (K ∙ Q i).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    have hpol : ∀ τ, QuadraticMap.polar q (Q i) τ = 0 := fun τ => by
      have := LinearMap.congr_fun hq τ
      rwa [polarAt_apply] at this
    have hqi : q (Q i) = 0 := by
      have h := hpol (Q i)
      rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
      exact (mul_eq_zero.mp h).resolve_left h2K
    have key : ∀ v, q (σ ((K ∙ Q i).mkQ v)) = q v := by
      intro v
      have h1 : (K ∙ Q i).mkQ (σ ((K ∙ Q i).mkQ v)) = (K ∙ Q i).mkQ v := by
        have := LinearMap.congr_fun hσ ((K ∙ Q i).mkQ v)
        rwa [LinearMap.comp_apply, LinearMap.id_apply] at this
      have hmem' : σ ((K ∙ Q i).mkQ v) - v ∈ LinearMap.ker (K ∙ Q i).mkQ := by
        rw [LinearMap.mem_ker, map_sub, h1, sub_self]
      have hmem : σ ((K ∙ Q i).mkQ v) - v ∈ (K ∙ Q i) := by
        rwa [Submodule.ker_mkQ] at hmem'
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hσv : σ ((K ∙ Q i).mkQ v) = v + c • Q i := by
        rw [hc]
        abel
      rw [hσv, QuadraticMap.map_add (⇑q) v (c • Q i), QuadraticMap.map_smul, hqi, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm, hpol, smul_zero, smul_zero, add_zero, add_zero]
    refine ⟨q.comp σ, ?_⟩
    ext s
    exact key (Q s)

/-- Rank–nullity for a restriction. -/
theorem finrank_map_add_finrank_inf_ker {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K M] (f : M →ₗ[K] N) (p : Submodule K M) :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K M) = finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem h2_eq_h2_proj_add_tang {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type*} [Finite ι] (h2K : (2 : K) ≠ 0)
    (Q : ι → V) (i : ι) (hi : Q i ≠ 0) :
    h2 K Q = h2 K (proj (K := K) Q i) + finrank K (tang K Q i) := by
  have := finiteDimensional_quadraticForm (K := K) (V := V) h2K
  have ha := (evalQ K Q).finrank_range_add_finrank_ker
  have hb := (polarAt K (Q i)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (polarAt_surjective h2K hi), finrank_top,
    Subspace.dual_finrank_eq] at hb
  have hc := finrank_map_add_finrank_inf_ker (evalQ K Q) (LinearMap.ker (polarAt K (Q i)))
  have hd := finrank_map_add_finrank_inf_ker (polarAt K (Q i)) (LinearMap.ker (evalQ K Q))
  rw [inf_comm] at hd
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq
    ((LinearMap.ker (evalQ K Q)).map (polarAt K (Q i)))
  rw [← tang_eq] at he
  have hQ : h2 K Q = finrank K (LinearMap.range (evalQ K Q)) := rfl
  have hP : h2 K (proj (K := K) Q i) =
      finrank K ((LinearMap.ker (polarAt K (Q i))).map (evalQ K Q)) := by
    unfold h2
    rw [range_evalQ_proj h2K Q i]
  rw [hQ, hP]
  omega

end Castelnuovo
