import Castelnuovo.PartialMaps

/-!
# Partially defined linear maps: the supermodular inequality

Source: `eh_quadratic.md`, §3.1, the displayed inequality
`m(U+V) + m(U∩V) ≥ m(U) + m(V) - a`, where `a` counts the marks at which both `U` and `V` have a
nonzero value but `U ∩ V` does not.
-/

namespace Castelnuovo.Partial

open Module Submodule

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]
variable {T Y E : Type*} [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup E] [Module k E]

/-- No loss at a functional: if both subspaces have a nonzero value, so does the intersection. -/
def NoLossAt (e : T →ₗ[k] k) (U V : Submodule k T) : Prop :=
  (∃ u ∈ U, e u ≠ 0) → (∃ v ∈ V, e v ≠ 0) → ∃ x ∈ U ⊓ V, e x ≠ 0

theorem sup_inf_ker_le_of_noLoss (e : T →ₗ[k] k) (U V : Submodule k T) (h : NoLossAt e U V) :
    (U ⊔ V) ⊓ LinearMap.ker e ≤ (U ⊓ LinearMap.ker e) ⊔ (V ⊓ LinearMap.ker e) := by
  intro x hxx
  obtain ⟨hx, hex⟩ := Submodule.mem_inf.1 hxx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [LinearMap.mem_ker, map_add] at hex
  by_cases hU : ∀ u ∈ U, e u = 0
  · have h0 := hU u hu
    have hv0 : e v = 0 := by rw [h0, zero_add] at hex; exact hex
    exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hu, LinearMap.mem_ker.2 h0⟩)
      (Submodule.mem_inf.2 ⟨hv, LinearMap.mem_ker.2 hv0⟩)
  by_cases hV : ∀ v ∈ V, e v = 0
  · have h0 := hV v hv
    have hu0 : e u = 0 := by rw [h0, add_zero] at hex; exact hex
    exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hu, LinearMap.mem_ker.2 hu0⟩)
      (Submodule.mem_inf.2 ⟨hv, LinearMap.mem_ker.2 h0⟩)
  push_neg at hU hV
  obtain ⟨w, hw, hew⟩ := h hU hV
  obtain ⟨hwU, hwV⟩ := Submodule.mem_inf.1 hw
  have hsplit : u + v = (u - (e u / e w) • w) + (v + (e u / e w) • w) := by abel
  rw [hsplit]
  refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨U.sub_mem hu (U.smul_mem _ hwU), ?_⟩)
    (Submodule.mem_inf.2 ⟨V.add_mem hv (V.smul_mem _ hwV), ?_⟩)
  · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hew, sub_self]
  · rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hew, add_comm]
    exact hex

theorem sup_inf_ker_le (e : T →ₗ[k] k) (U V : Submodule k T) :
    ∃ w : T, (U ⊔ V) ⊓ LinearMap.ker e ≤
      (U ⊓ LinearMap.ker e) ⊔ (V ⊓ LinearMap.ker e) ⊔ span k {w} := by
  by_cases h : NoLossAt e U V
  · exact ⟨0, (sup_inf_ker_le_of_noLoss e U V h).trans le_sup_left⟩
  unfold NoLossAt at h
  push_neg at h
  obtain ⟨⟨u0, hu0, hne0⟩, ⟨v0, hv0, hne1⟩, -⟩ := h
  refine ⟨(e u0)⁻¹ • u0 - (e v0)⁻¹ • v0, ?_⟩
  intro x hxx
  obtain ⟨hx, hex⟩ := Submodule.mem_inf.1 hxx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [LinearMap.mem_ker, map_add] at hex
  have hsplit : u + v = (u - e u • (e u0)⁻¹ • u0) + (v + e u • (e v0)⁻¹ • v0)
      + e u • ((e u0)⁻¹ • u0 - (e v0)⁻¹ • v0) := by
    rw [smul_sub]; abel
  rw [hsplit]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup
    (Submodule.mem_inf.2 ⟨U.sub_mem hu (U.smul_mem _ (U.smul_mem _ hu0)), ?_⟩)
    (Submodule.mem_inf.2 ⟨V.add_mem hv (V.smul_mem _ (V.smul_mem _ hv0)), ?_⟩))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hne0, mul_one, sub_self]
  · rw [LinearMap.mem_ker, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hne1, mul_one, add_comm]
    exact hex

namespace Data

variable (d : Data k J T Y E)

section

variable [FiniteDimensional k T] [FiniteDimensional k E]

/-- `dim D(U+V) ≤ dim (D(U) + D(V)) + a`. -/
theorem finrank_D_sup_le (U V : Submodule k T) (L : Finset J)
    (h : ∀ l, l ∉ L → NoLossAt (d.eT l) U V) :
    finrank k (d.D (U ⊔ V)) ≤ finrank k (d.D U ⊔ d.D V : Submodule k E) + L.card := by
  classical
  choose w hw using fun l => sup_inf_ker_le (d.eT l) U V
  set Wsp : Submodule k E := span k (↑(L.image fun l => d.A l (w l)) : Set E) with hWsp
  have hle : d.D (U ⊔ V) ≤ (d.D U ⊔ d.D V) ⊔ Wsp := by
    unfold D img
    refine iSup₂_le fun j _ => ?_
    have hU : (U ⊓ LinearMap.ker (d.eT j)).map (d.A j) ≤
        ⨆ j ∈ (Finset.univ : Finset J), (U ⊓ LinearMap.ker (d.eT j)).map (d.A j) :=
      le_iSup₂_of_le j (Finset.mem_univ j) le_rfl
    have hV : (V ⊓ LinearMap.ker (d.eT j)).map (d.A j) ≤
        ⨆ j ∈ (Finset.univ : Finset J), (V ⊓ LinearMap.ker (d.eT j)).map (d.A j) :=
      le_iSup₂_of_le j (Finset.mem_univ j) le_rfl
    by_cases hj : j ∈ L
    · refine (Submodule.map_mono (hw j)).trans ?_
      rw [Submodule.map_sup, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      refine sup_le_sup (sup_le_sup hU hV) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))
    · refine (Submodule.map_mono (sup_inf_ker_le_of_noLoss _ U V (h j hj))).trans ?_
      rw [Submodule.map_sup]
      exact (sup_le_sup hU hV).trans le_sup_left
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (d.D U ⊔ d.D V) Wsp
  have h3 : finrank k Wsp ≤ L.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  omega

/-- The supermodular inequality with `a = |L|` losses. -/
theorem m_super (U V : Submodule k T) (L : Finset J)
    (h : ∀ l, l ∉ L → NoLossAt (d.eT l) U V) :
    d.m U + d.m V ≤ d.m (U ⊔ V) + d.m (U ⊓ V) + L.card := by
  have h1 := d.finrank_D_sup_le U V L h
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (d.D U) (d.D V)
  have h4 : finrank k (d.D (U ⊓ V)) ≤ finrank k (d.D U ⊓ d.D V : Submodule k E) :=
    Submodule.finrank_mono (le_inf (d.D_mono inf_le_left) (d.D_mono inf_le_right))
  unfold m
  omega

/-- No losses at all: `m(U+V) + m(U∩V) ≥ m(U) + m(V)`. -/
theorem m_super_zero (U V : Submodule k T) (h : ∀ l, NoLossAt (d.eT l) U V) :
    d.m U + d.m V ≤ d.m (U ⊔ V) + d.m (U ⊓ V) := by
  have := d.m_super U V ∅ fun l _ => h l
  simpa using this

end

end Data

end Castelnuovo.Partial
