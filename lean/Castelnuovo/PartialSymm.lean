import Castelnuovo.PartialSuper

/-!
# Partially defined linear maps: transport by a symmetry

A symmetry `g` of the data moves subspaces of `T` and of `E`. It preserves dimensions, carries
`V(-j)` to `(gV)(-πj)`, `D(V)` to `D(gV)`, hence preserves `m`.
-/

namespace Castelnuovo.Partial

open Module Submodule

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]
variable {T Y E : Type*} [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup E] [Module k E]

namespace Data

variable {d : Data k J T Y E}

namespace Symm

variable (g : d.Symm)

/-- The action on `T` as a semilinear map. -/
def sT : T →ₛₗ[(g.σ : k →+* k)] T :=
  { toFun := g.gT, map_add' := g.gT.map_add, map_smul' := g.gT_smul }

/-- The action on `E` as a semilinear map. -/
def sE : E →ₛₗ[(g.σ : k →+* k)] E :=
  { toFun := g.gE, map_add' := g.gE.map_add, map_smul' := g.gE_smul }

@[simp] theorem sT_apply (v : T) : g.sT v = g.gT v := rfl
@[simp] theorem sE_apply (x : E) : g.sE x = g.gE x := rfl

/-- Image of a subspace of `T`. -/
def mapT (V : Submodule k T) : Submodule k T := V.map g.sT

/-- Image of a subspace of `E`. -/
def mapE (V : Submodule k E) : Submodule k E := V.map g.sE

theorem mem_mapT {V : Submodule k T} {x : T} : x ∈ g.mapT V ↔ ∃ v ∈ V, g.gT v = x :=
  Submodule.mem_map

theorem mem_mapE {V : Submodule k E} {x : E} : x ∈ g.mapE V ↔ ∃ v ∈ V, g.gE v = x :=
  Submodule.mem_map

theorem gT_mem_mapT {V : Submodule k T} {v : T} (hv : v ∈ V) : g.gT v ∈ g.mapT V :=
  g.mem_mapT.2 ⟨v, hv, rfl⟩

theorem mapT_mono {V V' : Submodule k T} (h : V ≤ V') : g.mapT V ≤ g.mapT V' :=
  Submodule.map_mono h

theorem mapT_sup (V V' : Submodule k T) : g.mapT (V ⊔ V') = g.mapT V ⊔ g.mapT V' :=
  Submodule.map_sup _ _ _

theorem mapT_inf (V V' : Submodule k T) : g.mapT (V ⊓ V') = g.mapT V ⊓ g.mapT V' :=
  Submodule.map_inf _ g.gT.injective

theorem mapT_le_iff {V V' : Submodule k T} : g.mapT V ≤ g.mapT V' ↔ V ≤ V' := by
  refine ⟨fun h v hv => ?_, g.mapT_mono⟩
  obtain ⟨v', hv', he⟩ := g.mem_mapT.1 (h (g.gT_mem_mapT hv))
  rwa [← g.gT.injective he]

theorem finrank_mapT (V : Submodule k T) : finrank k (g.mapT V) = finrank k V := by
  let f : V →+ g.mapT V :=
    { toFun := fun v => ⟨g.gT v, g.gT_mem_mapT v.2⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · have := congrArg Subtype.val h
      exact Subtype.ext (g.gT.injective this)
    · obtain ⟨v, hv, he⟩ := g.mem_mapT.1 x.2
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  have h := rank_eq_of_equiv_equiv (g.σ : k → k) (AddEquiv.ofBijective f hf) g.σ.bijective
    (by intro r m; ext; simp [f, g.gT_smul])
  unfold Module.finrank
  rw [h]

theorem finrank_mapE (V : Submodule k E) : finrank k (g.mapE V) = finrank k V := by
  let f : V →+ g.mapE V :=
    { toFun := fun v => ⟨g.gE v, g.mem_mapE.2 ⟨v, v.2, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · have := congrArg Subtype.val h
      exact Subtype.ext (g.gE.injective this)
    · obtain ⟨v, hv, he⟩ := g.mem_mapE.1 x.2
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  have h := rank_eq_of_equiv_equiv (g.σ : k → k) (AddEquiv.ofBijective f hf) g.σ.bijective
    (by intro r m; ext; simp [f, g.gE_smul])
  unfold Module.finrank
  rw [h]

theorem eT_gT_eq_zero_iff (j : J) (v : T) : d.eT (g.π j) (g.gT v) = 0 ↔ d.eT j v = 0 := by
  rw [g.eT_map, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (g.lamT_ne j)
    · simpa using h
  · intro h; right; simp [h]

theorem A_gT_eq_zero_iff (j : J) (v : T) (hv : d.eT j v = 0) :
    d.A (g.π j) (g.gT v) = 0 ↔ d.A j v = 0 := by
  rw [g.A_map j v hv, smul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (g.mu_ne j)
    · simpa using h
  · intro h; right; simp [h]

/-- `g (V(-j)) = (gV)(-πj)`. -/
theorem mapT_inf_ker (V : Submodule k T) (j : J) :
    g.mapT (V ⊓ LinearMap.ker (d.eT j)) = g.mapT V ⊓ LinearMap.ker (d.eT (g.π j)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx
    obtain ⟨hvV, hvk⟩ := Submodule.mem_inf.1 hv
    exact Submodule.mem_inf.2 ⟨g.gT_mem_mapT hvV,
      LinearMap.mem_ker.2 ((g.eT_gT_eq_zero_iff j v).2 (LinearMap.mem_ker.1 hvk))⟩
  · intro hx
    obtain ⟨hxV, hxk⟩ := Submodule.mem_inf.1 hx
    obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hxV
    exact g.gT_mem_mapT (Submodule.mem_inf.2 ⟨hv,
      LinearMap.mem_ker.2 ((g.eT_gT_eq_zero_iff j v).1 (LinearMap.mem_ker.1 hxk))⟩)

/-- `A_{πj} ((gV)(-πj)) = g (A_j V(-j))`. -/
theorem map_A_mapT (V : Submodule k T) (j : J) :
    (g.mapT V ⊓ LinearMap.ker (d.eT (g.π j))).map (d.A (g.π j)) =
      g.mapE ((V ⊓ LinearMap.ker (d.eT j)).map (d.A j)) := by
  rw [← g.mapT_inf_ker]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hy
    have hvk : d.eT j v = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
    rw [g.A_map j v hvk]
    exact Submodule.smul_mem _ _ (g.mem_mapE.2 ⟨d.A j v, Submodule.mem_map_of_mem hv, rfl⟩)
  · intro hx
    obtain ⟨y, hy, rfl⟩ := g.mem_mapE.1 hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hy
    have hvk : d.eT j v = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
    have h1 : d.A (g.π j) (g.gT v) ∈ (g.mapT (V ⊓ LinearMap.ker (d.eT j))).map (d.A (g.π j)) :=
      Submodule.mem_map_of_mem (g.gT_mem_mapT hv)
    have h2 : g.gE (d.A j v) = (g.mu j)⁻¹ • d.A (g.π j) (g.gT v) := by
      rw [g.A_map j v hvk, smul_smul, inv_mul_cancel₀ (g.mu_ne j), one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1

end Symm

theorem D_eq_iSup (d : Data k J T Y E) (V : Submodule k T) :
    d.D V = ⨆ j, (V ⊓ LinearMap.ker (d.eT j)).map (d.A j) := by
  simp [D, img]

namespace Symm

variable (g : d.Symm)

/-- `D(gV) = g D(V)`. -/
theorem D_mapT (V : Submodule k T) : d.D (g.mapT V) = g.mapE (d.D V) := by
  rw [D_eq_iSup, D_eq_iSup, mapE, Submodule.map_iSup]
  rw [← g.π.iSup_comp (g := fun j => (g.mapT V ⊓ LinearMap.ker (d.eT j)).map (d.A j))]
  exact iSup_congr fun j => g.map_A_mapT V j

section

variable [FiniteDimensional k T] [FiniteDimensional k E]

/-- A symmetry preserves `m`. -/
theorem m_mapT (V : Submodule k T) : d.m (g.mapT V) = d.m V := by
  unfold m
  rw [g.D_mapT, g.finrank_mapE, g.finrank_mapT]

/-- An invariant subspace is mapped onto itself. -/
theorem mapT_eq_of_inv {G : Set d.Symm} {S : Submodule k T} (hS : d.Inv G S) (hg : g ∈ G) :
    g.mapT S = S := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (g.finrank_mapT S)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx
  exact hS g hg v hv

end

/-- `g K_j(S) = K_{πj}(gS)`. -/
theorem mapT_Kj (S : Submodule k T) (j : J) :
    g.mapT (d.Kj S j) = d.Kj (g.mapT S) (g.π j) := by
  unfold Kj
  rw [← g.mapT_inf_ker]
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    have hvk : d.eT j v = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv1).2
    exact Submodule.mem_inf.2 ⟨g.gT_mem_mapT hv1,
      LinearMap.mem_ker.2 ((g.A_gT_eq_zero_iff j v hvk).2 (LinearMap.mem_ker.1 hv2))⟩
  · intro hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx1
    have hvk : d.eT j v = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
    exact g.gT_mem_mapT (Submodule.mem_inf.2 ⟨hv,
      LinearMap.mem_ker.2 ((g.A_gT_eq_zero_iff j v hvk).1 (LinearMap.mem_ker.1 hx2))⟩)

/-- Having a nonzero value at a mark is transported. -/
theorem exists_ne_mapT (V : Submodule k T) (j : J) :
    (∃ x ∈ g.mapT V, d.eT (g.π j) x ≠ 0) ↔ ∃ v ∈ V, d.eT j v ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hne⟩
    obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx
    exact ⟨v, hv, fun h => hne ((g.eT_gT_eq_zero_iff j v).2 h)⟩
  · rintro ⟨v, hv, hne⟩
    exact ⟨g.gT v, g.gT_mem_mapT hv, fun h => hne ((g.eT_gT_eq_zero_iff j v).1 h)⟩

end Symm

end Data

end Castelnuovo.Partial
