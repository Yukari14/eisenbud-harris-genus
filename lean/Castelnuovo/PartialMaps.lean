import Mathlib

/-!
# Partially defined linear maps: statement of the lemma

Source: `eh_quadratic.md`, §3 ("部分定义的线性映射"), formulas (9)–(12).

A finite set `J` of marks; spaces `T`, `Y` with a scalar evaluation at each mark; for each mark `j`
a map `A j` out of the part of `T` vanishing at `j`, and a map `C j` from the part of `Y` vanishing
at `j` into the dual of `E`. Here `A j`, `C j` are total linear maps, but every definition and
hypothesis below only uses their values on `ker (eT j)`, resp. `ker (eY j)`; since a linear map on a
subspace always extends, this is the same statement as for partially defined maps.

This file fixes the statement only. `Data.Lemma12`, `Data.Lemma10`, `Data.Lemma11` are the three
claims; `Data.Hyp` collects the hypotheses.
-/

namespace Castelnuovo.Partial

open Module Submodule

variable (k : Type*) [Field k] (J : Type*) [Fintype J] [DecidableEq J]
variable (T Y E : Type*) [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup E] [Module k E]

/-- Evaluations at the marks and the two families of maps. -/
structure Data where
  /-- evaluation of `T` at a mark -/
  eT : J → T →ₗ[k] k
  /-- evaluation of `Y` at a mark -/
  eY : J → Y →ₗ[k] k
  /-- first family; only used on `ker (eT j)` -/
  A : J → T →ₗ[k] E
  /-- second family; only used on `ker (eY j)` -/
  C : J → Y →ₗ[k] Module.Dual k E

variable {k J T Y E}

namespace Data

variable (d : Data k J T Y E)

/-- `T(-I)`: vanishing at every mark of `I`. -/
def vanT (I : Finset J) : Submodule k T := ⨅ j ∈ I, LinearMap.ker (d.eT j)

/-- `Y(-I)`. -/
def vanY (I : Finset J) : Submodule k Y := ⨅ j ∈ I, LinearMap.ker (d.eY j)

theorem mem_vanT {I : Finset J} {v : T} : v ∈ d.vanT I ↔ ∀ j ∈ I, d.eT j v = 0 := by
  simp [vanT, Submodule.mem_iInf]

theorem mem_vanY {I : Finset J} {y : Y} : y ∈ d.vanY I ↔ ∀ j ∈ I, d.eY j y = 0 := by
  simp [vanY, Submodule.mem_iInf]

/-- `∑_{j ∈ I} A_j V(-j)`. -/
def img (I : Finset J) (V : Submodule k T) : Submodule k E :=
  ⨆ j ∈ I, (V ⊓ LinearMap.ker (d.eT j)).map (d.A j)

/-- `D(V) = ∑_{j ∈ J} A_j V(-j)`. -/
def D (V : Submodule k T) : Submodule k E := d.img Finset.univ V

/-- `m(V) = dim V - dim D(V)`. -/
noncomputable def m (V : Submodule k T) : ℤ := (finrank k V : ℤ) - (finrank k (d.D V) : ℤ)

/-- All evaluations of `T` together. -/
def evT : T →ₗ[k] (J → k) := LinearMap.pi d.eT

/-- All evaluations of `Y` together. -/
def evY : Y →ₗ[k] (J → k) := LinearMap.pi d.eY

/-- Rank of the evaluations on a subspace of `T` (`l_T` for `⊤`, `l_S` for `S`). -/
noncomputable def rankT (V : Submodule k T) : ℕ := finrank k (V.map d.evT)

/-- `l_Y`. -/
noncomputable def rankY : ℕ := finrank k (LinearMap.range d.evY)

/-- Formula (9): the exchange identity on inputs vanishing at both marks. -/
def Exchange : Prop :=
  ∀ j l, j ≠ l → ∀ v, d.eT j v = 0 → d.eT l v = 0 → ∀ y, d.eY j y = 0 → d.eY l y = 0 →
    d.C l y (d.A j v) = d.C j y (d.A l v)

/-- A semilinear symmetry of the data covering a permutation of the marks; rows may be rescaled
by nonzero scalars. -/
structure Symm where
  /-- the field automorphism -/
  σ : k ≃+* k
  /-- the permutation of the marks -/
  π : Equiv.Perm J
  /-- action on `T` -/
  gT : T ≃+ T
  /-- action on `Y` -/
  gY : Y ≃+ Y
  /-- action on `E` -/
  gE : E ≃+ E
  gT_smul : ∀ (c : k) (v : T), gT (c • v) = σ c • gT v
  gY_smul : ∀ (c : k) (y : Y), gY (c • y) = σ c • gY y
  gE_smul : ∀ (c : k) (x : E), gE (c • x) = σ c • gE x
  /-- row scalars for the evaluations of `T` -/
  lamT : J → k
  lamT_ne : ∀ j, lamT j ≠ 0
  eT_map : ∀ j v, d.eT (π j) (gT v) = lamT j * σ (d.eT j v)
  /-- row scalars for the evaluations of `Y` -/
  lamY : J → k
  lamY_ne : ∀ j, lamY j ≠ 0
  eY_map : ∀ j y, d.eY (π j) (gY y) = lamY j * σ (d.eY j y)
  /-- row scalars for the first family -/
  mu : J → k
  mu_ne : ∀ j, mu j ≠ 0
  A_map : ∀ j v, d.eT j v = 0 → d.A (π j) (gT v) = mu j • gE (d.A j v)
  /-- row scalars for the second family -/
  nu : J → k
  nu_ne : ∀ j, nu j ≠ 0
  C_map : ∀ j y, d.eY j y = 0 → ∀ x, d.C (π j) (gY y) (gE x) = nu j * σ (d.C j y x)

/-- A subspace of `T` preserved by every symmetry in `G`. -/
def Inv (G : Set d.Symm) (V : Submodule k T) : Prop := ∀ g ∈ G, ∀ v ∈ V, g.gT v ∈ V

/-- `K_j = ker (A_j | S(-j))`. -/
def Kj (S : Submodule k T) (j : J) : Submodule k T :=
  S ⊓ LinearMap.ker (d.eT j) ⊓ LinearMap.ker (d.A j)

/-- `Y_I`: vanishing on `I`, and `C_j y` kills `D(S)` for every `j ∈ I`. -/
def YI (S : Submodule k T) (I : Finset J) : Submodule k Y :=
  d.vanY I ⊓ ⨅ j ∈ I, ⨅ x ∈ d.D S, LinearMap.ker ((Module.Dual.eval k E x).comp (d.C j))

theorem mem_YI {S : Submodule k T} {I : Finset J} {y : Y} :
    y ∈ d.YI S I ↔ (∀ j ∈ I, d.eY j y = 0) ∧ ∀ j ∈ I, ∀ x ∈ d.D S, d.C j y x = 0 := by
  simp [YI, mem_vanY, Submodule.mem_iInf]

/-- The hypotheses: every permutation occurs, (9), `S` is invariant with `m(S)` maximal among
invariant subspaces, `dim D(T) ≤ b_*` and `l_T ≥ b_* + 2`. -/
structure Hyp (G : Set d.Symm) (S : Submodule k T) (bstar : ℕ) : Prop where
  perm : ∀ π : Equiv.Perm J, ∃ g ∈ G, g.π = π
  exch : d.Exchange
  inv : d.Inv G S
  max : ∀ S' : Submodule k T, d.Inv G S' → d.m S' ≤ d.m S
  hb : finrank k (d.D ⊤) ≤ bstar
  hl : bstar + 2 ≤ d.rankT ⊤

/-- Formula (12): the single-deletion interval. -/
def Lemma12 (S : Submodule k T) : Prop :=
  ∀ (j : J) (V : Submodule k T), d.Kj S j ≤ V → V ≤ S ⊓ LinearMap.ker (d.eT j) →
    d.m V ≤ d.m S - 1

/-- Formula (10): `l_S ≥ b + l_T - b_*`. -/
def Lemma10 (S : Submodule k T) (bstar : ℕ) : Prop :=
  finrank k (d.D S) + d.rankT ⊤ ≤ d.rankT S + bstar

/-- Formula (11): `codim_Y Y_I ≤ |I| + dim D_I` whenever `|I| + b + 1 ≤ l_Y`. -/
def Lemma11 (S : Submodule k T) : Prop :=
  ∀ I : Finset J, I.card + finrank k (d.D S) + 1 ≤ d.rankY →
    finrank k Y ≤ finrank k (d.YI S I) + I.card + finrank k (d.img I S)

/-- The whole lemma of §3, as a proposition. -/
def Statement : Prop :=
  ∀ (G : Set d.Symm) (S : Submodule k T) (bstar : ℕ), d.Hyp G S bstar →
    d.Lemma12 S ∧ d.Lemma10 S bstar ∧ d.Lemma11 S

section Easy

variable [FiniteDimensional k T] [FiniteDimensional k E]

theorem inv_top (G : Set d.Symm) : d.Inv G ⊤ := fun _ _ _ _ => Submodule.mem_top

theorem D_mono {V V' : Submodule k T} (h : V ≤ V') : d.D V ≤ d.D V' := by
  unfold D img
  exact iSup₂_mono fun j _ => Submodule.map_mono (inf_le_inf_right _ h)

/-- `h_* ≥ dim T - b_*`. -/
theorem m_ge {G : Set d.Symm} {S : Submodule k T} {bstar : ℕ} (h : d.Hyp G S bstar) :
    (finrank k T : ℤ) - bstar ≤ d.m S := by
  have h1 := h.max ⊤ (d.inv_top G)
  have h2 : d.m (⊤ : Submodule k T) = (finrank k T : ℤ) - (finrank k (d.D ⊤) : ℤ) := by
    simp [m]
  have h3 : (finrank k (d.D ⊤) : ℤ) ≤ bstar := by exact_mod_cast h.hb
  omega

/-- Rank–nullity for a restriction. -/
theorem finrank_map_add_inf_ker {N : Type*} [AddCommGroup N] [Module k N]
    (f : T →ₗ[k] N) (p : Submodule k T) :
    finrank k (p.map f) + finrank k (p ⊓ LinearMap.ker f : Submodule k T) = finrank k p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-- Formula (10). -/
theorem lemma10 {G : Set d.Symm} {S : Submodule k T} {bstar : ℕ} (h : d.Hyp G S bstar) :
    d.Lemma10 S bstar := by
  have h1 := d.m_ge h
  have hS := finrank_map_add_inf_ker d.evT S
  have hT := finrank_map_add_inf_ker d.evT (⊤ : Submodule k T)
  have hle : finrank k (S ⊓ LinearMap.ker d.evT : Submodule k T)
      ≤ finrank k (⊤ ⊓ LinearMap.ker d.evT : Submodule k T) :=
    Submodule.finrank_mono (inf_le_inf_right _ le_top)
  have htop : finrank k (⊤ : Submodule k T) = finrank k T := finrank_top k T
  unfold Lemma10 rankT
  unfold m at h1
  omega

end Easy

end Data

end Castelnuovo.Partial
