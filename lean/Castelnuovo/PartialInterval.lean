import Castelnuovo.PartialSymm

/-!
# Partially defined linear maps: the single-deletion interval, formula (12)

Source: `eh_quadratic.md`, §3.1. If `K_j ⊆ V ⊆ S(-j)` then `m(V) ≤ m(S) - 1`.

The proof follows the source. One simplification: instead of using that `m(X_I)` depends only on
`|I|`, a set `I` of maximal cardinality with `m(X_I) ≥ λ` is fixed, and symmetry is used only
through transpositions.
-/

namespace Castelnuovo.Partial

open Module Submodule

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]
variable {T Y E : Type*} [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup E] [Module k E]
variable [FiniteDimensional k T] [FiniteDimensional k E]

omit [FiniteDimensional k E] in
/-- A nonempty family of subspaces closed under sums has a largest member. -/
theorem exists_largest (P : Submodule k T → Prop) (hne : ∃ U, P U)
    (hsup : ∀ U V, P U → P V → P (U ⊔ V)) : ∃ X, P X ∧ ∀ U, P U → U ≤ X := by
  classical
  let Q : ℕ → Prop := fun n => ∃ U, P U ∧ finrank k U = n
  obtain ⟨U0, hU0⟩ := hne
  have hb : ∀ U : Submodule k T, finrank k U ≤ finrank k T := fun U => Submodule.finrank_le U
  have hspec : ∃ U, P U ∧ finrank k U = Nat.findGreatest Q (finrank k T) :=
    Nat.findGreatest_spec (P := Q) (hb U0) ⟨U0, hU0, rfl⟩
  obtain ⟨X, hX, hXn⟩ := hspec
  refine ⟨X, hX, fun U hU => ?_⟩
  have h1 : finrank k (U ⊔ X : Submodule k T) ≤ finrank k X := by
    rw [hXn]
    exact Nat.le_findGreatest (P := Q) (hb _) ⟨U ⊔ X, hsup U X hU hX, rfl⟩
  have h2 : X = U ⊔ X := Submodule.eq_of_le_of_finrank_le le_sup_right h1
  rw [h2]
  exact le_sup_left

omit [FiniteDimensional k E] in
theorem finrank_le_inf_ker_add_one (e : T →ₗ[k] k) (V : Submodule k T) :
    finrank k V ≤ finrank k (V ⊓ LinearMap.ker e : Submodule k T) + 1 := by
  have h := Data.finrank_map_add_inf_ker e V
  have h1 : finrank k (V.map e) ≤ 1 := by
    have := Submodule.finrank_le (V.map e)
    simpa using this
  omega

namespace Data

variable {d : Data k J T Y E} {G : Set d.Symm} {S : Submodule k T} {bstar : ℕ}

/-- `V` has a nonzero value at the mark `l`. -/
def Nz (d : Data k J T Y E) (V : Submodule k T) (l : J) : Prop := ∃ v ∈ V, d.eT l v ≠ 0

/-- The interval `K_j ⊆ V ⊆ S(-j)`. -/
def Small (d : Data k J T Y E) (S : Submodule k T) (j : J) (V : Submodule k T) : Prop :=
  d.Kj S j ≤ V ∧ V ≤ S ⊓ LinearMap.ker (d.eT j)

/-- The interval `K_j ⊆ V ⊆ S`. -/
def Big (d : Data k J T Y E) (S : Submodule k T) (j : J) (V : Submodule k T) : Prop :=
  d.Kj S j ≤ V ∧ V ≤ S

omit [Fintype J] [DecidableEq J] [FiniteDimensional k T] [FiniteDimensional k E] in
theorem Kj_le (d : Data k J T Y E) (S : Submodule k T) (j : J) :
    d.Kj S j ≤ S ⊓ LinearMap.ker (d.eT j) := by
  unfold Kj; exact inf_le_left

omit [Fintype J] [DecidableEq J] [FiniteDimensional k T] [FiniteDimensional k E] in
theorem Kj_le_ker (d : Data k J T Y E) (S : Submodule k T) (j : J) :
    d.Kj S j ≤ LinearMap.ker (d.eT j) := (d.Kj_le S j).trans inf_le_right

omit [DecidableEq J] [FiniteDimensional k T] [FiniteDimensional k E] in
theorem mem_ker_evT (d : Data k J T Y E) {v : T} :
    v ∈ LinearMap.ker d.evT ↔ ∀ j, d.eT j v = 0 := by
  simp [evT, funext_iff]

theorem ker_ev_add_two_le (h : d.Hyp G S bstar) :
    (finrank k (LinearMap.ker d.evT) : ℤ) + 2 ≤ d.m S := by
  have h1 := d.m_ge h
  have hT := finrank_map_add_inf_ker d.evT (⊤ : Submodule k T)
  rw [top_inf_eq, finrank_top] at hT
  have hl := h.hl
  unfold rankT at hl
  omega

omit [DecidableEq J] [FiniteDimensional k E] in
theorem exists_nz_of_lt (d : Data k J T Y E) (V : Submodule k T)
    (hV : finrank k (LinearMap.ker d.evT) < finrank k V) : ∃ l, d.Nz V l := by
  by_contra hcon
  have hle : V ≤ LinearMap.ker d.evT := by
    intro v hv
    rw [mem_ker_evT]
    intro j
    by_contra hne
    exact hcon ⟨j, v, hv, hne⟩
  have := Submodule.finrank_mono hle
  omega

theorem m_sub_one_le (d : Data k J T Y E) (V : Submodule k T) (j : J) :
    d.m V - 1 ≤
      finrank k (V ⊓ LinearMap.ker (d.eT j) ⊓ LinearMap.ker (d.A j) : Submodule k T) := by
  have h1 := finrank_map_add_inf_ker (d.A j) (V ⊓ LinearMap.ker (d.eT j))
  have h2 := finrank_le_inf_ker_add_one (d.eT j) V
  have h3 : finrank k ((V ⊓ LinearMap.ker (d.eT j)).map (d.A j)) ≤ finrank k (d.D V) := by
    apply Submodule.finrank_mono
    rw [D_eq_iSup]
    exact le_iSup (fun j => (V ⊓ LinearMap.ker (d.eT j)).map (d.A j)) j
  unfold m
  omega

theorem Kj_map (h : d.Hyp G S bstar) {g : d.Symm} (hg : g ∈ G) (j : J) :
    g.mapT (d.Kj S j) = d.Kj S (g.π j) := by
  rw [g.mapT_Kj, g.mapT_eq_of_inv h.inv hg]

theorem small_map (h : d.Hyp G S bstar) {g : d.Symm} (hg : g ∈ G) {j : J} {V : Submodule k T}
    (hV : d.Small S j V) : d.Small S (g.π j) (g.mapT V) := by
  refine ⟨?_, ?_⟩
  · have := g.mapT_mono hV.1
    rwa [Kj_map h hg] at this
  · have := g.mapT_mono hV.2
    rwa [g.mapT_inf_ker, g.mapT_eq_of_inv h.inv hg] at this

theorem big_map (h : d.Hyp G S bstar) {g : d.Symm} (hg : g ∈ G) {j : J} {V : Submodule k T}
    (hV : d.Big S j V) : d.Big S (g.π j) (g.mapT V) := by
  refine ⟨?_, ?_⟩
  · have := g.mapT_mono hV.1
    rwa [Kj_map h hg] at this
  · have := g.mapT_mono hV.2
    rwa [g.mapT_eq_of_inv h.inv hg] at this

omit [FiniteDimensional k T] [FiniteDimensional k E] in
/-- A subspace fixed by a symmetry over the transposition `(l0 l)` with a nonzero value at `l0`
has a nonzero value at `l`. -/
theorem nz_swap (hperm : ∀ π : Equiv.Perm J, ∃ g ∈ G, g.π = π) {V : Submodule k T} {l0 l : J}
    (hl0 : d.Nz V l0) (hfix : ∀ g ∈ G, g.π = Equiv.swap l0 l → g.mapT V = V) : d.Nz V l := by
  obtain ⟨g, hg, hπ⟩ := hperm (Equiv.swap l0 l)
  have := (g.exists_ne_mapT V l0).2 hl0
  rw [hfix g hg hπ, hπ, Equiv.swap_apply_left] at this
  exact this

/-- `K_j` has a nonzero value at every other mark. -/
theorem nz_Kj (h : d.Hyp G S bstar) {j l : J} (hlj : l ≠ j) : d.Nz (d.Kj S j) l := by
  have h1 := d.ker_ev_add_two_le h
  have h2 := d.m_sub_one_le S j
  obtain ⟨l0, hl0⟩ := d.exists_nz_of_lt (d.Kj S j) (by unfold Kj; omega)
  have hl0j : l0 ≠ j := by
    intro e
    rw [e] at hl0
    obtain ⟨v, hv, hne⟩ := hl0
    exact hne (LinearMap.mem_ker.1 (d.Kj_le_ker S j hv))
  refine nz_swap h.perm hl0 (fun g hg hπ => ?_)
  have hj : g.π j = j := by
    rw [hπ]; exact Equiv.swap_apply_of_ne_of_ne hl0j.symm hlj.symm
  rw [Kj_map h hg, hj]

theorem small_noLoss (h : d.Hyp G S bstar) {j : J} {U V : Submodule k T}
    (hU : d.Small S j U) (hV : d.Small S j V) (l : J) : NoLossAt (d.eT l) U V := by
  intro hUl _
  by_cases hlj : l = j
  · rw [hlj] at hUl
    obtain ⟨u, hu, hne⟩ := hUl
    exact absurd (LinearMap.mem_ker.1 (Submodule.mem_inf.1 (hU.2 hu)).2) hne
  · obtain ⟨x, hx, hne⟩ := nz_Kj h hlj
    exact ⟨x, Submodule.mem_inf.2 ⟨hU.1 hx, hV.1 hx⟩, hne⟩

/-- Formula (12). -/
theorem lemma12 (h : d.Hyp G S bstar) : d.Lemma12 S := by
  classical
  intro j0 V0 hK0 hV0
  have hSm0 : d.Small S j0 V0 := ⟨hK0, hV0⟩
  -- the maximum of `m` over all the small intervals
  obtain ⟨lam, ⟨j1, V1, hSm1, hm1⟩, hlam⟩ : ∃ z : ℤ, (∃ j V, d.Small S j V ∧ d.m V = z) ∧
      ∀ z', (∃ j V, d.Small S j V ∧ d.m V = z') → z' ≤ z := by
    refine Int.exists_greatest_of_bdd ⟨(finrank k T : ℤ), ?_⟩ ⟨d.m V0, j0, V0, hSm0, rfl⟩
    rintro z ⟨j, V, -, rfl⟩
    have := Submodule.finrank_le V
    unfold m
    omega
  have hle : ∀ j V, d.Small S j V → d.m V ≤ lam := fun j V hV => hlam _ ⟨j, V, hV, rfl⟩
  suffices hlt : lam < d.m S by
    have := hle j0 V0 hSm0
    omega
  by_contra hcon'
  have hcon : d.m S ≤ lam := not_lt.1 hcon'
  have hN := d.ker_ev_add_two_le h
  -- every interval attains `lam`
  have hatt : ∀ j, ∃ V, d.Small S j V ∧ d.m V = lam := by
    intro j
    obtain ⟨g, hg, hπ⟩ := h.perm (Equiv.swap j1 j)
    refine ⟨g.mapT V1, ?_, ?_⟩
    · have := small_map h hg hSm1
      rwa [hπ, Equiv.swap_apply_left] at this
    · rw [g.m_mapT, hm1]
  have hXex : ∀ j, ∃ X, (d.Small S j X ∧ d.m X = lam) ∧
      ∀ U, (d.Small S j U ∧ d.m U = lam) → U ≤ X := by
    intro j
    refine exists_largest (fun X => d.Small S j X ∧ d.m X = lam) (hatt j) ?_
    rintro U V ⟨hU, hmU⟩ ⟨hV, hmV⟩
    have hs := d.m_super_zero U V (small_noLoss h hU hV)
    have hSup : d.Small S j (U ⊔ V) := ⟨hU.1.trans le_sup_left, sup_le hU.2 hV.2⟩
    have hInf : d.Small S j (U ⊓ V) := ⟨le_inf hU.1 hV.1, inf_le_left.trans hU.2⟩
    have h1 := hle j _ hSup
    have h2 := hle j _ hInf
    exact ⟨hSup, by omega⟩
  choose X hX hXmax using hXex
  have hXker : ∀ i, X i ≤ LinearMap.ker (d.eT i) := fun i => (hX i).1.2.trans inf_le_right
  have hXmap_le : ∀ g ∈ G, ∀ j, g.mapT (X j) ≤ X (g.π j) := fun g hg j =>
    hXmax _ _ ⟨small_map h hg (hX j).1, by rw [g.m_mapT, (hX j).2]⟩
  have hXmap : ∀ g ∈ G, ∀ j, g.mapT (X j) = X (g.π j) := by
    intro g hg j
    refine Submodule.eq_of_le_of_finrank_le (hXmap_le g hg j) ?_
    obtain ⟨g', hg', hπ'⟩ := h.perm g.π.symm
    have := Submodule.finrank_mono (hXmap_le g' hg' (g.π j))
    rw [hπ', Equiv.symm_apply_apply, g'.finrank_mapT] at this
    rw [g.finrank_mapT]
    exact this
  -- intersections
  obtain ⟨XI, hXI⟩ : ∃ XI : Finset J → Submodule k T, ∀ I, XI I = ⨅ i ∈ I, X i :=
    ⟨_, fun _ => rfl⟩
  have hXI_mem : ∀ I x, x ∈ XI I ↔ ∀ i ∈ I, x ∈ X i := by
    intro I x
    rw [hXI]
    simp only [Submodule.mem_iInf]
  have hXI_le : ∀ I i, i ∈ I → XI I ≤ X i := by
    intro I i hi
    rw [hXI]
    exact iInf₂_le i hi
  have hXI_ins : ∀ I j, XI (insert j I) = X j ⊓ XI I := by
    intro I j
    rw [hXI, hXI, Finset.iInf_insert]
  have hXI_single : ∀ j, XI {j} = X j := by
    intro j
    rw [hXI]
    simp
  have hXI_map : ∀ g ∈ G, ∀ I, (∀ i ∈ I, g.π i = i) → g.mapT (XI I) = XI I := by
    intro g hg I hfix
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx
      rw [hXI_mem] at hv ⊢
      intro i hi
      have h1 := g.gT_mem_mapT (hv i hi)
      rw [hXmap g hg, hfix i hi] at h1
      exact h1
    · intro hx
      rw [hXI_mem] at hx
      refine g.mem_mapT.2 ⟨g.gT.symm x, ?_, g.gT.apply_symm_apply x⟩
      rw [hXI_mem]
      intro i hi
      have h1 : x ∈ g.mapT (X i) := by
        rw [hXmap g hg, hfix i hi]
        exact hx i hi
      obtain ⟨v, hv, he⟩ := g.mem_mapT.1 h1
      have hvx : g.gT.symm x = v := by rw [← he, g.gT.symm_apply_apply]
      rw [hvx]
      exact hv
  -- a set of maximal size with `m (X_I) ≥ lam`
  obtain ⟨I, hIne, hIm, hImax⟩ : ∃ I : Finset J, I.Nonempty ∧ lam ≤ d.m (XI I) ∧
      ∀ I' : Finset J, I'.Nonempty → lam ≤ d.m (XI I') → I'.card ≤ I.card := by
    let Q : ℕ → Prop := fun n => ∃ I : Finset J, I.Nonempty ∧ lam ≤ d.m (XI I) ∧ I.card = n
    have hb : ∀ I : Finset J, I.card ≤ Fintype.card J := fun I => Finset.card_le_univ I
    have hQ1 : Q ({j0} : Finset J).card :=
      ⟨{j0}, Finset.singleton_nonempty j0, by rw [hXI_single, (hX j0).2], rfl⟩
    have hspec : ∃ I : Finset J, I.Nonempty ∧ lam ≤ d.m (XI I) ∧
        I.card = Nat.findGreatest Q (Fintype.card J) :=
      Nat.findGreatest_spec (P := Q) (hb _) hQ1
    obtain ⟨I, hI1, hI2, hI3⟩ := hspec
    refine ⟨I, hI1, hI2, fun I' h1 h2 => ?_⟩
    rw [hI3]
    exact Nat.le_findGreatest (P := Q) (hb I') ⟨I', h1, h2, rfl⟩
  have hXIS : XI I ≤ S := by
    obtain ⟨i, hi⟩ := hIne
    exact (hXI_le I i hi).trans ((hX i).1.2.trans inf_le_left)
  have hZex : ∀ j, j ∉ I → ∃ l, l ∉ I ∧ l ≠ j ∧ d.Nz (XI I ⊓ d.Kj S j) l := by
    intro j hj
    have h1 := d.m_sub_one_le (XI I) j
    have h2 : XI I ⊓ LinearMap.ker (d.eT j) ⊓ LinearMap.ker (d.A j) ≤ XI I ⊓ d.Kj S j := by
      unfold Kj
      exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (le_inf ((inf_le_left.trans inf_le_left).trans hXIS)
          (inf_le_left.trans inf_le_right)) inf_le_right)
    have h3 := Submodule.finrank_mono h2
    obtain ⟨l, hl⟩ := d.exists_nz_of_lt (XI I ⊓ d.Kj S j) (by omega)
    refine ⟨l, ?_, ?_, hl⟩
    · intro hlI
      obtain ⟨x, hx, hne⟩ := hl
      exact hne (LinearMap.mem_ker.1 (hXker l (hXI_le I l hlI (Submodule.mem_inf.1 hx).1)))
    · intro hlj
      rw [hlj] at hl
      obtain ⟨x, hx, hne⟩ := hl
      exact hne (LinearMap.mem_ker.1 (d.Kj_le_ker S j (Submodule.mem_inf.1 hx).2))
  have hZ : ∀ j, j ∉ I → ∀ l, l ∉ I → l ≠ j → d.Nz (XI I ⊓ d.Kj S j) l := by
    intro j hj l hlI hlj
    obtain ⟨l0, hl0I, hl0j, hl0⟩ := hZex j hj
    refine nz_swap h.perm hl0 (fun g hg hπ => ?_)
    have hfix : ∀ i ∈ I, g.π i = i := by
      intro i hi
      rw [hπ]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hl0I (e ▸ hi)) (fun e => hlI (e ▸ hi))
    have hgj : g.π j = j := by
      rw [hπ]; exact Equiv.swap_apply_of_ne_of_ne hl0j.symm hlj.symm
    rw [g.mapT_inf, hXI_map g hg I hfix, Kj_map h hg, hgj]
  have hsum : ∀ j, j ∉ I → lam + 1 ≤ d.m (XI I ⊔ X j) := by
    intro j hj
    have hnl : ∀ l, NoLossAt (d.eT l) (XI I) (X j) := by
      intro l hUl hVl
      by_cases hlI : l ∈ I
      · obtain ⟨u, hu, hne⟩ := hUl
        exact absurd (LinearMap.mem_ker.1 (hXker l (hXI_le I l hlI hu))) hne
      by_cases hlj : l = j
      · rw [hlj] at hVl
        obtain ⟨v, hv, hne⟩ := hVl
        exact absurd (LinearMap.mem_ker.1 (hXker j hv)) hne
      · obtain ⟨x, hx, hne⟩ := hZ j hj l hlI hlj
        exact ⟨x, Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hx).1,
          (hX j).1.1 (Submodule.mem_inf.1 hx).2⟩, hne⟩
    have hs := d.m_super_zero (XI I) (X j) hnl
    have h3 : d.m (XI I ⊓ X j) ≤ lam - 1 := by
      have heq : XI I ⊓ X j = XI (insert j I) := by rw [hXI_ins, inf_comm]
      rw [heq]
      by_contra hc
      have := hImax (insert j I) (Finset.insert_nonempty j I) (by omega)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
    have := (hX j).2
    omega
  have hIuniv : ∃ j, j ∉ I := by
    by_contra hc
    push Not at hc
    have hle' : XI I ≤ LinearMap.ker d.evT := by
      intro v hv
      rw [mem_ker_evT]
      intro i
      exact LinearMap.mem_ker.1 (hXker i (hXI_le I i (hc i) hv))
    have h1 := Submodule.finrank_mono hle'
    have h2 : d.m (XI I) ≤ finrank k (XI I) := by unfold m; omega
    omega
  -- the big intervals
  have hbig : ∀ j V, d.Big S j V → d.m V ≤ lam + 1 := by
    intro j V hV
    have hsm : d.Small S j (V ⊓ LinearMap.ker (d.eT j)) :=
      ⟨le_inf hV.1 (d.Kj_le_ker S j), inf_le_inf_right _ hV.2⟩
    have h1 := hle j _ hsm
    have h2 := finrank_le_inf_ker_add_one (d.eT j) V
    have h3 := Submodule.finrank_mono
      (d.D_mono (inf_le_left : V ⊓ LinearMap.ker (d.eT j) ≤ V))
    unfold m at h1 ⊢
    omega
  obtain ⟨jI, hjI⟩ := hIuniv
  have hbig0 : d.Big S jI (XI I ⊔ X jI) :=
    ⟨(hX jI).1.1.trans le_sup_right, sup_le hXIS ((hX jI).1.2.trans inf_le_left)⟩
  have hbatt : ∀ j, ∃ V, d.Big S j V ∧ d.m V = lam + 1 := by
    intro j
    obtain ⟨g, hg, hπ⟩ := h.perm (Equiv.swap jI j)
    refine ⟨g.mapT (XI I ⊔ X jI), ?_, ?_⟩
    · have := big_map h hg hbig0
      rwa [hπ, Equiv.swap_apply_left] at this
    · rw [g.m_mapT]
      have h1 := hsum jI hjI
      have h2 := hbig jI _ hbig0
      omega
  have hUex : ∀ j, ∃ U, (d.Big S j U ∧ d.m U = lam + 1) ∧
      ∀ V, (d.Big S j V ∧ d.m V = lam + 1) → V ≤ U := by
    intro j
    refine exists_largest (fun U => d.Big S j U ∧ d.m U = lam + 1) (hbatt j) ?_
    rintro U V ⟨hU, hmU⟩ ⟨hV, hmV⟩
    have hB : d.Big S j (U ⊔ V) := ⟨hU.1.trans le_sup_left, sup_le hU.2 hV.2⟩
    refine ⟨hB, ?_⟩
    have hup := hbig j _ hB
    by_cases hnz : d.Nz (U ⊓ V) j
    · have hnl : ∀ l, NoLossAt (d.eT l) U V := by
        intro l _ _
        by_cases hlj : l = j
        · rw [hlj]; exact hnz
        · obtain ⟨x, hx, hne⟩ := nz_Kj h hlj
          exact ⟨x, Submodule.mem_inf.2 ⟨hU.1 hx, hV.1 hx⟩, hne⟩
      have hs := d.m_super_zero U V hnl
      have := hbig j _ (⟨le_inf hU.1 hV.1, inf_le_left.trans hU.2⟩ : d.Big S j (U ⊓ V))
      omega
    · have hker : U ⊓ V ≤ LinearMap.ker (d.eT j) := by
        intro x hx
        rw [LinearMap.mem_ker]
        by_contra hne
        exact hnz ⟨x, hx, hne⟩
      have hsm : d.Small S j (U ⊓ V) :=
        ⟨le_inf hU.1 hV.1, le_inf (inf_le_left.trans hU.2) hker⟩
      have hs := d.m_super U V {j} (by
        intro l hl
        have hlj : l ≠ j := by simpa using hl
        intro _ _
        obtain ⟨x, hx, hne⟩ := nz_Kj h hlj
        exact ⟨x, Submodule.mem_inf.2 ⟨hU.1 hx, hV.1 hx⟩, hne⟩)
      have := hle j _ hsm
      simp only [Finset.card_singleton, Nat.cast_one] at hs
      omega
  choose U hU hUmax using hUex
  have hUmap_le : ∀ g ∈ G, ∀ j, g.mapT (U j) ≤ U (g.π j) := fun g hg j =>
    hUmax _ _ ⟨big_map h hg (hU j).1, by rw [g.m_mapT, (hU j).2]⟩
  have hUmap : ∀ g ∈ G, ∀ j, g.mapT (U j) = U (g.π j) := by
    intro g hg j
    refine Submodule.eq_of_le_of_finrank_le (hUmap_le g hg j) ?_
    obtain ⟨g', hg', hπ'⟩ := h.perm g.π.symm
    have := Submodule.finrank_mono (hUmap_le g' hg' (g.π j))
    rw [hπ', Equiv.symm_apply_apply, g'.finrank_mapT] at this
    rw [g.finrank_mapT]
    exact this
  have hXU : ∀ j, X j ≤ U j := by
    intro j
    have hnl : ∀ l, NoLossAt (d.eT l) (X j) (U j) := by
      intro l hXl _
      by_cases hlj : l = j
      · rw [hlj] at hXl
        obtain ⟨u, hu, hne⟩ := hXl
        exact absurd (LinearMap.mem_ker.1 (hXker j hu)) hne
      · obtain ⟨x, hx, hne⟩ := nz_Kj h hlj
        exact ⟨x, Submodule.mem_inf.2 ⟨(hX j).1.1 hx, (hU j).1.1 hx⟩, hne⟩
    have hs := d.m_super_zero (X j) (U j) hnl
    have hsm : d.Small S j (X j ⊓ U j) :=
      ⟨le_inf (hX j).1.1 (hU j).1.1, inf_le_left.trans (hX j).1.2⟩
    have h1 := hle j _ hsm
    have hB : d.Big S j (X j ⊔ U j) :=
      ⟨(hU j).1.1.trans le_sup_right, sup_le ((hX j).1.2.trans inf_le_left) (hU j).1.2⟩
    have h2 := hbig j _ hB
    have h3 := (hX j).2
    have h4 := (hU j).2
    have := hUmax j _ ⟨hB, by omega⟩
    exact le_sup_left.trans this
  have hXIU : ∀ j, XI I ≤ U j := by
    intro j
    by_cases hj : j ∈ I
    · exact (hXI_le I j hj).trans (hXU j)
    · have hB : d.Big S j (XI I ⊔ X j) :=
        ⟨(hX j).1.1.trans le_sup_right, sup_le hXIS ((hX j).1.2.trans inf_le_left)⟩
      have h1 := hsum j hj
      have h2 := hbig j _ hB
      have := hUmax j _ ⟨hB, by omega⟩
      exact le_sup_left.trans this
  -- the intersection of all `U j`
  obtain ⟨UP, hUP⟩ : ∃ UP : Finset J → Submodule k T, ∀ P, UP P = ⨅ i ∈ P, U i :=
    ⟨_, fun _ => rfl⟩
  have hUP_mem : ∀ P x, x ∈ UP P ↔ ∀ i ∈ P, x ∈ U i := by
    intro P x
    rw [hUP]
    simp only [Submodule.mem_iInf]
  obtain ⟨W, hW⟩ : ∃ W : Submodule k T, W = UP Finset.univ := ⟨_, rfl⟩
  have hW_U : ∀ i, W ≤ U i := by
    intro i x hx
    rw [hW, hUP_mem] at hx
    exact hx i (Finset.mem_univ i)
  have hW_le : ∀ P, W ≤ UP P := by
    intro P x hx
    rw [hUP_mem]
    exact fun i _ => hW_U i hx
  have hXIW : XI I ≤ W := by
    intro x hx
    rw [hW, hUP_mem]
    exact fun i _ => hXIU i hx
  have hWmap : ∀ g ∈ G, g.mapT W = W := by
    intro g hg
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := g.mem_mapT.1 hx
      rw [hW, hUP_mem]
      intro i _
      have h1 := g.gT_mem_mapT (hW_U (g.π.symm i) hv)
      rw [hUmap g hg, Equiv.apply_symm_apply] at h1
      exact h1
    · intro hx
      refine g.mem_mapT.2 ⟨g.gT.symm x, ?_, g.gT.apply_symm_apply x⟩
      rw [hW, hUP_mem]
      intro i _
      have h1 : x ∈ g.mapT (U i) := by
        rw [hUmap g hg]
        exact hW_U _ hx
      obtain ⟨v, hv, he⟩ := g.mem_mapT.1 h1
      have hvx : g.gT.symm x = v := by rw [← he, g.gT.symm_apply_apply]
      rw [hvx]
      exact hv
  have hWnz : ∀ l, d.Nz W l := by
    intro l
    obtain ⟨l0, -, -, x, hx, hne⟩ := hZex jI hjI
    have h0 : d.Nz W l0 := ⟨x, hXIW (Submodule.mem_inf.1 hx).1, hne⟩
    exact nz_swap h.perm h0 (fun g hg _ => hWmap g hg)
  have hUPm : ∀ P : Finset J, P.Nonempty → lam + 1 ≤ d.m (UP P) := by
    intro P hP
    refine Finset.Nonempty.cons_induction (motive := fun P _ => lam + 1 ≤ d.m (UP P)) ?_ ?_ hP
    · intro a
      have ha : UP {a} = U a := by rw [hUP]; simp
      rw [ha, (hU a).2]
    · intro a s has hs ih
      have hcons : UP (Finset.cons a s has) = U a ⊓ UP s := by
        rw [Finset.cons_eq_insert, hUP, hUP, Finset.iInf_insert]
      rw [hcons]
      have hnl : ∀ l, NoLossAt (d.eT l) (U a) (UP s) := by
        intro l _ _
        obtain ⟨x, hx, hne⟩ := hWnz l
        exact ⟨x, Submodule.mem_inf.2 ⟨hW_U a hx, hW_le s hx⟩, hne⟩
      have hsup := d.m_super_zero (U a) (UP s) hnl
      have hUPS : UP s ≤ S := by
        obtain ⟨i, hi⟩ := hs
        intro x hx
        rw [hUP_mem] at hx
        exact (hU i).1.2 (hx i hi)
      have hB : d.Big S a (U a ⊔ UP s) :=
        ⟨(hU a).1.1.trans le_sup_left, sup_le (hU a).1.2 hUPS⟩
      have h1 := hbig a _ hB
      have h2 := (hU a).2
      omega
  have hWinv : d.Inv G W := by
    intro g hg v hv
    have := g.gT_mem_mapT hv
    rwa [hWmap g hg] at this
  have h1 := h.max W hWinv
  have h2 := hUPm Finset.univ ⟨j0, Finset.mem_univ j0⟩
  rw [← hW] at h2
  omega

end Data

end Castelnuovo.Partial
