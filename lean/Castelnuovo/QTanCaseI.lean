import Castelnuovo.QTanSymm

/-!
# Theorem Q, §4.1: the partial system of case I

Source: `sec4.tex`, §4.1, the table before Lemma `s4-input`, Lemma `s4-input` (eq:15), Lemma
`s4-17`, and the first half of the proof of Proposition `s4-16`.

Case I: `T = M_o`, `A_l = B_l`, target `E`; `Y = Z`, `C_l`; `b_* = δ_C = γ - κ_o`.
The condition of case I is `δ_B ≥ δ_C` and `u + δ_B - δ_C ≥ 2`, i.e. `β_o ≤ κ_o` and
`β_o + 2 ≤ u + κ_o`.

The output `WitP o I q` packages what the proof of Proposition `s4-16` uses: elements `v ∈ S`,
`y ∈ Y_I` with `⟨W v, y⟩ = 0`, `v(o) = 0`, `y|_I = 0`, (eq:17), and `v y` vanishing on
`J \ (I + q)` but not at `q` (the product step, Lemma `s1-product`).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Evaluation at a point, on a subspace. -/
def evU (U : Submodule L (Γ → L)) (x : Γ) : ↥U →ₗ[L] L :=
  (LinearMap.proj x : (Γ → L) →ₗ[L] L).comp U.subtype

@[simp] theorem evU_apply (U : Submodule L (Γ → L)) (x : Γ) (v : U) : evU U x v = (v : Γ → L) x :=
  rfl

/-- All evaluations at the points of `P`. -/
def evJ (U : Submodule L (Γ → L)) (P : Finset Γ) : ↥U →ₗ[L] ({x // x ∈ P} → L) :=
  LinearMap.pi fun j => evU U j

theorem finrank_evJ (U : Submodule L (Γ → L)) (P : Finset Γ) {V : Submodule L (Γ → L)}
    (hV : ∀ v ∈ U, (∀ j ∈ P, v j = 0) → v ∈ V) :
    finrank L U ≤ finrank L (LinearMap.range (evJ U P)) + finrank L V := by
  have h := LinearMap.finrank_range_add_finrank_ker (evJ U P)
  have h2 : finrank L (LinearMap.ker (evJ U P)) ≤ finrank L V := by
    rw [← Submodule.finrank_map_subtype_eq U]
    refine Submodule.finrank_mono fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    refine hV v v.2 fun j hj => ?_
    have := congrFun (LinearMap.mem_ker.1 hv) ⟨j, hj⟩
    simpa [evJ] using this
  omega

namespace Frame

variable (F : Frame L Γ)

/-- `J = H - o`. -/
abbrev Jt (o : Γ) := {x // x ∈ F.H.erase o}

theorem card_Jt {o : Γ} (ho : o ∈ F.H) : Fintype.card (F.Jt o) = F.S.r - 1 := by
  rw [Fintype.card_coe, Finset.card_erase_of_mem ho, F.card_H]

theorem adm_mem_iff {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (x : Γ) :
    g.π x ∈ F.H.erase o ↔ x ∈ F.H.erase o := by
  rw [Finset.mem_erase, Finset.mem_erase, ← h.2.1 x]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (by rw [e, h.2.2]), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (g.π.injective (e.trans h.2.2.symm)), h2⟩

/-- The permutation of `J` induced by an admissible symmetry. -/
def τ {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : Equiv.Perm (F.Jt o) :=
  g.π.subtypePerm (F.adm_mem_iff h)

@[simp] theorem τ_val {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (j : F.Jt o) :
    ((F.τ h j : F.Jt o) : Γ) = g.π j := rfl

/-- Every permutation of `J` is induced by an admissible symmetry (Lemma `s1-stab`(b)). -/
theorem exists_adm {o : Γ} (ho : o ∈ F.H) (τ' : Equiv.Perm (F.Jt o)) :
    ∃ g : Symm L Γ, ∃ h : F.Adm o g, F.τ h = τ' := by
  classical
  set π := τ'.extendDomain (Equiv.refl {x // x ∈ F.H.erase o}) with hπ
  have hin : ∀ x (hx : x ∈ F.H.erase o), π x = τ' ⟨x, hx⟩ := fun x hx => by
    rw [hπ, Equiv.Perm.extendDomain_apply_subtype _ _ hx]; rfl
  have hout : ∀ x, x ∉ F.H.erase o → π x = x := fun x hx => by
    rw [hπ, Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
  have hpresπ : F.PresH π := by
    intro q
    by_cases hq : q ∈ F.H.erase o
    · rw [hin q hq]
      exact ⟨fun _ => Finset.mem_of_mem_erase (τ' ⟨q, hq⟩).2,
        fun _ => Finset.mem_of_mem_erase hq⟩
    · rw [hout q hq]
  obtain ⟨g, hg, hpres, hon⟩ := F.exists_good_onH π hpresπ
  have hoo : g.π o = o := by rw [hon o ho]; exact hout o (Finset.notMem_erase o _)
  refine ⟨g, ⟨hg, hpres, hoo⟩, ?_⟩
  ext j
  show g.π j = _
  rw [hon j (Finset.mem_of_mem_erase j.2), hin j j.2]

theorem adm_stab_part {o : Γ} (ho : o ∈ F.H) {g : Symm L Γ} (h : F.Adm o g)
    {U : Submodule L (Γ → L)} (hU : g.Stab U) : g.Stab (F.part U o) := fun x hx => by
  have := F.act_part h.1 h.2.1 hU ho hx
  rwa [h.2.2] at this

/-- The data `WitP o I q` used in the proof of Proposition `s4-16`. -/
def WitP (o : Γ) (I : Finset Γ) (q : Γ) : Prop :=
  ∃ v y : Γ → L,
    (∀ w ∈ F.S.W, ∑ x, w x * v x * y x = 0) ∧ v o = 0 ∧ (∀ j ∈ I, y j = 0) ∧
    (∀ j ∈ I, ∀ l ∈ F.H, l ≠ j → F.prB (F.b j * F.b l) (v * y) + F.ρ l j * v l * y l = 0) ∧
    (∀ x ∈ F.H.erase o, x ∉ I → x ≠ q → v x * y x = 0) ∧ v q * y q ≠ 0

/-! ### Case I -/

section CaseI

variable {o : Γ}

theorem mem_vanW_of_M {j : Γ} (v : ↥(F.M o)) (hv : v ∈ LinearMap.ker (evU (F.M o) j)) :
    ((v : Γ → L)) ∈ van F.S.W {j} :=
  mem_van.2 ⟨F.part_mem v.2, fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact LinearMap.mem_ker.1 hv⟩

theorem mem_vanZ_of_Z {j : Γ} (y : ↥F.S.Z) (hy : y ∈ LinearMap.ker (evU F.S.Z j)) :
    ((y : Γ → L)) ∈ van F.S.Z {j} :=
  mem_van.2 ⟨y.2, fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact LinearMap.mem_ker.1 hy⟩

/-- `A_j = B_j` on `M_o(-j)`. -/
noncomputable def AI (o : Γ) (j : Γ) : ↥(F.M o) →ₗ[L] F.E :=
  Castelnuovo.Partial.extOn (evU (F.M o) j)
    ((F.B j).comp (LinearMap.codRestrict (van F.S.W {j})
      ((F.M o).subtype.comp (LinearMap.ker (evU (F.M o) j)).subtype)
      (fun v => F.mem_vanW_of_M v.1 v.2)))

theorem AI_apply (o j : Γ) (v : ↥(F.M o)) (hv : (v : Γ → L) j = 0) :
    F.AI o j v = F.B j ⟨v, mem_van.2 ⟨F.part_mem v.2, fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact hv⟩⟩ := by
  unfold AI
  rw [Castelnuovo.Partial.extOn_apply _ _ v hv]
  rfl

/-- `C_j` on `Z(-j)`. -/
noncomputable def CI (j : Γ) : ↥F.S.Z →ₗ[L] Module.Dual L F.E :=
  Castelnuovo.Partial.extOn (evU F.S.Z j)
    ((F.C j).comp (LinearMap.codRestrict (van F.S.Z {j})
      (F.S.Z.subtype.comp (LinearMap.ker (evU F.S.Z j)).subtype)
      (fun v => F.mem_vanZ_of_Z v.1 v.2)))

theorem CI_apply (j : Γ) (y : ↥F.S.Z) (hy : (y : Γ → L) j = 0) :
    F.CI j y = F.C j ⟨y, mem_van.2 ⟨y.2, fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact hy⟩⟩ := by
  unfold CI
  rw [Castelnuovo.Partial.extOn_apply _ _ y hy]
  rfl

/-- The partial system of case I. -/
noncomputable def dI (o : Γ) :
    Castelnuovo.Partial.Data L (F.Jt o) ↥(F.M o) ↥F.S.Z F.E where
  eT j := evU (F.M o) j
  eY j := evU F.S.Z j
  A j := F.AI o j
  C j := F.CI j

theorem pairI {l j : Γ} (v : ↥(F.M o)) (hv : (v : Γ → L) l = 0) (y : ↥F.S.Z)
    (hy : (y : Γ → L) j = 0) :
    F.CI j y (F.AI o l v) = F.prB (F.b l * v) (F.b j * y) := by
  rw [F.AI_apply o l v hv, F.CI_apply j y hy, B_apply]
  rfl

theorem exchI : (F.dI o).Exchange := by
  intro j l _ v hvj hvl y hyj hyl
  show F.CI l y (F.AI o j v) = F.CI j y (F.AI o l v)
  rw [F.pairI v hvj y hyl, F.pairI v hvl y hyj, F.prB_exch]

theorem AI_act (ho : o ∈ F.H) {g : Symm L Γ} (h : F.Adm o g) (j : F.Jt o) (v : ↥(F.M o))
    (hv : (v : Γ → L) j = 0) :
    F.AI o (g.π j) (g.actEquiv (F.M o) (F.adm_stab_part ho h h.1.1)
      (F.adm_stab_part ho h.inv h.inv.1.1) v) = F.qmap h (F.AI o j v) := by
  have hgv : (g.act v) (g.π j) = 0 := by rw [Symm.act_apply_π, hv, map_zero]
  rw [F.AI_apply o _ _ hgv, F.AI_apply o j v hv]
  exact F.B_act h (Finset.mem_of_mem_erase j.2) ⟨(v : Γ → L), _⟩ _

theorem CI_act {g : Symm L Γ} (h : F.Adm o g) (j : F.Jt o) (y : ↥F.S.Z)
    (hy : (y : Γ → L) j = 0) (x : F.E) :
    F.CI (g.π j) (g.actEquiv F.S.Z (Setting.Good.Z F.S h.1) (Setting.Good.Z F.S h.inv.1) y)
      (F.qmap h x) = F.cA h * g.σ (F.CI j y x) := by
  have hgy : (g.act y) (g.π j) = 0 := by rw [Symm.act_apply_π, hy, map_zero]
  rw [F.CI_apply _ _ hgy, F.CI_apply j y hy]
  exact F.C_act h (Finset.mem_of_mem_erase j.2) ⟨(y : Γ → L), _⟩ _ x

/-- The symmetry of the case-I system given by an admissible symmetry. -/
noncomputable def symI (ho : o ∈ F.H) {g : Symm L Γ} (h : F.Adm o g) : (F.dI o).Symm where
  σ := g.σ
  π := F.τ h
  gT := g.actEquiv (F.M o) (F.adm_stab_part ho h h.1.1) (F.adm_stab_part ho h.inv h.inv.1.1)
  gY := g.actEquiv F.S.Z (Setting.Good.Z F.S h.1) (Setting.Good.Z F.S h.inv.1)
  gE := F.qEquiv h
  gT_smul c v := Subtype.ext (g.act_smul c v)
  gY_smul c y := Subtype.ext (g.act_smul c y)
  gE_smul c x := (F.qmap h).map_smulₛₗ c x
  lamT _ := 1
  lamT_ne _ := one_ne_zero
  eT_map j v := by rw [one_mul]; exact g.act_apply_π _ _
  lamY _ := 1
  lamY_ne _ := one_ne_zero
  eY_map j y := by rw [one_mul]; exact g.act_apply_π _ _
  mu _ := 1
  mu_ne _ := one_ne_zero
  A_map j v hv := by rw [one_smul]; exact F.AI_act ho h j v hv
  nu _ := F.cA h
  nu_ne _ := F.cA_ne h
  C_map j y hy x := F.CI_act h j y hy x

/-- The full set of symmetries. -/
def GI (ho : o ∈ F.H) : Set (F.dI o).Symm :=
  {s | ∃ g : Symm L Γ, ∃ h : F.Adm o g, s = F.symI ho h}

theorem permI (ho : o ∈ F.H) : ∀ τ' : Equiv.Perm (F.Jt o), ∃ g ∈ F.GI ho, g.π = τ' := by
  intro τ'
  obtain ⟨g, h, hτ⟩ := F.exists_adm ho τ'
  exact ⟨F.symI ho h, ⟨g, h, rfl⟩, hτ⟩

theorem D_top_le_I (ho : o ∈ F.H) :
    (F.dI o).D ⊤ ≤ (LinearMap.range (F.C o)).dualCoannihilator := by
  unfold Castelnuovo.Partial.Data.D Castelnuovo.Partial.Data.img
  refine iSup₂_le fun j _ => ?_
  rintro x hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
  have hvj : (v : Γ → L) j = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
  rw [Submodule.mem_dualCoannihilator]
  rintro φ ⟨y, rfl⟩
  show F.C o y (F.AI o j v) = 0
  rw [F.AI_apply o j v hvj, B_apply, C_mk]
  exact F.eq7_M ho (Finset.mem_of_mem_erase j.2) (Finset.ne_of_mem_erase j.2) v.2 hvj
    (mem_van.1 y.2).1 ((mem_van.1 y.2).2 o (Finset.mem_singleton_self o))

theorem finrank_D_top_I (ho : o ∈ F.H) : finrank L ((F.dI o).D ⊤) ≤ F.S.γ - F.κ o := by
  have h1 := Submodule.finrank_mono (F.D_top_le_I ho)
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range (F.C o))
  rw [F.finrank_E] at h2
  unfold κ
  omega

theorem rankT_I : F.S.r - F.β o - 1 ≤ (F.dI o).rankT ⊤ := by
  have h1 := finrank_evJ (F.M o) (F.H.erase o) (V := van F.S.W F.H) (fun v hv hvJ =>
    mem_van.2 ⟨F.part_mem hv, fun j hj => by
      by_cases hjo : j = o
      · rw [hjo]; exact F.part_self hv
      · exact hvJ j (Finset.mem_erase.2 ⟨hjo, hj⟩)⟩)
  rw [F.finrank_vanH] at h1
  have h2 := F.finrank_M o
  have h3 : (F.dI o).rankT ⊤ = finrank L (LinearMap.range (evJ (F.M o) (F.H.erase o))) := by
    unfold Castelnuovo.Partial.Data.rankT; rw [Submodule.map_top]; rfl
  omega

theorem rankY_I (ho : o ∈ F.H) : min F.S.z (F.S.r - 1) ≤ (F.dI o).rankY := by
  have h1 := finrank_evJ F.S.Z (F.H.erase o) (V := van F.S.Z (F.H.erase o)) (fun v hv hvJ =>
    mem_van.2 ⟨hv, hvJ⟩)
  rw [F.S.finrank_van_Z, F.S.finrank_Z, Finset.card_erase_of_mem ho, F.card_H] at h1
  have h3 : (F.dI o).rankY = finrank L (LinearMap.range (evJ F.S.Z (F.H.erase o))) := rfl
  omega

/-- **Case I of §4.1** (Lemma `s4-input`, Lemma `s4-17`, Proposition `s3-main`, and the product
step of Proposition `s4-16`). -/
theorem witI (ho : o ∈ F.H) (hcase : F.β o ≤ F.κ o ∧ F.β o + 2 ≤ F.S.r - 1 - F.S.γ + F.κ o)
    {I : Finset Γ} (hI : I ⊆ F.H.erase o) (hIβ : I.card ≤ F.β o) {q : Γ}
    (hq : q ∈ F.H.erase o) (hqI : q ∉ I) : F.WitP o I q := by
  classical
  set G := F.GI ho
  obtain ⟨S, hSinv, hSmax⟩ := (F.dI o).exists_max G
  have hD := F.finrank_D_top_I ho
  have hT := F.rankT_I (o := o)
  have hY := F.rankY_I ho
  have hz := F.z_eq
  have hκ := F.κ_le o
  have hγ := F.hγ
  have hεle := (Setting.ε_le_one : F.S.ε ≤ 1)
  have hJ := F.card_Jt ho
  have hyp : (F.dI o).Hyp G S (F.S.γ - F.κ o) :=
    { perm := F.permI ho
      exch := F.exchI
      inv := hSinv
      max := hSmax
      hb := hD
      hl := by omega }
  set I' : Finset (F.Jt o) := I.subtype (· ∈ F.H.erase o) with hI'
  have hI'c : I'.card = I.card := by
    rw [hI', Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hI hx]
  have hbS : finrank L ((F.dI o).D S) ≤ F.S.γ - F.κ o :=
    (Submodule.finrank_mono ((F.dI o).D_mono le_top)).trans hD
  have hrY : I'.card + finrank L ((F.dI o).D S) + 1 ≤ (F.dI o).rankY := by
    rw [hI'c]; omega
  have hsum : Fintype.card (F.Jt o) + 1 + (F.S.γ - F.κ o) ≤ (F.dI o).rankT ⊤ + (F.dI o).rankY := by
    rcases le_total F.S.z (F.S.r - 1) with hzr | hzr
    · rw [min_eq_left hzr] at hY; omega
    · rw [min_eq_right hzr] at hY; omega
  have hqI' : (⟨q, hq⟩ : F.Jt o) ∉ I' := by
    rw [hI', Finset.mem_subtype]; exact hqI
  obtain ⟨v, hvS, y, hyY, hvq, hyq, hrest⟩ := (F.dI o).exists_prod hyp hrY hsum hqI'
  obtain ⟨hy0, hyD⟩ := (F.dI o).mem_YI.1 hyY
  have hvW : (v : Γ → L) ∈ F.S.W := F.part_mem v.2
  refine ⟨v, y, fun w hw => F.S.pair_Z hw hvW y.2, F.part_self v.2, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hy0 ⟨j, hI hj⟩ (by rw [hI', Finset.mem_subtype]; exact hj)
  · intro j hj l hl hlj
    have hjH : j ∈ F.H.erase o := hI hj
    have hyj : (y : Γ → L) j = 0 := hy0 ⟨j, hjH⟩ (by rw [hI', Finset.mem_subtype]; exact hj)
    have hratio : ∀ x ∈ F.part F.S.W j, ∀ x' ∈ F.S.W, F.b j * x = F.a * x' →
        x' l = F.ρ l j * x l := fun x hx x' hx' e =>
      F.ratio_M (Finset.mem_of_mem_erase hjH) hl hlj hx hx' e
    by_cases hlo : l = o
    · -- `l = o`: `v ∈ M_o` has a partner
      subst hlo
      refine F.eq17_core (U := F.S.W) (UY := F.S.Z)
        (fun w hw x hx y hy => F.S.pair_Z hw hx hy) hratio hl y.2 (Submodule.zero_mem _) 0
        (by simp [F.part_self v.2]) ?_
      obtain ⟨v', hv', ev⟩ := v.2.2
      rw [zero_smul, sub_zero, ev, F.prB_a_left _ _ (fun q hq => F.b_mul_H hyj hq)]
      have := F.S.pair_Z (F.b_W j) hv' y.2
      rw [← this]
      exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
    · have hlJ : l ∈ F.H.erase o := Finset.mem_erase.2 ⟨hlo, hl⟩
      obtain ⟨κ, hκK, hκl⟩ := Castelnuovo.Partial.Data.nz_Kj hyp
        (j := (⟨j, hjH⟩ : F.Jt o)) (l := ⟨l, hlJ⟩) (fun e => hlj (congrArg Subtype.val e))
      have hκS := (Submodule.mem_inf.1 ((F.dI o).Kj_le S _ hκK)).1
      have hκj : (κ : Γ → L) j = 0 := LinearMap.mem_ker.1 ((F.dI o).Kj_le_ker S _ hκK)
      have hκA : F.AI o j κ = 0 := by
        unfold Castelnuovo.Partial.Data.Kj at hκK
        exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hκK).2
      have hκpart : (κ : Γ → L) ∈ F.part F.S.W j := by
        rw [F.AI_apply o j κ hκj] at hκA
        exact ⟨mem_van.2 ⟨F.part_mem κ.2, fun x hx => by
          rw [Finset.mem_singleton.1 hx]; exact hκj⟩, (F.B_eq_zero_iff j _).1 hκA⟩
      set c := (v : Γ → L) l / (κ : Γ → L) l
      have hκl' : (κ : Γ → L) l ≠ 0 := hκl
      have hv'l : ((v - c • κ : ↥(F.M o)) : Γ → L) l = 0 := by
        simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, c, div_mul_cancel₀ _ hκl', sub_self]
      refine F.eq17_core (U := F.S.W) (UY := F.S.Z)
        (fun w hw x hx y hy => F.S.pair_Z hw hx hy) hratio hl y.2 hκpart c hv'l ?_
      have hmem : (F.dI o).A ⟨l, hlJ⟩ (v - c • κ) ∈ (F.dI o).D S :=
        (F.dI o).A_mem_D (S.sub_mem hvS (S.smul_mem _ hκS)) hv'l
      have h0 := hyD ⟨j, hjH⟩ (by rw [hI', Finset.mem_subtype]; exact hj) _ hmem
      change F.CI j y (F.AI o l (v - c • κ)) = 0 at h0
      rw [F.pairI _ hv'l y hyj] at h0
      exact h0
  · intro x hx hxI hxq
    rcases hrest ⟨x, hx⟩ (by rw [hI', Finset.mem_subtype]; exact hxI)
      (fun e => hxq (congrArg Subtype.val e)) with h | h
    · change (v : Γ → L) x = 0 at h; rw [h, zero_mul]
    · change (y : Γ → L) x = 0 at h; rw [h, mul_zero]
  · exact mul_ne_zero hvq hyq

end CaseI

end Frame

end Castelnuovo.Q
