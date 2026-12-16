import Castelnuovo.QTanCaseI

/-!
# Theorem Q, §4.1: the partial system of case II

Source: `sec4.tex`, §4.1 (the table, Lemma `s4-input` case II, Lemma `s4-17`).

Case II: `T = N_o`, `A_l = C_l`, target `E' = E^∨`; `Y = W`, `C_l = B_l` (read through
`E → E^∨∨`); `b_* = δ_B = γ - β_o`. Case II is used when case I fails.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Frame

variable (F : Frame L Γ) {o : Γ}

theorem mem_vanZ_of_N {j : Γ} (v : ↥(F.N o)) (hv : v ∈ LinearMap.ker (evU (F.N o) j)) :
    ((v : Γ → L)) ∈ van F.S.Z {j} :=
  mem_van.2 ⟨F.part_mem v.2, fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact LinearMap.mem_ker.1 hv⟩

theorem mem_vanW_of_W {j : Γ} (y : ↥F.S.W) (hy : y ∈ LinearMap.ker (evU F.S.W j)) :
    ((y : Γ → L)) ∈ van F.S.W {j} :=
  mem_van.2 ⟨y.2, fun x hx => by
    rw [Finset.mem_singleton.1 hx]; exact LinearMap.mem_ker.1 hy⟩

/-- `A_j = C_j` on `N_o(-j)`. -/
noncomputable def AII (o : Γ) (j : Γ) : ↥(F.N o) →ₗ[L] Module.Dual L F.E :=
  Castelnuovo.Partial.extOn (evU (F.N o) j)
    ((F.C j).comp (LinearMap.codRestrict (van F.S.Z {j})
      ((F.N o).subtype.comp (LinearMap.ker (evU (F.N o) j)).subtype)
      (fun v => F.mem_vanZ_of_N v.1 v.2)))

theorem AII_apply (o j : Γ) (v : ↥(F.N o)) (hv : (v : Γ → L) j = 0) :
    F.AII o j v = F.C j ⟨v, mem_van.2 ⟨F.part_mem v.2, fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact hv⟩⟩ := by
  unfold AII
  rw [Castelnuovo.Partial.extOn_apply _ _ v hv]
  rfl

/-- `B_j` on `W(-j)`, read in `E^∨∨`. -/
noncomputable def CII (j : Γ) : ↥F.S.W →ₗ[L] Module.Dual L (Module.Dual L F.E) :=
  Castelnuovo.Partial.extOn (evU F.S.W j)
    ((Module.Dual.eval L F.E).comp ((F.B j).comp (LinearMap.codRestrict (van F.S.W {j})
      (F.S.W.subtype.comp (LinearMap.ker (evU F.S.W j)).subtype)
      (fun v => F.mem_vanW_of_W v.1 v.2))))

theorem CII_apply (j : Γ) (y : ↥F.S.W) (hy : (y : Γ → L) j = 0) (φ : Module.Dual L F.E) :
    F.CII j y φ = φ (F.B j ⟨y, mem_van.2 ⟨y.2, fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact hy⟩⟩) := by
  unfold CII
  rw [Castelnuovo.Partial.extOn_apply _ _ y hy]
  rfl

/-- The partial system of case II. -/
noncomputable def dII (o : Γ) :
    Castelnuovo.Partial.Data L (F.Jt o) ↥(F.N o) ↥F.S.W (Module.Dual L F.E) where
  eT j := evU (F.N o) j
  eY j := evU F.S.W j
  A j := F.AII o j
  C j := F.CII j

theorem pairII {l j : Γ} (v : ↥(F.N o)) (hv : (v : Γ → L) l = 0) (y : ↥F.S.W)
    (hy : (y : Γ → L) j = 0) :
    F.CII j y (F.AII o l v) = F.prB (F.b l * v) (F.b j * y) := by
  rw [F.CII_apply j y hy, F.AII_apply o l v hv, B_apply, C_mk, F.prB_comm]

theorem exchII : (F.dII o).Exchange := by
  intro j l _ v hvj hvl y hyj hyl
  show F.CII l y (F.AII o j v) = F.CII j y (F.AII o l v)
  rw [F.pairII v hvj y hyl, F.pairII v hvl y hyj, F.prB_exch]

theorem AII_act (ho : o ∈ F.H) {g : Symm L Γ} (h : F.Adm o g) (j : F.Jt o) (v : ↥(F.N o))
    (hv : (v : Γ → L) j = 0) :
    F.AII o (g.π j) (g.actEquiv (F.N o) (F.adm_stab_part ho h (Setting.Good.Z F.S h.1))
      (F.adm_stab_part ho h.inv (Setting.Good.Z F.S h.inv.1)) v) =
      F.cA h • F.dmap h (F.AII o j v) := by
  have hgv : (g.act v) (g.π j) = 0 := by rw [Symm.act_apply_π, hv, map_zero]
  rw [F.AII_apply o _ _ hgv, F.AII_apply o j v hv]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.smul_apply, dmap_apply, smul_eq_mul]
  conv_lhs => rw [← F.qmap_qmap_inv h x]
  exact F.C_act h (Finset.mem_of_mem_erase j.2) ⟨(v : Γ → L), _⟩ _ _

theorem CII_act {g : Symm L Γ} (h : F.Adm o g) (j : F.Jt o) (y : ↥F.S.W)
    (hy : (y : Γ → L) j = 0) (φ : Module.Dual L F.E) :
    F.CII (g.π j) (g.actEquiv F.S.W h.1.1 h.inv.1.1 y) (F.dmap h φ) = 1 * g.σ (F.CII j y φ) := by
  have hgy : (g.act y) (g.π j) = 0 := by rw [Symm.act_apply_π, hy, map_zero]
  rw [F.CII_apply _ _ hgy, F.CII_apply j y hy, one_mul, dmap_apply]
  have := F.B_act h (Finset.mem_of_mem_erase j.2) ⟨(y : Γ → L), mem_van.2 ⟨y.2, fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact hy⟩⟩
    (mem_van.2 ⟨h.1.1 _ y.2, fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hgy⟩)
  rw [show (⟨g.act (y : Γ → L), _⟩ : ↥(van F.S.W {g.π j})) =
    ⟨((g.actEquiv F.S.W h.1.1 h.inv.1.1 y : ↥F.S.W) : Γ → L), _⟩ from rfl] at this
  rw [this, F.qmap_inv_qmap]

/-- The symmetry of the case-II system given by an admissible symmetry. -/
noncomputable def symII (ho : o ∈ F.H) {g : Symm L Γ} (h : F.Adm o g) : (F.dII o).Symm where
  σ := g.σ
  π := F.τ h
  gT := g.actEquiv (F.N o) (F.adm_stab_part ho h (Setting.Good.Z F.S h.1))
    (F.adm_stab_part ho h.inv (Setting.Good.Z F.S h.inv.1))
  gY := g.actEquiv F.S.W h.1.1 h.inv.1.1
  gE := F.dEquiv h
  gT_smul c v := Subtype.ext (g.act_smul c v)
  gY_smul c y := Subtype.ext (g.act_smul c y)
  gE_smul c x := F.dmap_smul h c x
  lamT _ := 1
  lamT_ne _ := one_ne_zero
  eT_map j v := by rw [one_mul]; exact g.act_apply_π _ _
  lamY _ := 1
  lamY_ne _ := one_ne_zero
  eY_map j y := by rw [one_mul]; exact g.act_apply_π _ _
  mu _ := F.cA h
  mu_ne _ := F.cA_ne h
  A_map j v hv := F.AII_act ho h j v hv
  nu _ := 1
  nu_ne _ := one_ne_zero
  C_map j y hy x := F.CII_act h j y hy x

/-- The full set of symmetries. -/
def GII (ho : o ∈ F.H) : Set (F.dII o).Symm :=
  {s | ∃ g : Symm L Γ, ∃ h : F.Adm o g, s = F.symII ho h}

theorem permII (ho : o ∈ F.H) : ∀ τ' : Equiv.Perm (F.Jt o), ∃ g ∈ F.GII ho, g.π = τ' := by
  intro τ'
  obtain ⟨g, h, hτ⟩ := F.exists_adm ho τ'
  exact ⟨F.symII ho h, ⟨g, h, rfl⟩, hτ⟩

theorem D_top_le_II (ho : o ∈ F.H) :
    (F.dII o).D ⊤ ≤ (LinearMap.range (F.B o)).dualAnnihilator := by
  unfold Castelnuovo.Partial.Data.D Castelnuovo.Partial.Data.img
  refine iSup₂_le fun j _ => ?_
  rintro x hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
  have hvj : (v : Γ → L) j = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
  rw [Submodule.mem_dualAnnihilator]
  rintro e ⟨w, rfl⟩
  show F.AII o j v (F.B o w) = 0
  rw [F.AII_apply o j v hvj, B_apply, C_mk, F.prB_comm]
  exact F.eq7_N ho (Finset.mem_of_mem_erase j.2) (Finset.ne_of_mem_erase j.2) v.2 hvj
    (mem_van.1 w.2).1 ((mem_van.1 w.2).2 o (Finset.mem_singleton_self o))

theorem finrank_D_top_II (ho : o ∈ F.H) :
    finrank L ((F.dII o).D ⊤) ≤ F.S.γ - F.β o := by
  have h1 := Submodule.finrank_mono (F.D_top_le_II ho)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (F.B o))
  rw [F.finrank_E] at h2
  unfold β
  omega

/-- `dim (N_o ∩ Z(-H)) ≤ 2ε - 1` when `ε = 1`, and `= 0` when `ε = 0` (Lemma `s2-ZHN`). -/
theorem finrank_N_inf_ZH (ho : o ∈ F.H) :
    finrank L ↥(F.N o ⊓ van F.S.Z F.H) + 1 ≤ 2 * F.S.ε ∨
      finrank L ↥(F.N o ⊓ van F.S.Z F.H) = 0 := by
  have hle := F.finrank_vanZH_le
  by_cases hne : van F.S.Z F.H = ⊥
  · right
    rw [hne, inf_bot_eq, finrank_bot]
  · left
    have hlt : F.N o ⊓ van F.S.Z F.H < van F.S.Z F.H :=
      lt_of_le_of_ne inf_le_right fun e => F.ZH_not_le_N ho hne (e ▸ inf_le_left)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem rankT_II (ho : o ∈ F.H) :
    finrank L (F.N o) ≤ (F.dII o).rankT ⊤ + finrank L ↥(F.N o ⊓ van F.S.Z F.H) := by
  have h1 := finrank_evJ (F.N o) (F.H.erase o) (V := F.N o ⊓ van F.S.Z F.H) (fun v hv hvJ =>
    ⟨hv, mem_van.2 ⟨F.part_mem hv, fun j hj => by
      by_cases hjo : j = o
      · rw [hjo]; exact F.part_self hv
      · exact hvJ j (Finset.mem_erase.2 ⟨hjo, hj⟩)⟩⟩)
  have h3 : (F.dII o).rankT ⊤ = finrank L (LinearMap.range (evJ (F.N o) (F.H.erase o))) := by
    unfold Castelnuovo.Partial.Data.rankT; rw [Submodule.map_top]; rfl
  omega

theorem rankY_II (ho : o ∈ F.H) : F.S.r - 1 ≤ (F.dII o).rankY := by
  have h1 := finrank_evJ F.S.W (F.H.erase o) (V := van F.S.W (F.H.erase o)) (fun v hv hvJ =>
    mem_van.2 ⟨hv, hvJ⟩)
  rw [F.S.finrank_van_W, F.S.finrank_W, Finset.card_erase_of_mem ho, F.card_H] at h1
  have h3 : (F.dII o).rankY = finrank L (LinearMap.range (evJ F.S.W (F.H.erase o))) := rfl
  have := F.three_le_r
  omega

/-- **Case II of §4.1.** -/
theorem witII (ho : o ∈ F.H) (hcase : ¬ (F.β o ≤ F.κ o ∧ F.β o + 2 ≤ F.S.r - 1 - F.S.γ + F.κ o))
    {I : Finset Γ} (hI : I ⊆ F.H.erase o) (hIβ : I.card ≤ F.β o) {q : Γ}
    (hq : q ∈ F.H.erase o) (hqI : q ∉ I) : F.WitP o I q := by
  classical
  set G := F.GII ho
  obtain ⟨S, hSinv, hSmax⟩ := (F.dII o).exists_max G
  have hD := F.finrank_D_top_II ho
  have hT := F.rankT_II ho
  have hNZ := F.finrank_N_inf_ZH ho
  have hY := F.rankY_II ho
  have hN := F.finrank_N o
  have hz := F.z_eq
  have hκ := F.κ_le o
  have hβ := F.β_le o
  have hγ := F.hγ
  have hεle := (Setting.ε_le_one : F.S.ε ≤ 1)
  have hεe := F.S.ε_eq
  have hJ := F.card_Jt ho
  have hlT : F.S.γ - F.β o + 2 ≤ (F.dII o).rankT ⊤ := by
    split_ifs at hεe <;> omega
  have hyp : (F.dII o).Hyp G S (F.S.γ - F.β o) :=
    { perm := F.permII ho
      exch := F.exchII
      inv := hSinv
      max := hSmax
      hb := hD
      hl := hlT }
  set I' : Finset (F.Jt o) := I.subtype (· ∈ F.H.erase o) with hI'
  have hI'c : I'.card = I.card := by
    rw [hI', Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hI hx]
  have hbS : finrank L ((F.dII o).D S) ≤ F.S.γ - F.β o :=
    (Submodule.finrank_mono ((F.dII o).D_mono le_top)).trans hD
  have hrY : I'.card + finrank L ((F.dII o).D S) + 1 ≤ (F.dII o).rankY := by
    rw [hI'c]; omega
  have hsum : Fintype.card (F.Jt o) + 1 + (F.S.γ - F.β o) ≤
      (F.dII o).rankT ⊤ + (F.dII o).rankY := by omega
  have hqI' : (⟨q, hq⟩ : F.Jt o) ∉ I' := by
    rw [hI', Finset.mem_subtype]; exact hqI
  obtain ⟨v, hvS, y, hyY, hvq, hyq, hrest⟩ := (F.dII o).exists_prod hyp hrY hsum hqI'
  obtain ⟨hy0, hyD⟩ := (F.dII o).mem_YI.1 hyY
  have hvZ : (v : Γ → L) ∈ F.S.Z := F.part_mem v.2
  have hpair : ∀ w ∈ F.S.W, ∀ x ∈ F.S.Z, ∀ y ∈ F.S.W, ∑ q, w q * x q * y q = 0 :=
    fun w hw x hx y hy => by
      rw [← F.S.pair_Z hw hy hx]
      exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨v, y, fun w hw => hpair w hw _ hvZ _ y.2, F.part_self v.2, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hy0 ⟨j, hI hj⟩ (by rw [hI', Finset.mem_subtype]; exact hj)
  · intro j hj l hl hlj
    have hjH : j ∈ F.H.erase o := hI hj
    have hyj : (y : Γ → L) j = 0 := hy0 ⟨j, hjH⟩ (by rw [hI', Finset.mem_subtype]; exact hj)
    have hratio : ∀ x ∈ F.part F.S.Z j, ∀ x' ∈ F.S.Z, F.b j * x = F.a * x' →
        x' l = F.ρ l j * x l := fun x hx x' hx' e =>
      F.ratio_N (Finset.mem_of_mem_erase hjH) hl hlj hx hx' e
    by_cases hlo : l = o
    · subst hlo
      refine F.eq17_core (U := F.S.Z) (UY := F.S.W) hpair hratio hl y.2
        (Submodule.zero_mem _) 0 (by simp [F.part_self v.2]) ?_
      obtain ⟨v', hv', ev⟩ := v.2.2
      rw [zero_smul, sub_zero, ev, F.prB_a_left _ _ (fun q hq => F.b_mul_H hyj hq)]
      rw [← hpair _ (F.b_W j) _ hv' _ y.2]
      exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
    · have hlJ : l ∈ F.H.erase o := Finset.mem_erase.2 ⟨hlo, hl⟩
      obtain ⟨κ, hκK, hκl⟩ := Castelnuovo.Partial.Data.nz_Kj hyp
        (j := (⟨j, hjH⟩ : F.Jt o)) (l := ⟨l, hlJ⟩) (fun e => hlj (congrArg Subtype.val e))
      have hκS := (Submodule.mem_inf.1 ((F.dII o).Kj_le S _ hκK)).1
      have hκj : (κ : Γ → L) j = 0 := LinearMap.mem_ker.1 ((F.dII o).Kj_le_ker S _ hκK)
      have hκA : F.AII o j κ = 0 := by
        unfold Castelnuovo.Partial.Data.Kj at hκK
        exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hκK).2
      have hκpart : (κ : Γ → L) ∈ F.part F.S.Z j := by
        rw [F.AII_apply o j κ hκj] at hκA
        exact ⟨mem_van.2 ⟨F.part_mem κ.2, fun x hx => by
          rw [Finset.mem_singleton.1 hx]; exact hκj⟩, F.partner_of_C _ hκA⟩
      set c := (v : Γ → L) l / (κ : Γ → L) l
      have hκl' : (κ : Γ → L) l ≠ 0 := hκl
      have hv'l : ((v - c • κ : ↥(F.N o)) : Γ → L) l = 0 := by
        simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, c, div_mul_cancel₀ _ hκl', sub_self]
      refine F.eq17_core (U := F.S.Z) (UY := F.S.W) hpair hratio hl y.2 hκpart c hv'l ?_
      have hmem : (F.dII o).A ⟨l, hlJ⟩ (v - c • κ) ∈ (F.dII o).D S :=
        (F.dII o).A_mem_D (S.sub_mem hvS (S.smul_mem _ hκS)) hv'l
      have h0 := hyD ⟨j, hjH⟩ (by rw [hI', Finset.mem_subtype]; exact hj) _ hmem
      change F.CII j y (F.AII o l (v - c • κ)) = 0 at h0
      rw [F.pairII _ hv'l y hyj] at h0
      exact h0
  · intro x hx hxI hxq
    rcases hrest ⟨x, hx⟩ (by rw [hI', Finset.mem_subtype]; exact hxI)
      (fun e => hxq (congrArg Subtype.val e)) with h | h
    · change (v : Γ → L) x = 0 at h; rw [h, zero_mul]
    · change (y : Γ → L) x = 0 at h; rw [h, mul_zero]
  · exact mul_ne_zero hvq hyq

end Frame

end Castelnuovo.Q
