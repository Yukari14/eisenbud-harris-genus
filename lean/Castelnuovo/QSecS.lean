import Castelnuovo.QSecFrame
import Castelnuovo.PartialInterval
import Castelnuovo.QSecU

/-!
# Theorem Q, §7.1: the maximal invariant subspace `S`

Source: `sec7.tex` §7.1: Lemma `s7-setup`, the choice of `S`, Lemma `s7-S` (eq. (26)),
Lemma `s7-decomp`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Frame

variable {S : Setting L Γ} {H : Finset Γ} (F : Frame S H) (hs : S.Standing)

/-- The symmetries of the partial system induced by the elements of `𝒢` preserving `H`. -/
def grp : Set F.data.Symm :=
  {d | ∃ (g : Symm L Γ) (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H),
    d = F.induce g hW hH hs}

theorem grp_perm (π : Equiv.Perm ↥H) : ∃ d ∈ F.grp hs, d.π = π := by
  obtain ⟨g, hgW, hH, hon⟩ := S.exists_sym_pres H (S.card_add_two_le (by rw [F.card_H]))
    (Equiv.Perm.ofSubtype π) (Equiv.Perm.ofSubtype_apply_mem_iff_mem π)
  refine ⟨F.induce g hgW hH hs, ⟨g, hgW, hH, rfl⟩, ?_⟩
  show g.π.subtypePerm hH = π
  ext x
  simp [hon x x.2]

include hs in
theorem finrank_D_top_le (V : Submodule L ↥S.W) : finrank L (F.data.D V) ≤ S.γ := by
  rw [← F.finrank_E hs]; exact Submodule.finrank_le _

theorem rankT_top : F.data.rankT ⊤ = S.r := by
  unfold Partial.Data.rankT
  have hsurj : (⊤ : Submodule L ↥S.W).map F.data.evT = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    intro f
    refine ⟨⟨∑ i : ↥H, f i • F.b i, S.W.sum_mem fun i _ => S.W.smul_mem _ (F.b_mem i)⟩, ?_⟩
    funext j
    simp only [Partial.Data.evT, LinearMap.pi_apply, data_eT, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [F.b_other i.2 j.2 (fun h => hij (Subtype.ext h).symm), mul_zero]) (by simp),
      F.b_self j.2, mul_one]
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, F.card_H]

/-- **Lemma `s7-setup`** together with the choice of `S`. -/
theorem exists_hyp : ∃ S0 : Submodule L ↥S.W, F.data.Hyp (F.grp hs) S0 S.γ := by
  obtain ⟨M, ⟨S0, hS0, hm0⟩, hM⟩ : ∃ z : ℤ, (∃ V, F.data.Inv (F.grp hs) V ∧ F.data.m V = z) ∧
      ∀ z', (∃ V, F.data.Inv (F.grp hs) V ∧ F.data.m V = z') → z' ≤ z := by
    refine Int.exists_greatest_of_bdd ⟨(finrank L ↥S.W : ℤ), ?_⟩
      ⟨F.data.m ⊤, ⊤, F.data.inv_top _, rfl⟩
    rintro z ⟨V, -, rfl⟩
    have := Submodule.finrank_le V
    unfold Partial.Data.m; omega
  refine ⟨S0, ⟨F.grp_perm hs, F.exchange, hS0, fun S' hS' => hm0 ▸ hM _ ⟨S', hS', rfl⟩,
    F.finrank_D_top_le hs ⊤, ?_⟩⟩
  rw [F.rankT_top]; exact S.hγ

/-- `Dh (V) = aW + ∑_l b_l V(-l)` is the preimage of `D(V) ⊆ E`. -/
theorem Dh_eq (V' : Submodule L ↥S.W) :
    F.Dh (V'.map S.W.subtype) H = ((F.data.D V').comap F.N.mkQ).map F.E0.subtype := by
  apply le_antisymm
  · refine sup_le ?_ (Submodule.span_le.2 ?_)
    · intro x hx
      refine ⟨⟨x, F.aW_le_E0 hx⟩, ?_, rfl⟩
      show F.N.mkQ _ ∈ F.data.D V'
      rw [Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero F.N).2 (show _ ∈ F.N from hx)]
      exact Submodule.zero_mem _
    · rintro _ ⟨l, hl, _, ⟨v, hv, rfl⟩, hvl, rfl⟩
      refine ⟨F.Afun ⟨l, hl⟩ v, ?_, F.Afun_of_zero ⟨l, hl⟩ v hvl⟩
      show F.N.mkQ _ ∈ F.data.D V'
      exact Submodule.mem_iSup_of_mem ⟨l, hl⟩ (Submodule.mem_iSup_of_mem (Finset.mem_univ _)
        ⟨v, Submodule.mem_inf.2 ⟨hv, LinearMap.mem_ker.2 hvl⟩, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    set X := (F.Dh (V'.map S.W.subtype) H).comap F.E0.subtype
    have hD : F.data.D V' ≤ X.map F.N.mkQ := by
      unfold Partial.Data.D Partial.Data.img
      refine iSup₂_le fun j _ => ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
      refine ⟨F.Afun j v, ?_, rfl⟩
      show ((F.Afun j v : ↥F.E0) : Γ → L) ∈ F.Dh _ H
      rw [F.Afun_of_zero j v (LinearMap.mem_ker.1 hv2)]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, j.2, v, ⟨v, hv1, rfl⟩,
        LinearMap.mem_ker.1 hv2, rfl⟩)
    obtain ⟨x', hx', he⟩ := hD hx
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at he
    have h1 : ((x' - x : ↥F.E0) : Γ → L) ∈ F.Dh (V'.map S.W.subtype) H :=
      Submodule.mem_sup_left he
    have h2 : (x : Γ → L) = (x' : Γ → L) - ((x' - x : ↥F.E0) : Γ → L) := by simp
    rw [Submodule.subtype_apply, h2]
    exact Submodule.sub_mem _ hx' h1

theorem finrank_Dh (hs : S.Standing) (V' : Submodule L ↥S.W) :
    finrank L (F.Dh (V'.map S.W.subtype) H) = finrank L (F.data.D V') + (S.r + 1) := by
  rw [F.Dh_eq V', Submodule.finrank_map_subtype_eq, ← F.finrank_N hs]
  have h := Sec.finrank_map_add_inf_ker F.N.mkQ ((F.data.D V').comap F.N.mkQ)
  rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _), Submodule.ker_mkQ,
    inf_eq_right.2 (fun x hx => by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hx]
      exact Submodule.zero_mem _)] at h
  exact h.symm

section Max

variable {F hs} {S0 : Submodule L ↥S.W} (hS : F.data.Hyp (F.grp hs) S0 S.γ)

/-- `S` as a space of functions. -/
def Sf (S0 : Submodule L ↥S.W) : Submodule L (Γ → L) := S0.map S.W.subtype

theorem mem_Sf {x : Γ → L} : x ∈ Sf S0 ↔ ∃ h : x ∈ S.W, (⟨x, h⟩ : ↥S.W) ∈ S0 := by
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
  · rintro ⟨h, hx⟩; exact ⟨_, hx, rfl⟩

theorem Sf_le : Sf S0 ≤ S.W := by
  rintro _ ⟨v, -, rfl⟩; exact v.2

include hS in
theorem inv_Sf_le (g : Symm L Γ) (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H) :
    g.mapS (Sf S0) ≤ Sf S0 := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have := hS.inv _ ⟨g, hW, hH, rfl⟩ v hv
  exact ⟨_, this, rfl⟩

include hS in
theorem inv_Sf (g : Symm L Γ) (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H) :
    g.mapS (Sf S0) = Sf S0 := by
  apply le_antisymm (inv_Sf_le hS g hW hH)
  intro x hx
  have h1 := inv_Sf_le hS (inv g) (inv_mapS g hW) (inv_hH g hH) (act_mem_mapS (inv g) hx)
  exact (mem_mapS _).2 ⟨_, h1, by simp⟩

include hS in
/-- Proposition `s3-main`(b): `K_l` is nonzero at every `m ≠ l`. -/
theorem K_nz : ∀ l ∈ H, ∀ m ∈ H, l ≠ m → ∃ x ∈ Sf S0, x l = 0 ∧ x m = 1 ∧ F.b l * x ∈ F.aW := by
  intro l hl m hm hlm
  obtain ⟨v, hv, hne⟩ := Partial.Data.nz_Kj hS (j := ⟨l, hl⟩) (l := ⟨m, hm⟩)
    (fun h => hlm (congrArg Subtype.val h).symm)
  simp only [Partial.Data.Kj, Submodule.mem_inf, LinearMap.mem_ker] at hv
  obtain ⟨⟨hvS, hv1⟩, hv2⟩ := hv
  rw [data_eT] at hv1 hne
  rw [data_A, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv2
  have hA : F.b l * (v : Γ → L) ∈ F.aW := by
    have := hv2; rw [N, Submodule.mem_comap, Submodule.subtype_apply, Afun_of_zero F _ v hv1] at this
    exact this
  refine ⟨((v : Γ → L) m)⁻¹ • (v : Γ → L), (Sf S0).smul_mem _ ⟨v, hvS, rfl⟩,
    by simp [hv1], by simp [hne], ?_⟩
  rw [mul_smul_comm]; exact F.aW.smul_mem _ hA

theorem A_a (j : ↥H) : F.data.A j ⟨F.a, F.a_mem⟩ = 0 := by
  rw [data_A, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, N, Submodule.mem_comap,
    Submodule.subtype_apply, Afun_of_zero F _ _ (F.a_van j j.2)]
  exact F.mem_aW.2 ⟨F.b j, F.b_mem j, mul_comm _ _⟩

include hS in
/-- Lemma `s7-S`: `a ∈ S`. -/
theorem a_mem_S0 : (⟨F.a, F.a_mem⟩ : ↥S.W) ∈ S0 := by
  set a' : ↥S.W := ⟨F.a, F.a_mem⟩
  set V' := S0 ⊔ Submodule.span L {a'}
  have hinv : F.data.Inv (F.grp hs) V' := by
    rintro _ ⟨g, hW, hH, rfl⟩ v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨c', -, hc'⟩ := F.act_a g hW hH hs
    have e : (F.induce g hW hH hs).gT a' = c' • a' := by
      ext; simp [induce, a', hc']
    rw [map_add, (F.induce g hW hH hs).gT_smul, e, smul_smul]
    exact V'.add_mem (Submodule.mem_sup_left (hS.inv _ ⟨g, hW, hH, rfl⟩ y hy))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a')))
  have hD : F.data.D V' ≤ F.data.D S0 := by
    unfold Partial.Data.D Partial.Data.img
    refine iSup₂_le fun j _ => ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hyj : F.data.eT j y = 0 := by
      have := LinearMap.mem_ker.1 hv2
      rw [map_add, map_smul] at this
      simpa [a', F.a_van j j.2] using this
    rw [map_add, map_smul, A_a, smul_zero, add_zero]
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ j)
      ⟨y, Submodule.mem_inf.2 ⟨hy, hyj⟩, rfl⟩)
  have hD' : F.data.D V' = F.data.D S0 := le_antisymm hD (F.data.D_mono le_sup_left)
  have hm := hS.max V' hinv
  unfold Partial.Data.m at hm
  rw [hD'] at hm
  have hle : finrank L V' ≤ finrank L S0 := by omega
  have := Submodule.eq_of_le_of_finrank_le (le_sup_left : S0 ≤ V') hle
  rw [this]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a')

include hS in
theorem a_mem_Sf : F.a ∈ Sf S0 := ⟨_, a_mem_S0 hS, rfl⟩

theorem map_comap_W {V : Submodule L (Γ → L)} (hV : V ≤ S.W) :
    (V.comap S.W.subtype).map S.W.subtype = V := by
  rw [Submodule.map_comap_subtype, inf_eq_right.2 hV]

include hS in
/-- The implication (12), on functions. -/
theorem lemma12_Sf (i : Γ) (hi : i ∈ H) (V : Submodule L (Γ → L)) (hVS : V ≤ Sf S0)
    (hVi : ∀ v ∈ V, v i = 0) (hK : ∀ x ∈ Sf S0, x i = 0 → F.b i * x ∈ F.aW → x ∈ V) :
    finrank L V + finrank L (F.Dh (Sf S0) H) + 1 ≤ finrank L (F.Dh V H) + finrank L (Sf S0) := by
  set V' := V.comap S.W.subtype
  have hVW : V ≤ S.W := hVS.trans Sf_le
  have h12 := Partial.Data.lemma12 hS ⟨i, hi⟩ V' (fun v hv => by
      simp only [Partial.Data.Kj, Submodule.mem_inf, LinearMap.mem_ker] at hv
      obtain ⟨⟨hvS, hv1⟩, hv2⟩ := hv
      rw [data_eT] at hv1
      rw [data_A, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, N, Submodule.mem_comap,
        Submodule.subtype_apply, Afun_of_zero F _ v hv1] at hv2
      exact hK _ ⟨v, hvS, rfl⟩ hv1 hv2)
    (fun v hv => by
      have hv' : (v : Γ → L) ∈ Sf S0 := hVS hv
      obtain ⟨_, hvS⟩ := mem_Sf.1 hv'
      exact Submodule.mem_inf.2 ⟨hvS, LinearMap.mem_ker.2 (hVi _ hv)⟩)
  unfold Partial.Data.m at h12
  have e1 := F.finrank_Dh hs V'
  have e2 := F.finrank_Dh hs S0
  rw [map_comap_W hVW] at e1
  have e3 : finrank L V = finrank L V' := by
    rw [← Submodule.finrank_map_subtype_eq, map_comap_W hVW]
  have e4 : finrank L (Sf S0) = finrank L S0 := Submodule.finrank_map_subtype_eq _ _
  rw [Sf] at e4 ⊢
  omega

theorem perm_H {π : Equiv.Perm Γ} (hπ : ∀ x, x ∉ H → π x = x) (x : Γ) : π x ∈ H ↔ x ∈ H := by
  constructor
  · intro h; by_contra hx; rw [hπ x hx] at h; exact hx h
  · intro hx; by_contra h
    have := hπ _ h
    exact h (by rw [π.injective this]; exact hx)

include hS in
theorem uniform_Sf {Q : Finset Γ} (hQ : Q ⊆ H) :
    finrank L (Sf S0) = finrank L (van (Sf S0) Q) +
      min Q.card (finrank L (Sf S0) - finrank L (van (Sf S0) H)) := by
  refine uniform_of_perm (Sf S0) H (by rw [F.card_H]; exact hs.three_le_r)
    (fun π hπA hπ Q _ => ?_) hQ
  obtain ⟨g, hgπ, hgW⟩ := S.full' π hπA
  have hH : ∀ x, g.π x ∈ H ↔ x ∈ H := hgπ ▸ perm_H hπ
  have h1 := mapS_van g (Sf S0) Q
  rw [inv_Sf hS g hgW hH, hgπ] at h1
  rw [← h1, finrank_mapS]

theorem van_Sf_H : van (Sf S0) H = (S0 ⊓ LinearMap.ker F.data.evT).map S.W.subtype := by
  ext x
  simp only [mem_van, mem_Sf, Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hxW, hx⟩, h0⟩
    refine ⟨⟨x, hxW⟩, ⟨hx, ?_⟩, rfl⟩
    funext j; exact h0 j j.2
  · rintro ⟨v, ⟨hv, h0⟩, rfl⟩
    refine ⟨⟨v.2, hv⟩, fun q hq => ?_⟩
    have := congrFun h0 ⟨q, hq⟩
    simpa [Partial.Data.evT] using this

include hS in
theorem rank_Sf : finrank L (F.Dh (Sf S0) H) + 1 + finrank L (van (Sf S0) H) ≤
    finrank L (Sf S0) + S.r := by
  have h10 := F.data.lemma10 hS
  unfold Partial.Data.Lemma10 Partial.Data.rankT at h10
  have e1 := Sec.finrank_map_add_inf_ker F.data.evT S0
  rw [show (⊤ : Submodule L ↥S.W).map F.data.evT = _ from rfl] at h10
  have e2 : F.data.rankT ⊤ = S.r := F.rankT_top
  unfold Partial.Data.rankT at e2
  have e3 := F.finrank_Dh hs S0
  have e4 : finrank L (van (Sf S0) H) = finrank L ↥(S0 ⊓ LinearMap.ker F.data.evT) := by
    rw [van_Sf_H, Submodule.finrank_map_subtype_eq]
  have e5 : finrank L (Sf S0) = finrank L S0 := Submodule.finrank_map_subtype_eq _ _
  have := S.hγ
  have e3' : finrank L ↥(F.Dh (Sf S0) H) = finrank L ↥(F.data.D S0) + (S.r + 1) := e3
  have e4' : finrank L ↥(van (Sf S0) H) = finrank L ↥(S0 ⊓ F.data.evT.ker) := e4
  have e5' : finrank L ↥(Sf S0) = finrank L ↥S0 := e5
  omega

include hS in
/-- The part of (26) used in Lemma `s8-separate`. -/
theorem sep_Sf (Q : Finset Γ) (hQ : Q ⊆ H) (hc : Q.card + S.r ≤ finrank L (F.Dh (Sf S0) H))
    (q : Γ) (hq : q ∈ Q) : ∃ v ∈ Sf S0, v q = 1 ∧ ∀ q' ∈ Q, q' ≠ q → v q' = 0 := by
  have hR := rank_Sf hS
  have u1 := uniform_Sf hS hQ
  have u2 := uniform_Sf hS ((Finset.erase_subset q Q).trans hQ)
  have hcQ := Finset.card_erase_of_mem hq
  have hpos := Finset.card_pos.2 ⟨q, hq⟩
  rw [min_eq_left (by omega)] at u1
  rw [min_eq_left (by omega)] at u2
  obtain ⟨f, hf, hfq⟩ := exists_ne_of_finrank_lt (U := Sf S0) (P := Q.erase q) (q := q)
    (by rw [Finset.insert_erase hq]; omega)
  obtain ⟨hfS, hf0⟩ := mem_van.1 hf
  refine ⟨(f q)⁻¹ • f, (Sf S0).smul_mem _ hfS, by simp [hfq], fun q' hq' hne => ?_⟩
  simp [hf0 q' (Finset.mem_erase.2 ⟨hne, hq'⟩)]

end Max

end Frame

section XiA

variable {S : Setting L Γ} (hs : S.Standing) (hT : S.TangentMain) (ξ : Γ → Module.Dual L S.W)
  (hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p)

include hs hT hξ in
/-- If `ξ_q` kills the form `a` of one `r`-set `H ∋ q`, it kills that of every `r`-set `H' ∋ q`. -/
theorem xi_kill_transport {H : Finset Γ} (F : Frame S H) {q : Γ} (hq : q ∈ H)
    (h0 : ξ q ⟨F.a, F.a_mem⟩ = 0) {H' : Finset Γ} (hqH' : q ∈ H') (hH' : H'.card = S.r)
    {a' : Γ → L} (ha' : a' ∈ van S.W H') : ξ q ⟨a', (mem_van.1 ha').1⟩ = 0 := by
  obtain ⟨π, hπA, hπ, hfix⟩ := exists_even_perm_map (Finset.univ.erase q) (H.erase q) (H'.erase q)
    (fun x hx => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ _⟩)
    (fun x hx => Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ _⟩)
    (by rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hqH', F.card_H, hH'])
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
        have := S.five_le_card; omega)
  have hπq : π q = q := hfix q (by simp)
  obtain ⟨g, rfl, hg⟩ := S.full' π hπA
  obtain ⟨α, β, hα, hab⟩ := exists_ab S hT ξ hξ hg q
  have h1 := hab ⟨F.a, F.a_mem⟩
  have ha0 : ((⟨F.a, F.a_mem⟩ : ↥S.W) : Γ → L) q = 0 := F.a_van q hq
  rw [h0, map_zero, ha0, map_zero, mul_zero, add_zero, hπq] at h1
  have h2 : ξ q (gW hg ⟨F.a, F.a_mem⟩) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd ((map_eq_zero _).1 h) hα
    · exact h
  -- `g a` spans `W(-H')`
  have hmap : H.map g.π.toEmbedding = H' := by
    rw [← Finset.insert_erase hq, Finset.map_insert, hπ, Equiv.toEmbedding_apply,
      hπq, Finset.insert_erase hqH']
  have hga : g.act F.a ∈ van S.W H' := by
    rw [← hmap, ← hg, ← mapS_van]
    exact act_mem_mapS g (mem_van.2 ⟨F.a_mem, F.a_van⟩)
  have hdim : finrank L (van S.W H') = 1 := by
    have := Setting.uniform_W S H'; rw [hH', min_eq_left (by omega)] at this; omega
  have hne : (⟨g.act F.a, hga⟩ : ↥(van S.W H')) ≠ 0 := by
    intro h
    have h' : g.act F.a = g.act 0 := by rw [act_zero]; exact congrArg Subtype.val h
    have := act_injective g h'
    obtain ⟨q', hq'⟩ : ∃ q', q' ∉ H := by
      by_contra hc; push_neg at hc
      have : Fintype.card Γ ≤ H.card := by
        rw [← Finset.card_univ]; exact Finset.card_le_card fun x _ => hc x
      have := hs.card; rw [F.card_H] at *; omega
    exact F.a_ne q' hq' (by rw [this]; rfl)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hdim ⟨a', ha'⟩
  have hc' : a' = c • g.act F.a := (congrArg Subtype.val hc).symm
  have : (⟨a', (mem_van.1 ha').1⟩ : ↥S.W) = c • gW hg ⟨F.a, F.a_mem⟩ := Subtype.ext hc'
  rw [this, map_smul, h2, smul_zero]

include hs hT hξ in
/-- `ξ_q(a) ≠ 0` for `q ∈ H` (used to normalize `ξ_q(a) = 1` in §§7–8). -/
theorem xi_a_ne {H : Finset Γ} (F : Frame S H) {q : Γ} (hq : q ∈ H) :
    ξ q ⟨F.a, F.a_mem⟩ ≠ 0 := by
  intro h0
  have hcard := hs.card
  have hr3 := hs.three_le_r
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase q) (n := S.r)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  have hqR : q ∉ R := fun h => by simpa using hR h
  have hak : ∀ k ∈ R, ∃ f ∈ van S.W (insert q (R.erase k)), f k ≠ 0 := fun k hk =>
    Setting.exists_W_ne S (by
      rw [Finset.card_insert_of_notMem (fun h => hqR (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hk]; omega)
      (by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact hqR (h ▸ hk)
        · exact (Finset.notMem_erase k R) h)
  choose! ak hak1 hak2 using hak
  have hkill : ∀ k (hk : k ∈ R), ξ q ⟨ak k, (mem_van.1 (hak1 k hk)).1⟩ = 0 := by
    intro k hk
    exact xi_kill_transport hs hT ξ hξ F hq h0 (Finset.mem_insert_self _ _)
      (by rw [Finset.card_insert_of_notMem (fun h => hqR (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hk]; omega) (hak1 k hk)
  have hakW : ∀ k ∈ R, ak k ∈ S.W := fun k hk => (mem_van.1 (hak1 k hk)).1
  have hak0 : ∀ k ∈ R, ∀ j ∈ insert q (R.erase k), ak k j = 0 := fun k hk =>
    (mem_van.1 (hak1 k hk)).2
  -- `ξ_q` kills `W(-q)`
  have hWq : ∀ y : ↥S.W, (y : Γ → L) q = 0 → ξ q y = 0 := by
    intro y hyq
    set c : Γ → L := fun k => (y : Γ → L) k / ak k k
    have hz : (y : Γ → L) - ∑ k ∈ R, c k • ak k = 0 := by
      apply Setting.W_eq_zero S (S.W.sub_mem y.2 (S.W.sum_mem fun k hk => S.W.smul_mem _ (hakW k hk)))
        (Q := insert q R) (by rw [Finset.card_insert_of_notMem hqR]; omega)
      intro j hj
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hyq, Finset.sum_eq_zero fun k hk => by
          rw [hak0 k hk _ (Finset.mem_insert_self _ _), mul_zero], sub_zero]
      · rw [Finset.sum_eq_single j (fun k hk hkj => by
            rw [hak0 k hk j (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hkj, hj⟩)),
              mul_zero]) (fun h => absurd hj h)]
        simp only [c]; rw [div_mul_cancel₀ _ (hak2 j hj), sub_self]
    have hy : y = ∑ k ∈ R.attach, c k • (⟨ak k, hakW k k.2⟩ : ↥S.W) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [Finset.sum_attach R (fun k => c k • ak k)]
      exact sub_eq_zero.1 hz
    rw [hy, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hkill k k.2, smul_zero]
  obtain ⟨w0, hw0, hw0q⟩ := Setting.exists_W_ne S (Q := ∅) (by simp) (Finset.notMem_empty q)
  have hw0W : w0 ∈ S.W := (mem_van.1 hw0).1
  apply (hξ q).2
  refine Submodule.mem_span_singleton.2 ⟨ξ q ⟨w0, hw0W⟩ / w0 q, ?_⟩
  ext x
  have h1 := hWq (x - ((x : Γ → L) q / w0 q) • ⟨w0, hw0W⟩) (by
    simp [div_mul_cancel₀ _ hw0q])
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h1
  simp only [LinearMap.smul_apply, ev, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, smul_eq_mul]
  rw [h1]; field_simp

end XiA

end Castelnuovo.Q.Sec
