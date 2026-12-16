import Castelnuovo.QTanPartners
import Castelnuovo.QTanPartialAux

/-!
# Theorem Q, §4.1: symmetries of the partial systems, (eq:7), and (eq:17)

Source: `sec2.tex` (eq:s2-equiv, Lemma `s2-exchange`, Lemma `s2-defects` (eq:7)),
`sec4.tex` (Lemma `s4-input`, Lemma `s4-17`).

Fix a frame `H` and `o ∈ H`; `J = H - o`.  An *admissible* symmetry preserves `W`, maps `H` to
itself and fixes `o`; these induce every permutation of `J` (Lemma `s1-stab`(b), here immediate
from `Setting.full`).  They act on `E` (`qmap`) and transform the pairing by a scalar
(`prB_act`), and they commute with the maps `B_l`, `C_l` (`B_act`, `C_act`, eq:s2-equiv).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Symm

/-- The action on a stable subspace, as an additive equivalence. -/
def actEquiv (g : Symm L Γ) (U : Submodule L (Γ → L)) (h1 : g.Stab U) (h2 : g.inv.Stab U) :
    ↥U ≃+ ↥U where
  toFun v := ⟨g.act v, h1 v v.2⟩
  invFun v := ⟨g.inv.act v, h2 v v.2⟩
  left_inv v := Subtype.ext (g.inv_act_act v)
  right_inv v := Subtype.ext (g.act_inv_act v)
  map_add' v w := Subtype.ext (g.act_add v w)

@[simp] theorem actEquiv_apply (g : Symm L Γ) (U : Submodule L (Γ → L)) (h1 : g.Stab U)
    (h2 : g.inv.Stab U) (v : U) : ((g.actEquiv U h1 h2 v : U) : Γ → L) = g.act v := rfl

end Symm

namespace Frame

variable (F : Frame L Γ)

/-! ### Pairing identities -/

theorem prB_a (x t : Γ → L) :
    F.prB (F.a * x) t = ∑ q, x q * t q - ∑ q ∈ F.H, x q * t q := by
  have h : ∀ q, (F.a * x) q * t q * (F.a q)⁻¹ = x q * t q - if q ∈ F.H then x q * t q else 0 := by
    intro q
    by_cases hq : q ∈ F.H
    · simp [hq, F.a_H hq]
    · simp only [hq, if_false, sub_zero, Pi.mul_apply]
      field_simp [F.a_ne hq]
  rw [prB_apply, Finset.sum_congr rfl (fun q _ => h q), Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- `∑_{q ∈ H} b_l x y = x(l) y(l)`. -/
theorem sum_H_b {l : Γ} (hl : l ∈ F.H) (x : Γ → L) :
    ∑ q ∈ F.H, F.b l q * x q = x l := by
  rw [Finset.sum_eq_single l]
  · rw [F.b_self hl, one_mul]
  · intro q hq hql; rw [F.b_ne hl hq hql, zero_mul]
  · intro h; exact absurd hl h

/-- `(b_j b_l, v y) = (b_l v, b_j y)`. -/
theorem prB_swap (j l : Γ) (v y : Γ → L) :
    F.prB (F.b j * F.b l) (v * y) = F.prB (F.b l * v) (F.b j * y) := by
  simp only [prB_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem prB_exch (j l : Γ) (v y : Γ → L) :
    F.prB (F.b j * v) (F.b l * y) = F.prB (F.b l * v) (F.b j * y) := by
  simp only [prB_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun q _ => by ring

/-! ### Admissible symmetries -/

/-- Symmetries preserving `W` and `H` and fixing `o`. -/
def Adm (o : Γ) (g : Symm L Γ) : Prop := F.S.Good g ∧ F.PresH g.π ∧ g.π o = o

theorem Adm.inv {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : F.Adm o g.inv := by
  refine ⟨h.1.inv, F.presH_symm h.2.1, ?_⟩
  show g.π.symm o = o
  rw [Equiv.symm_apply_eq]; exact h.2.2.symm

/-- The scalar `c` with `g a = c a`. -/
noncomputable def cA {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : L :=
  (F.act_a h.1 h.2.1).choose

theorem cA_ne {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : F.cA h ≠ 0 :=
  (F.act_a h.1 h.2.1).choose_spec.1

theorem act_a_eq {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : g.act F.a = F.cA h • F.a :=
  (F.act_a h.1 h.2.1).choose_spec.2

/-- The pairing is multiplied by `c` (before eq:s2-equiv). -/
theorem prB_act {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (s t : Γ → L) :
    F.prB (g.act s) (g.act t) = F.cA h * g.σ (F.prB s t) := by
  have ha := F.act_a_eq h
  have hinv : ∀ q, (F.a q)⁻¹ = F.cA h * g.act (fun x => (F.a x)⁻¹) q := by
    intro q
    have := congrFun ha q
    simp only [Symm.act_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Symm.act_apply, map_inv₀]
    rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (F.cA_ne h), one_mul]
  simp only [prB_apply]
  rw [← g.act_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hinv q]
  simp only [Symm.act_apply, map_mul]
  ring

theorem act_mem_W2H {o : Γ} {g : Symm L Γ} (h : F.Adm o g) {s : Γ → L} (hs : s ∈ F.W2H) :
    g.act s ∈ F.W2H :=
  F.act_vanH h.2.1 (Setting.Good.W2 F.S h.1) hs

/-- The action on `W²(-H)`. -/
def actW2H {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : F.W2H →ₛₗ[(g.σ : L →+* L)] F.W2H where
  toFun s := ⟨g.act s, F.act_mem_W2H h s.2⟩
  map_add' s t := Subtype.ext (g.act_add s t)
  map_smul' c s := Subtype.ext (g.act_smul c s)

theorem aW'_le_comap {o : Γ} {g : Symm L Γ} (h : F.Adm o g) :
    F.aW' ≤ F.aW'.comap (F.actW2H h) := by
  intro s hs
  have hs' : (s : Γ → L) ∈ F.aW := hs
  obtain ⟨w, hw, he⟩ := F.mem_aW.1 hs'
  show g.act (s : Γ → L) ∈ F.aW
  rw [← he, Symm.act_mul, F.act_a_eq h, smul_mul_assoc]
  exact F.mem_aW.2 ⟨F.cA h • g.act w, F.S.W.smul_mem _ (h.1.1 w hw), by rw [mul_smul_comm]⟩

/-- The action on `E`. -/
noncomputable def qmap {o : Γ} {g : Symm L Γ} (h : F.Adm o g) :
    F.E →ₛₗ[(g.σ : L →+* L)] F.E :=
  F.aW'.mapQ F.aW' (F.actW2H h) (F.aW'_le_comap h)

theorem qmap_mk {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (s : F.W2H) :
    F.qmap h (Submodule.Quotient.mk s) = Submodule.Quotient.mk ⟨g.act s, F.act_mem_W2H h s.2⟩ :=
  rfl

theorem qmap_inv_qmap {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (x : F.E) :
    F.qmap h.inv (F.qmap h x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H s =>
    rw [qmap_mk, qmap_mk]
    congr 1
    exact Subtype.ext (g.inv_act_act s)

theorem qmap_qmap_inv {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (x : F.E) :
    F.qmap h (F.qmap h.inv x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H s =>
    rw [qmap_mk, qmap_mk]
    congr 1
    exact Subtype.ext (g.act_inv_act s)

/-- The action on `E` as an additive equivalence. -/
noncomputable def qEquiv {o : Γ} {g : Symm L Γ} (h : F.Adm o g) : F.E ≃+ F.E where
  toFun := F.qmap h
  invFun := F.qmap h.inv
  left_inv := F.qmap_inv_qmap h
  right_inv := F.qmap_qmap_inv h
  map_add' := map_add _

/-- The action on `E^∨`: `φ ↦ σ ∘ φ ∘ g⁻¹`. -/
noncomputable def dmap {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (φ : Module.Dual L F.E) :
    Module.Dual L F.E where
  toFun x := g.σ (φ (F.qmap h.inv x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    rw [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul]
    congr 1
    show g.σ (g.σ.symm c) = c
    exact g.σ.apply_symm_apply c

theorem dmap_apply {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (φ : Module.Dual L F.E) (x : F.E) :
    F.dmap h φ x = g.σ (φ (F.qmap h.inv x)) := rfl

/-- The action on `E^∨` as an additive equivalence. -/
noncomputable def dEquiv {o : Γ} {g : Symm L Γ} (h : F.Adm o g) :
    Module.Dual L F.E ≃+ Module.Dual L F.E where
  toFun := F.dmap h
  invFun := F.dmap h.inv
  left_inv φ := by
    refine LinearMap.ext fun x => ?_
    rw [dmap_apply, dmap_apply, F.qmap_qmap_inv h.inv]
    exact g.σ.symm_apply_apply _
  right_inv φ := by
    refine LinearMap.ext fun x => ?_
    rw [dmap_apply, dmap_apply, F.qmap_inv_qmap h.inv]
    exact g.σ.apply_symm_apply _
  map_add' φ ψ := by
    refine LinearMap.ext fun x => ?_
    simp only [dmap_apply, LinearMap.add_apply, map_add]

theorem dmap_smul {o : Γ} {g : Symm L Γ} (h : F.Adm o g) (c : L) (φ : Module.Dual L F.E) :
    F.dmap h (c • φ) = g.σ c • F.dmap h φ := by
  refine LinearMap.ext fun x => ?_
  simp only [dmap_apply, LinearMap.smul_apply, smul_eq_mul, map_mul]

/-! ### Equivariance of `B` and `C` (eq:s2-equiv) -/

theorem B_act {o : Γ} {g : Symm L Γ} (h : F.Adm o g) {j : Γ} (hj : j ∈ F.H)
    (v : ↥(van F.S.W {j})) (hv : g.act v ∈ van F.S.W {g.π j}) :
    F.B (g.π j) ⟨g.act v, hv⟩ = F.qmap h (F.B j v) := by
  rw [B_apply, B_apply, qmap_mk, Submodule.Quotient.eq]
  obtain ⟨t, ht⟩ := F.act_b h.1 h.2.1 hj
  show F.b (g.π j) * g.act v - g.act (F.b j * v) ∈ F.aW
  rw [Symm.act_mul, ht, add_mul, sub_add_cancel_left, smul_mul_assoc]
  refine F.mem_aW.2 ⟨-(t • g.act v), F.S.W.neg_mem (F.S.W.smul_mem _
    (h.1.1 _ (van_le _ _ v.2))), ?_⟩
  rw [mul_neg, mul_smul_comm]

theorem C_act {o : Γ} {g : Symm L Γ} (h : F.Adm o g) {j : Γ} (hj : j ∈ F.H)
    (y : ↥(van F.S.Z {j})) (hy : g.act y ∈ van F.S.Z {g.π j}) (x : F.E) :
    F.C (g.π j) ⟨g.act y, hy⟩ (F.qmap h x) = F.cA h * g.σ (F.C j y x) := by
  induction x using Submodule.Quotient.induction_on with
  | H s =>
    rw [qmap_mk, C_mk, C_mk]
    obtain ⟨t, ht⟩ := F.act_b h.1 h.2.1 hj
    have e1 : F.b (g.π j) * g.act y = g.act (F.b j * y) - t • (F.a * g.act y) := by
      rw [Symm.act_mul, ht, add_mul, smul_mul_assoc]; ring
    simp only
    rw [e1, map_sub, map_smul, ← F.prB_act h, smul_eq_mul]
    have e2 : F.prB (g.act s) (F.a * g.act y) = 0 := by
      rw [F.prB_comm, F.prB_a_left _ _ (mem_van.1 (F.act_mem_W2H h s.2)).2]
      have := (mem_van.1 y.2).1
      have h0 := F.S.Z.mem_toAddSubgroup.mp (Setting.Good.Z F.S h.1 _ this)
      have h3 := h0 _ (Setting.Good.W2 F.S h.1 _ (mem_van.1 s.2).1)
      rw [← h3]
    rw [e2, mul_zero, sub_zero]

/-! ### (eq:7) -/

/-- (eq:7), first inclusion with `i = o`: `(B_l v, C_o y) = 0` for `v ∈ M_o(-l)`. -/
theorem eq7_M {o l : Γ} (ho : o ∈ F.H) (hl : l ∈ F.H) (hlo : l ≠ o) {v : Γ → L}
    (hv : v ∈ F.M o) (hvl : v l = 0) {y : Γ → L} (hy : y ∈ F.S.Z) (hyo : y o = 0) :
    F.prB (F.b l * v) (F.b o * y) = 0 := by
  obtain ⟨n, hn, hnl⟩ := F.N_nz ho hl hlo
  obtain ⟨n', hn', en⟩ := hn.2
  obtain ⟨v', hv', ev⟩ := hv.2
  have hvW := F.part_mem hv
  have hnZ := F.part_mem hn
  set y' := y - (y l / n l) • n with hy'
  have hy'Z : y' ∈ F.S.Z := F.S.Z.sub_mem hy (F.S.Z.smul_mem _ hnZ)
  have hy'l : y' l = 0 := by
    rw [hy', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hnl, sub_self]
  have hy'o : y' o = 0 := by
    rw [hy', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyo, F.part_self hn, mul_zero, sub_zero]
  have e1 : F.prB (F.b l * v) (F.b o * n) = 0 := by
    rw [en, F.prB_comm, F.prB_a_left _ _ (fun q hq => F.b_mul_H hvl hq)]
    have := F.S.pair_Z (F.b_W l) hvW hn'
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  have e2 : F.prB (F.b l * v) (F.b o * y') = 0 := by
    rw [F.prB_exch l o, ev, F.prB_a_left _ _ (fun q hq => F.b_mul_H hy'l hq)]
    have := F.S.pair_Z (F.b_W l) hv' hy'Z
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  have : y = y' + (y l / n l) • n := by rw [hy', sub_add_cancel]
  rw [this, mul_add, map_add, e2, mul_smul_comm, map_smul, e1, smul_zero, add_zero]

/-- (eq:7), second inclusion with `i = o`: `(B_o w, C_l y) = 0` for `y ∈ N_o(-l)`. -/
theorem eq7_N {o l : Γ} (ho : o ∈ F.H) (hl : l ∈ F.H) (hlo : l ≠ o) {y : Γ → L}
    (hy : y ∈ F.N o) (hyl : y l = 0) {w : Γ → L} (hw : w ∈ F.S.W) (hwo : w o = 0) :
    F.prB (F.b l * y) (F.b o * w) = 0 := by
  obtain ⟨m, hm, hml⟩ := F.M_nz ho hl hlo
  obtain ⟨m', hm', em⟩ := hm.2
  obtain ⟨y', hy', ey⟩ := hy.2
  have hmW := F.part_mem hm
  have hyZ := F.part_mem hy
  set w' := w - (w l / m l) • m with hw'
  have hw'W : w' ∈ F.S.W := F.S.W.sub_mem hw (F.S.W.smul_mem _ hmW)
  have hw'l : w' l = 0 := by
    rw [hw', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hml, sub_self]
  have e1 : F.prB (F.b l * y) (F.b o * m) = 0 := by
    rw [em, F.prB_comm, F.prB_a_left _ _ (fun q hq => F.b_mul_H hyl hq)]
    have := F.S.pair_Z (F.b_W l) hm' hyZ
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  have e2 : F.prB (F.b l * y) (F.b o * w') = 0 := by
    rw [F.prB_exch l o, ey, F.prB_a_left _ _ (fun q hq => F.b_mul_H hw'l hq)]
    have := F.S.pair_Z (F.b_W l) hw'W hy'
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  have : w = w' + (w l / m l) • m := by rw [hw', sub_add_cancel]
  rw [this, mul_add, map_add, e2, mul_smul_comm, map_smul, e1, smul_zero, add_zero]

/-! ### (eq:17) -/

/-- The core of Lemma `s4-17`: if `v = v' + c κ` with `v'(l) = 0`, `(b_l v', b_j y) = 0` and
`κ ∈ part U j`, then (eq:17) holds. `U` is `W` or `Z`, and `UY` is the other one. -/
theorem eq17_core {U UY : Submodule L (Γ → L)}
    (hpair : ∀ w ∈ F.S.W, ∀ x ∈ U, ∀ y ∈ UY, ∑ q, w q * x q * y q = 0) {j l : Γ}
    (hratio : ∀ x ∈ F.part U j, ∀ x' ∈ U, F.b j * x = F.a * x' → x' l = F.ρ l j * x l)
    (hl : l ∈ F.H) {v y κ : Γ → L} (hy : y ∈ UY) (hκ : κ ∈ F.part U j) (c : L)
    (hv'l : (v - c • κ) l = 0) (hv' : F.prB (F.b l * (v - c • κ)) (F.b j * y) = 0) :
    F.prB (F.b j * F.b l) (v * y) + F.ρ l j * v l * y l = 0 := by
  obtain ⟨κ', hκ', eκ⟩ := hκ.2
  have e0 : F.prB (F.b j * F.b l) (κ * y) = F.prB (F.b j * κ) (F.b l * y) := by
    simp only [prB_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun q _ => by ring
  have e1 : F.prB (F.b j * F.b l) (κ * y) = -(κ' l * y l) := by
    rw [e0, eκ, F.prB_a]
    have h1 := hpair _ (F.b_W l) _ hκ' _ hy
    have h2 := F.sum_H_b hl (κ' * y)
    simp only [Pi.mul_apply] at h2 ⊢
    rw [show ∑ q, κ' q * (F.b l q * y q) = 0 by
      rw [← h1]; exact Finset.sum_congr rfl fun q _ => by ring]
    rw [show ∑ q ∈ F.H, κ' q * (F.b l q * y q) = κ' l * y l by
      rw [← h2]; exact Finset.sum_congr rfl fun q _ => by ring]
    ring
  have hv : v = (v - c • κ) + c • κ := by rw [sub_add_cancel]
  have hvl : v l = c * κ l := by
    have := congrFun hv l
    rw [this, Pi.add_apply, hv'l, zero_add, Pi.smul_apply, smul_eq_mul]
  have e2 : F.prB (F.b j * F.b l) (v * y) = c * -(κ' l * y l) := by
    conv_lhs => rw [hv]
    rw [add_mul, map_add, F.prB_swap, hv', zero_add, smul_mul_assoc, map_smul, e1, smul_eq_mul]
  rw [e2, hratio κ hκ κ' hκ' eκ, hvl]
  ring

end Frame

end Castelnuovo.Q
