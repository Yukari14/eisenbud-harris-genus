import Castelnuovo.QSecBasic
import Castelnuovo.PartialOrth

/-!
# Theorem Q, §7: the frame `a, b_i` of a set `H` of `r` marked points, and the spaces `E`

Source: `sec2.tex` §2.1 (the objects `H`, `L = Γ - H`, `a`, `b_i`, `E`, `B_i`, `C_i`) as used in
`sec7.tex` §7.1.

`E = W²(-H) / aW` is realized as a quotient of `E0 = W²(-H) ⊆ L^Γ`; the paper's description
`Z^{⊥_L}/aW` is the same space, since a function vanishing on `H` is orthogonal to `Z` exactly when
it lies in `W²`. The dual space `E'` is not formed: the maps `C_i` take values in `Dual E`, through
the pairing `(s, t) = ∑_{q ∉ H} s(q) t(q) / a(q)`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Setting

variable (S : Setting L Γ)

/-- Numerics of the standing assumptions. -/
theorem card_eq (hs : S.Standing) : Fintype.card Γ = 2 * S.r + 2 * S.γ + 3 + 2 * S.ε := hs.card

theorem ε_le : S.ε ≤ 1 := by unfold Setting.ε; split_ifs <;> omega

theorem finrank_Z_eq (hs : S.Standing) : finrank L S.Z = S.γ + 2 + 2 * S.ε := by
  have h1 := finrank_Z S
  have h2 := hs.card
  unfold Setting.h at h1
  omega

end Setting

/-- A frame for a set `H` of `r` marked points (§2.1): the form `a` spanning `W(-H)`, the forms
`b_i` dual to the points of `H`, and elements `ζ_i ∈ Z` with `ζ_i(i) = 1` (used only to extend the
maps `C_i` from `Z(-i)` to `Z`). -/
structure Frame (S : Setting L Γ) (H : Finset Γ) where
  card_H : H.card = S.r
  a : Γ → L
  a_mem : a ∈ S.W
  a_van : ∀ q ∈ H, a q = 0
  a_ne : ∀ q ∉ H, a q ≠ 0
  b : Γ → Γ → L
  b_mem : ∀ i, b i ∈ S.W
  b_eval : ∀ i ∈ H, ∀ j ∈ H, b i j = if j = i then 1 else 0
  ζ : Γ → Γ → L
  ζ_mem : ∀ i, ζ i ∈ S.Z
  ζ_eval : ∀ i ∈ H, ζ i i = 1

namespace Frame

variable {S : Setting L Γ} {H : Finset Γ}

theorem card_compl (hs : S.Standing) (F : Frame S H) : S.r + 1 ≤ Hᶜ.card := by
  rw [Finset.card_compl, F.card_H, hs.card]; omega

theorem b_self (F : Frame S H) {i : Γ} (hi : i ∈ H) : F.b i i = 1 := by
  rw [F.b_eval i hi i hi, if_pos rfl]

theorem b_other (F : Frame S H) {i j : Γ} (hi : i ∈ H) (hj : j ∈ H) (hij : j ≠ i) : F.b i j = 0 := by
  rw [F.b_eval i hi j hj, if_neg hij]

/-- A linear form vanishing on `H` is a multiple of `a`. -/
theorem eq_smul_a (hs : S.Standing) (F : Frame S H) {f : Γ → L} (hf : f ∈ S.W)
    (h0 : ∀ q ∈ H, f q = 0) : ∃ c : L, f = c • F.a := by
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 ∉ H := by
    have := F.card_compl hs
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < Hᶜ.card)
    exact ⟨q, Finset.mem_compl.1 hq⟩
  refine ⟨f q0 / F.a q0, ?_⟩
  have hz : f - (f q0 / F.a q0) • F.a = 0 := by
    apply Setting.W_eq_zero S (S.W.sub_mem hf (S.W.smul_mem _ F.a_mem))
      (Q := insert q0 H) (by rw [Finset.card_insert_of_notMem hq0, F.card_H])
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · simp [F.a_ne q hq0]
    · simp [h0 q hq, F.a_van q hq]
  exact sub_eq_zero.1 hz

/-- `a` together with the `b_i` spans `W`: `w = c a + ∑_{i ∈ H} w(i) b_i`. -/
theorem decomp (hs : S.Standing) (F : Frame S H) {w : Γ → L} (hw : w ∈ S.W) :
    ∃ c : L, w = c • F.a + ∑ i ∈ H, w i • F.b i := by
  have hmem : w - ∑ i ∈ H, w i • F.b i ∈ S.W :=
    S.W.sub_mem hw (S.W.sum_mem fun i _ => S.W.smul_mem _ (F.b_mem i))
  obtain ⟨c, hc⟩ := F.eq_smul_a hs hmem (fun q hq => by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q (fun i hi hiq => by rw [F.b_other hi hq (Ne.symm hiq), mul_zero])
      (fun h => absurd hq h), F.b_self hq, mul_one, sub_self])
  exact ⟨c, by rw [← hc]; abel⟩

/-- Multiplication by `a` is injective on `W`. -/
theorem a_mul_inj (hs : S.Standing) (F : Frame S H) {w : Γ → L} (hw : w ∈ S.W)
    (h0 : F.a * w = 0) : w = 0 := by
  apply Setting.W_eq_zero S hw (F.card_compl hs)
  intro q hq
  have := congrFun h0 q
  simp only [Pi.mul_apply, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (F.a_ne q (Finset.mem_compl.1 hq))

/-- `aW`. -/
def aW (F : Frame S H) : Submodule L (Γ → L) := S.W.map (LinearMap.mulLeft L F.a)

theorem mem_aW (F : Frame S H) {x : Γ → L} : x ∈ F.aW ↔ ∃ w ∈ S.W, F.a * w = x := by
  simp [aW]

theorem finrank_aW (hs : S.Standing) (F : Frame S H) : finrank L F.aW = S.r + 1 := by
  rw [aW, ← S.finrank_W]
  have hinj : Function.Injective ((LinearMap.mulLeft L F.a).comp S.W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (F.a_mul_inj hs w.2 (by simpa using hw))
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

/-- `E0 = W²(-H)`. -/
def E0 (_F : Frame S H) : Submodule L (Γ → L) := van (S.W ^ 2) H

theorem aW_le_E0 (F : Frame S H) : F.aW ≤ F.E0 := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := F.mem_aW.1 hx
  refine mem_van.2 ⟨?_, fun q hq => by simp [F.a_van q hq]⟩
  rw [pow_two]; exact Submodule.mul_mem_mul F.a_mem hw

theorem b_mul_mem_E0 (F : Frame S H) {j : Γ} (hj : j ∈ H) {v : Γ → L} (hv : v ∈ S.W)
    (hvj : v j = 0) : F.b j * v ∈ F.E0 := by
  refine mem_van.2 ⟨by rw [pow_two]; exact Submodule.mul_mem_mul (F.b_mem j) hv, fun q hq => ?_⟩
  by_cases hqj : q = j
  · subst hqj; simp [hvj]
  · simp [F.b_other hj hq hqj]

/-- `aW` inside `E0`. -/
def N (F : Frame S H) : Submodule L ↥F.E0 := F.aW.comap F.E0.subtype

/-- `E = W²(-H) / aW`. -/
abbrev E (F : Frame S H) := ↥F.E0 ⧸ F.N

theorem finrank_E0 (F : Frame S H) : finrank L F.E0 + S.r = S.h := by
  have h := Setting.uniform_W2 S H
  rw [F.card_H, min_eq_left (by unfold Setting.h; omega)] at h
  unfold E0; omega

theorem finrank_N (hs : S.Standing) (F : Frame S H) : finrank L F.N = S.r + 1 := by
  rw [← F.finrank_aW hs, N, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.2 F.aW_le_E0]

theorem finrank_E (hs : S.Standing) (F : Frame S H) : finrank L F.E = S.γ := by
  have h1 := Submodule.finrank_quotient_add_finrank F.N
  have h2 := F.finrank_E0
  rw [F.finrank_N hs] at h1
  unfold Setting.h at h2
  show finrank L (↥F.E0 ⧸ F.N) = S.γ
  omega

/-- The pairing `(x, t) = ∑_{q ∉ H} x(q) t(q) / a(q)`. -/
noncomputable def pr (F : Frame S H) : (Γ → L) →ₗ[L] (Γ → L) →ₗ[L] L :=
  LinearMap.mk₂ L (fun x t => ∑ q ∈ Hᶜ, x q * t q / F.a q)
    (fun x x' t => by simp [add_mul, add_div, Finset.sum_add_distrib])
    (fun c x t => by simp [Finset.mul_sum, mul_assoc, mul_div_assoc])
    (fun x t t' => by simp [mul_add, add_div, Finset.sum_add_distrib])
    (fun c x t => by simp [Finset.mul_sum, mul_div_assoc, mul_left_comm])

theorem pr_apply (F : Frame S H) (x t : Γ → L) : F.pr x t = ∑ q ∈ Hᶜ, x q * t q / F.a q := rfl

theorem pr_comm (F : Frame S H) (x t : Γ → L) : F.pr x t = F.pr t x := by
  simp only [pr_apply, mul_comm]

/-- `(a w, t) = ∑_{q ∉ H} w t`. -/
theorem pr_a_mul (F : Frame S H) (w t : Γ → L) : F.pr (F.a * w) t = ∑ q ∈ Hᶜ, w q * t q := by
  rw [pr_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := F.a_ne q (Finset.mem_compl.1 hq)
  simp only [Pi.mul_apply]; field_simp

/-- A sum over the complement of `H` of a function vanishing on `H` is the sum over `Γ`. -/
theorem sum_compl_eq (f : Γ → L) (hf : ∀ q ∈ H, f q = 0) : ∑ q ∈ Hᶜ, f q = ∑ q, f q := by
  rw [← Finset.sum_add_sum_compl H f, Finset.sum_eq_zero hf, zero_add]

end Frame

namespace Frame

variable {S : Setting L Γ} {H : Finset Γ} (F : Frame S H)

/-- `v ↦ b_j (v - v(j) b_j)`, which is `B_j` on `W(-j)`. -/
noncomputable def Afun (j : ↥H) : ↥S.W →ₗ[L] ↥F.E0 :=
  LinearMap.codRestrict F.E0
    { toFun := fun v => F.b j * ((v : Γ → L) - (v : Γ → L) j • F.b j)
      map_add' := fun v v' => by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]; ring
      map_smul' := fun c v => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        rw [← smul_sub, mul_smul_comm] }
    (fun v => F.b_mul_mem_E0 j.2 (S.W.sub_mem v.2 (S.W.smul_mem _ (F.b_mem j)))
      (by simp [F.b_self j.2]))

theorem Afun_coe (j : ↥H) (v : ↥S.W) :
    ((F.Afun j v : ↥F.E0) : Γ → L) = F.b j * ((v : Γ → L) - (v : Γ → L) j • F.b j) := rfl

/-- `y ↦ b_j (y - y(j) ζ_j)`. -/
noncomputable def Cfun (j : ↥H) : ↥S.Z →ₗ[L] (Γ → L) where
  toFun y := F.b j * ((y : Γ → L) - (y : Γ → L) j • F.ζ j)
  map_add' y y' := by simp only [Submodule.coe_add, Pi.add_apply, add_smul]; ring
  map_smul' c y := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
    rw [← smul_sub, mul_smul_comm]

/-- The functional `x ↦ (x, b_j y')` on `E0`. -/
noncomputable def Cpre (j : ↥H) : ↥S.Z →ₗ[L] (↥F.E0 →ₗ[L] L) :=
  ((F.pr.comp F.E0.subtype).flip).comp (F.Cfun j)

theorem Cpre_apply (j : ↥H) (y : ↥S.Z) (x : ↥F.E0) : F.Cpre j y x = F.pr x (F.Cfun j y) := rfl

/-- `⟨w b, y⟩ = 0` for `w, b ∈ W`, `y ∈ Z`. -/
theorem dot_Z {w b y : Γ → L} (hw : w ∈ S.W) (hb : b ∈ S.W) (hy : y ∈ S.Z) :
    ∑ q, w q * b q * y q = 0 := by
  have := hy (w * b) (by rw [pow_two]; exact Submodule.mul_mem_mul hw hb)
  rw [← this]; exact Finset.sum_congr rfl fun q _ => by simp [mul_comm]

theorem Cpre_ker (j : ↥H) (y : ↥S.Z) : F.N ≤ LinearMap.ker (F.Cpre j y) := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := F.mem_aW.1 hx
  rw [LinearMap.mem_ker, Cpre_apply, show (x : Γ → L) = F.a * w from hwx.symm, pr_a_mul]
  have hy' : (y : Γ → L) - (y : Γ → L) j • F.ζ j ∈ S.Z :=
    S.Z.sub_mem y.2 (S.Z.smul_mem _ (F.ζ_mem j))
  rw [sum_compl_eq]
  · have := dot_Z hw (F.b_mem j) hy'
    rw [← this]; refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Cfun, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]; ring
  · intro q hq
    simp only [Cfun, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hqj : q = j
    · subst hqj; simp [F.ζ_eval j j.2]
    · simp [F.b_other j.2 hq hqj]

/-- `C_j : Z → E^∨`. -/
noncomputable def C (j : ↥H) : ↥S.Z →ₗ[L] Module.Dual L F.E where
  toFun y := F.N.liftQ (F.Cpre j y) (F.Cpre_ker j y)
  map_add' y y' := Submodule.linearMap_qext _ (by ext x; simp)
  map_smul' c y := Submodule.linearMap_qext _ (by ext x; simp)

/-- The partial system of §7.1: `J = H`, `T = W`, `Y = Z`, `A_j = B_j`, `C_j = C_j`. -/
noncomputable def data : Partial.Data L ↥H ↥S.W ↥S.Z F.E where
  eT j := (LinearMap.proj (j : Γ)).comp S.W.subtype
  eY j := (LinearMap.proj (j : Γ)).comp S.Z.subtype
  A j := F.N.mkQ.comp (F.Afun j)
  C j := F.C j

@[simp] theorem data_eT (j : ↥H) (v : ↥S.W) : F.data.eT j v = (v : Γ → L) j := rfl
@[simp] theorem data_eY (j : ↥H) (y : ↥S.Z) : F.data.eY j y = (y : Γ → L) j := rfl

theorem data_A (j : ↥H) (v : ↥S.W) : F.data.A j v = F.N.mkQ (F.Afun j v) := rfl

theorem Afun_of_zero (j : ↥H) (v : ↥S.W) (hv : (v : Γ → L) j = 0) :
    ((F.Afun j v : ↥F.E0) : Γ → L) = F.b j * v := by
  rw [Afun_coe, hv, zero_smul, sub_zero]

theorem data_C_mk (j : ↥H) (y : ↥S.Z) (hy : (y : Γ → L) j = 0) (x : ↥F.E0) :
    F.data.C j y (F.N.mkQ x) = F.pr x (F.b j * y) := by
  change F.N.liftQ (F.Cpre j y) _ (F.N.mkQ x) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Cpre_apply]
  simp [Cfun, hy]

/-- The exchange identity (Lemma `s2-exchange`). -/
theorem exchange : F.data.Exchange := by
  intro j l hjl v hvj hvl y hyj hyl
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective F.N (F.data.A j v)
  obtain ⟨x', hx'⟩ := Submodule.Quotient.mk_surjective F.N (F.data.A l v)
  have e1 : F.data.A j v = F.N.mkQ (F.Afun j v) := rfl
  have e2 : F.data.A l v = F.N.mkQ (F.Afun l v) := rfl
  rw [e1, e2, data_C_mk F l y hyl, data_C_mk F j y hyj, Afun_of_zero F j v hvj,
    Afun_of_zero F l v hvl, pr_apply, pr_apply]
  exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring

end Frame

section Transport

theorem inv_mapS (g : Symm L Γ) {U : Submodule L (Γ → L)} (h : g.mapS U = U) :
    (inv g).mapS U = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := (mem_mapS _).1 hx
    rw [← h] at hu
    obtain ⟨u', hu', rfl⟩ := (mem_mapS _).1 hu
    simpa using hu'
  · intro hx
    rw [mem_mapS]
    refine ⟨g.act x, ?_, by simp⟩
    rw [← h]; exact act_mem_mapS g hx

/-- The action on an invariant subspace. -/
def actEquiv (g : Symm L Γ) (U : Submodule L (Γ → L)) (h : g.mapS U = U) : ↥U ≃+ ↥U where
  toFun u := ⟨g.act u, by have := act_mem_mapS g u.2; rwa [h] at this⟩
  invFun u := ⟨(inv g).act u, by have := act_mem_mapS (inv g) u.2; rwa [inv_mapS g h] at this⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  map_add' u u' := by ext; simp [act_add]

@[simp] theorem actEquiv_coe (g : Symm L Γ) (U : Submodule L (Γ → L)) (h : g.mapS U = U)
    (u : ↥U) : ((actEquiv g U h u : ↥U) : Γ → L) = g.act u := rfl

theorem act_div (g : Symm L Γ) (f f' : Γ → L) : g.act (f / f') = g.act f / g.act f' := by
  funext q; simp [Symm.act]

theorem sum_compl_act (g : Symm L Γ) {H : Finset Γ} (hH : ∀ x, g.π x ∈ H ↔ x ∈ H) (f : Γ → L) :
    ∑ q ∈ Hᶜ, g.act f q = g.σ (∑ q ∈ Hᶜ, f q) := by
  rw [map_sum]
  have hc : Hᶜ.map g.π.symm.toEmbedding = Hᶜ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro hx; apply hy; have := (hH (g.π.symm y)).2 hx; simpa using this
    · intro hx; refine ⟨g.π x, fun h => hx ((hH x).1 h), by simp⟩
  conv_rhs => rw [← hc, Finset.sum_map]
  simp [Symm.act]

theorem sum_act (g : Symm L Γ) (f : Γ → L) : ∑ q, g.act f q = g.σ (∑ q, f q) := by
  rw [map_sum, ← Equiv.sum_comp g.π]; simp

namespace Frame

variable {S : Setting L Γ} {H : Finset Γ} (F : Frame S H) (g : Symm L Γ)
  (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H)

include hH in
theorem map_H : H.map g.π.toEmbedding = H := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact (hH x).2 hx
  · rw [Finset.card_map]

include hW in
theorem act_mem_W {f : Γ → L} (hf : f ∈ S.W) : g.act f ∈ S.W := by
  rw [← hW]; exact act_mem_mapS g hf

include hH in
theorem symm_mem {q : Γ} (hq : q ∈ H) : g.π.symm q ∈ H := by
  rw [← hH]; simpa using hq

include hW hH in
theorem act_a (hs : S.Standing) : ∃ c : L, c ≠ 0 ∧ g.act F.a = c • F.a := by
  obtain ⟨c, hc⟩ := F.eq_smul_a hs (act_mem_W g hW F.a_mem) (fun q hq => by
    rw [act_apply, F.a_van _ (symm_mem g hH hq), map_zero])
  refine ⟨c, fun h0 => ?_, hc⟩
  rw [h0, zero_smul] at hc
  have h1 : F.a = 0 := act_injective g (by rw [hc, act_zero])
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (by have := F.card_compl hs; omega : 0 < Hᶜ.card)
  exact F.a_ne q (Finset.mem_compl.1 hq) (by rw [h1]; rfl)

include hW hH in
theorem act_b (hs : S.Standing) {i : Γ} (hi : i ∈ H) :
    ∃ c : L, g.act (F.b i) = F.b (g.π i) + c • F.a := by
  have hπi : g.π i ∈ H := (hH i).2 hi
  obtain ⟨c, hc⟩ := F.eq_smul_a hs (S.W.sub_mem (act_mem_W g hW (F.b_mem i)) (F.b_mem (g.π i)))
    (fun q hq => by
      have hq' := symm_mem g hH hq
      rw [Pi.sub_apply, act_apply, F.b_eval i hi _ hq', F.b_eval _ hπi q hq]
      by_cases h : q = g.π i
      · subst h; simp
      · have : g.π.symm q ≠ i := fun e => h (by rw [← e]; simp)
        simp [h, this])
  exact ⟨c, by rw [← hc]; abel⟩

include hW hH in
theorem mapS_E0 : g.mapS F.E0 = F.E0 := by
  unfold E0; rw [mapS_van, Setting.mapS_W2 S hW, map_H g hH]

include hH in
theorem inv_hH : ∀ x, (inv g).π x ∈ H ↔ x ∈ H := by
  intro x
  have := hH (g.π.symm x)
  simp only [Equiv.apply_symm_apply] at this
  simp only [inv]; exact this.symm

/-- The action on `E0`. -/
def actE0 : ↥F.E0 →ₛₗ[(g.σ : L →+* L)] ↥F.E0 where
  toFun x := ⟨g.act x, by have := act_mem_mapS g x.2; rwa [F.mapS_E0 g hW hH] at this⟩
  map_add' x y := by ext; simp [act_add]
  map_smul' c x := by ext; simp [act_smul]

@[simp] theorem actE0_coe (x : ↥F.E0) : ((F.actE0 g hW hH x : ↥F.E0) : Γ → L) = g.act x := rfl

theorem N_le (hs : S.Standing) : F.N ≤ F.N.comap (F.actE0 g hW hH) := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := F.mem_aW.1 hx
  obtain ⟨c, -, hc⟩ := F.act_a g hW hH hs
  rw [Submodule.mem_comap]
  show g.act (x : Γ → L) ∈ F.aW
  rw [show (x : Γ → L) = F.a * w from hwx.symm, act_mul, hc, smul_mul_assoc, ← mul_smul_comm]
  exact F.mem_aW.2 ⟨_, S.W.smul_mem _ (act_mem_W g hW hw), rfl⟩

/-- The action on `E`. -/
noncomputable def gE (hs : S.Standing) : F.E ≃+ F.E where
  toFun := F.N.mapQ F.N (F.actE0 g hW hH) (F.N_le g hW hH hs)
  invFun := F.N.mapQ F.N (F.actE0 (inv g) (inv_mapS g hW) (inv_hH g hH))
    (F.N_le (inv g) (inv_mapS g hW) (inv_hH g hH) hs)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H x => simp only [Submodule.mapQ_apply]; congr 1; ext; simp
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H x => simp only [Submodule.mapQ_apply]; congr 1; ext; simp
  map_add' x y := map_add _ x y

theorem gE_mk (hs : S.Standing) (x : ↥F.E0) :
    F.gE g hW hH hs (F.N.mkQ x) = F.N.mkQ (F.actE0 g hW hH x) := rfl

/-- The symmetry of the partial system induced by an element of `𝒢` preserving `H`. -/
noncomputable def induce (hs : S.Standing) : F.data.Symm where
  σ := g.σ
  π := g.π.subtypePerm hH
  gT := actEquiv g S.W hW
  gY := actEquiv g S.Z (Setting.mapS_Z S hW)
  gE := F.gE g hW hH hs
  gT_smul c v := by ext; simp [act_smul]
  gY_smul c y := by ext; simp [act_smul]
  gE_smul c x := LinearMap.map_smulₛₗ (F.N.mapQ F.N (F.actE0 g hW hH) (F.N_le g hW hH hs)) c x
  lamT _ := 1
  lamT_ne _ := one_ne_zero
  eT_map j v := by simp
  lamY _ := 1
  lamY_ne _ := one_ne_zero
  eY_map j y := by simp
  mu _ := 1
  mu_ne _ := one_ne_zero
  A_map j v hv := by
    rw [one_smul, data_A, data_A, gE_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    obtain ⟨c, hc⟩ := F.act_b g hW hH hs j.2
    have hv' : (v : Γ → L) j = 0 := hv
    refine F.mem_aW.2 ⟨-(c • g.act v), S.W.neg_mem (S.W.smul_mem _ (act_mem_W g hW v.2)), ?_⟩
    show _ = (F.Afun ⟨g.π j, _⟩ (actEquiv g S.W hW v) : Γ → L) - g.act (F.Afun j v : Γ → L)
    rw [Afun_of_zero, Afun_of_zero F j v hv', act_mul, hc]
    · simp only [actEquiv_coe]; rw [mul_neg, mul_smul_comm]; ring_nf
      simp [add_mul, smul_mul_assoc, mul_comm]
    · simp [hv']
  nu _ := (F.act_a g hW hH hs).choose
  nu_ne _ := (F.act_a g hW hH hs).choose_spec.1
  C_map j y hy x := by
    induction x using Submodule.Quotient.induction_on with
    | H x0 =>
    have hy' : (y : Γ → L) j = 0 := hy
    have hc' := (F.act_a g hW hH hs).choose_spec.2
    have hc'0 := (F.act_a g hW hH hs).choose_spec.1
    set c' := (F.act_a g hW hH hs).choose
    obtain ⟨c, hc⟩ := F.act_b g hW hH hs j.2
    have hy1 : ((actEquiv g S.Z (Setting.mapS_Z S hW) y : ↥S.Z) : Γ → L) (g.π j) = 0 := by
      simp [hy']
    rw [← Submodule.mkQ_apply, gE_mk]
    erw [data_C_mk F ⟨g.π j, (hH j).2 j.2⟩ _ hy1, data_C_mk F j y hy', pr_apply, pr_apply]
    simp only [actEquiv_coe, actE0_coe, Pi.mul_apply]
    have hx0 := mem_van.1 x0.2
    have hax : ∀ q ∈ H, g.act (x0 : Γ → L) q = 0 := fun q hq => by
      rw [act_apply, hx0.2 _ (symm_mem g hH hq), map_zero]
    have hpt : ∀ q ∈ Hᶜ, g.act (x0 : Γ → L) q * (F.b (g.π j) q * g.act (y : Γ → L) q) / F.a q =
        c' * g.act ((x0 : Γ → L) * (F.b j * y) / F.a) q -
          c * (g.act (x0 : Γ → L) q * g.act (y : Γ → L) q) := by
      intro q hq
      have haq := F.a_ne q (Finset.mem_compl.1 hq)
      have hbq := congrFun hc q
      have haq' := congrFun hc' q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbq haq'
      rw [act_div, act_mul, act_mul]
      simp only [Pi.div_apply, Pi.mul_apply]
      rw [hbq, haq']
      field_simp
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_compl_act g hH]
    have h2 : ∑ q ∈ Hᶜ, g.act (x0 : Γ → L) q * g.act (y : Γ → L) q = 0 := by
      rw [sum_compl_eq _ (fun q hq => by rw [hax q hq, zero_mul])]
      have := sum_act g ((x0 : Γ → L) * y)
      simp only [act_mul, Pi.mul_apply] at this
      rw [this]
      have h3 := y.2 (x0 : Γ → L) hx0.1
      rw [show ∑ q, (x0 : Γ → L) q * (y : Γ → L) q = ∑ q, (y : Γ → L) q * (x0 : Γ → L) q from
        Finset.sum_congr rfl fun q _ => mul_comm _ _, h3, map_zero]
    rw [h2, mul_zero, sub_zero]
    simp only [Pi.div_apply, Pi.mul_apply]

end Frame

end Transport

/-- Frames exist. -/
theorem Frame.nonempty (S : Setting L Γ) (hs : S.Standing) {H : Finset Γ} (hH : H.card = S.r) :
    Nonempty (Frame S H) := by
  -- `a`
  have hWH := Setting.uniform_W S H
  rw [hH, min_eq_left (by omega)] at hWH
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by omega : 1 ≤ finrank L (van S.W H)))
  have haH := (mem_van.1 ha)
  have hane : ∀ q ∉ H, a q ≠ 0 := by
    intro q hq h0
    apply ha0
    apply Setting.W_eq_zero S haH.1 (Q := insert q H) (by rw [Finset.card_insert_of_notMem hq, hH])
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h0
    · exact haH.2 j hj
  -- `b`
  have hb : ∀ i, ∃ f ∈ S.W, i ∈ H → ∀ j ∈ H, f j = if j = i then 1 else 0 := by
    intro i
    by_cases hi : i ∈ H
    · obtain ⟨f, hf, hfi⟩ := Setting.exists_W_ne S (Q := H.erase i)
        (by rw [Finset.card_erase_of_mem hi, hH]; omega) (Finset.notMem_erase i H)
      refine ⟨(f i)⁻¹ • f, S.W.smul_mem _ (mem_van.1 hf).1, fun _ j hj => ?_⟩
      split_ifs with hji
      · subst hji; simp [hfi]
      · simp [(mem_van.1 hf).2 j (Finset.mem_erase.2 ⟨hji, hj⟩)]
    · exact ⟨0, S.W.zero_mem, fun h => absurd h hi⟩
  choose b hbW hbe using hb
  -- `ζ`
  have hz : ∀ i, ∃ y ∈ S.Z, y i = 1 := by
    intro i
    have h1 := Setting.uniform_Z S {i}
    have h2 := Setting.finrank_Z_eq S hs
    rw [Finset.card_singleton, min_eq_left (by omega)] at h1
    obtain ⟨y, hy, hyi⟩ := exists_ne_of_finrank_lt (U := S.Z) (P := ∅) (q := i)
      (by rw [show (insert i ∅ : Finset Γ) = {i} from rfl, van_eq_vanF S.Z ∅, vanF_empty]; omega)
    exact ⟨(y i)⁻¹ • y, S.Z.smul_mem _ (mem_van.1 hy).1, by simp [hyi]⟩
  choose ζ hζZ hζe using hz
  exact ⟨⟨hH, a, haH.1, haH.2, hane, b, hbW, fun i hi => hbe i hi, ζ, hζZ, fun i _ => hζe i⟩⟩

end Castelnuovo.Q.Sec
