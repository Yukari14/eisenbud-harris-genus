import Castelnuovo.QTanUniform

/-!
# Theorem Q, §2.1: a frame `H`, the forms `a`, `b_i`, the quotient `E` and the maps `B_i`, `C_i`

Source: `sec2.tex`, §2.1 (Lemma `s2-E`, the maps `B_i`, `C_i`, Lemma `s2-kernels`).

A frame is a set `H` of `r` marked points.  `W(-H)` is spanned by `a`, which vanishes at no point
of `L = Γ \ H`; `b_i ∈ W` is dual to the points of `H`.

Deviation from the paper (equivalent, chosen to avoid restricting to `L`):
* `E = W²(-H) / aW` (the paper's `Z^{⊥_L}/aW`; the two agree since `Z^⊥ = W²`).
* `E'` is replaced by the dual space `E^∨`; `C_i y` is the functional `[s] ↦ ∑ s b_i y / a`.
  The paper's perfect pairing becomes the statement `ker C_i = N_i` (`mem_N_iff`), proved by
  constructing the partner directly.
* `M_i`, `N_i` are defined as the elements of `W(-i)`, `Z(-i)` having a partner
  (`b_i x = a x̃`); Lemma `s2-pencil` identifies them with `ker B_i`, `ker C_i`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

variable (L Γ) in
/-- A frame: the standing setting together with a set `H` of `r` marked points. -/
structure Frame where
  S : Setting L Γ
  hS : S.Standing
  H : Finset Γ
  card_H : H.card = S.r

namespace Frame

variable (F : Frame L Γ)

theorem card_Γ : Fintype.card Γ = 2 * F.S.r + 2 * F.S.γ + 3 + 2 * F.S.ε := F.hS.card

theorem three_le_r : 3 ≤ F.S.r := F.hS.three_le_r

theorem hγ : F.S.γ + 2 ≤ F.S.r := F.S.hγ

/-- `|L| = d - r`. -/
theorem card_compl : (Finset.univ \ F.H).card = F.S.r + 2 * F.S.γ + 3 + 2 * F.S.ε := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, F.card_Γ, F.card_H]
  omega

theorem exists_out : ∃ q, q ∉ F.H := by
  by_contra h
  push_neg at h
  have : (Finset.univ \ F.H).card = 0 := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact fun q _ => h q
  rw [F.card_compl] at this
  omega

/-! ### The form `a` -/

theorem finrank_vanH : finrank L (van F.S.W F.H) = 1 := by
  rw [F.S.finrank_van_W, F.card_H]; omega

theorem exists_a : ∃ a ∈ van F.S.W F.H, a ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro h
  have := F.finrank_vanH
  rw [h, finrank_bot] at this
  omega

/-- The form `a` spanning `W(-H)`. -/
noncomputable def a : Γ → L := F.exists_a.choose

theorem a_mem_vanH : F.a ∈ van F.S.W F.H := F.exists_a.choose_spec.1

theorem a_ne_zero : F.a ≠ 0 := F.exists_a.choose_spec.2

theorem a_W : F.a ∈ F.S.W := (mem_van.1 F.a_mem_vanH).1

theorem a_H {q : Γ} (hq : q ∈ F.H) : F.a q = 0 := (mem_van.1 F.a_mem_vanH).2 q hq

theorem a_ne {q : Γ} (hq : q ∉ F.H) : F.a q ≠ 0 := by
  intro h0
  have hmem : F.a ∈ van F.S.W (insert q F.H) := by
    rw [van_insert]
    exact Submodule.mem_inf.2 ⟨F.a_mem_vanH, LinearMap.mem_ker.2 h0⟩
  have hdim : finrank L (van F.S.W (insert q F.H)) = 0 := by
    rw [F.S.finrank_van_W, Finset.card_insert_of_notMem hq, F.card_H]; omega
  rw [Submodule.finrank_eq_zero] at hdim
  rw [hdim, Submodule.mem_bot] at hmem
  exact F.a_ne_zero hmem

theorem vanH_eq {x : Γ → L} (hx : x ∈ van F.S.W F.H) : ∃ c : L, x = c • F.a := by
  have h1 : finrank L (van F.S.W F.H) = 1 := F.finrank_vanH
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨F.a, F.a_mem_vanH⟩ : van F.S.W F.H)
    (fun h => F.a_ne_zero (congrArg Subtype.val h))).1 h1 ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-! ### The forms `b_i` -/

theorem exists_b {i : Γ} (hi : i ∈ F.H) :
    ∃ b ∈ F.S.W, b i = 1 ∧ ∀ j ∈ F.H, j ≠ i → b j = 0 := by
  have hlt : finrank L (van F.S.W (insert i (F.H.erase i))) <
      finrank L (van F.S.W (F.H.erase i)) := by
    rw [Finset.insert_erase hi, F.S.finrank_van_W, F.S.finrank_van_W,
      Finset.card_erase_of_mem hi, F.card_H]
    have := F.three_le_r
    omega
  obtain ⟨u, hu, hui⟩ := exists_van_ne _ _ (Finset.notMem_erase i F.H) hlt
  refine ⟨(u i)⁻¹ • u, F.S.W.smul_mem _ (mem_van.1 hu).1, ?_, fun j hj hji => ?_⟩
  · simp [inv_mul_cancel₀ hui]
  · simp [(mem_van.1 hu).2 j (Finset.mem_erase.2 ⟨hji, hj⟩)]

open Classical in
/-- The forms `b_i`, `i ∈ H`, dual to the points of `H` (zero for `i ∉ H`). -/
noncomputable def b (i : Γ) : Γ → L := if hi : i ∈ F.H then (F.exists_b hi).choose else 0

theorem b_W (i : Γ) : F.b i ∈ F.S.W := by
  unfold b; split_ifs with hi
  · exact (F.exists_b hi).choose_spec.1
  · exact F.S.W.zero_mem

theorem b_self {i : Γ} (hi : i ∈ F.H) : F.b i i = 1 := by
  unfold b; rw [dif_pos hi]; exact (F.exists_b hi).choose_spec.2.1

theorem b_ne {i j : Γ} (hi : i ∈ F.H) (hj : j ∈ F.H) (hji : j ≠ i) : F.b i j = 0 := by
  unfold b; rw [dif_pos hi]; exact (F.exists_b hi).choose_spec.2.2 j hj hji

theorem b_apply {i j : Γ} (hi : i ∈ F.H) (hj : j ∈ F.H) : F.b i j = if j = i then 1 else 0 := by
  split_ifs with h
  · subst h; exact F.b_self hi
  · exact F.b_ne hi hj h

/-- `b_i v` vanishes on `H` when `v(i) = 0`. -/
theorem b_mul_H {i : Γ} {v : Γ → L} (hv : v i = 0) {j : Γ} (hj : j ∈ F.H) :
    (F.b i * v) j = 0 := by
  by_cases hi : i ∈ F.H
  · by_cases hji : j = i
    · subst hji; simp [hv]
    · simp [F.b_ne hi hj hji]
  · simp [b, hi]

/-! ### Coordinates in the basis `a, (b_l)` -/

/-- A fixed point outside `H`. -/
noncomputable def q0 : Γ := F.exists_out.choose

theorem q0_out : F.q0 ∉ F.H := F.exists_out.choose_spec

/-- The `a`-coordinate. -/
noncomputable def coefA : (Γ → L) →ₗ[L] L :=
  (F.a F.q0)⁻¹ • ((LinearMap.proj F.q0 : (Γ → L) →ₗ[L] L) -
    ∑ l ∈ F.H, F.b l F.q0 • (LinearMap.proj l : (Γ → L) →ₗ[L] L))

theorem coefA_apply (w : Γ → L) :
    F.coefA w = (F.a F.q0)⁻¹ * (w F.q0 - ∑ l ∈ F.H, F.b l F.q0 * w l) := by
  simp [coefA, LinearMap.sum_apply]

/-- Expansion of a linear form in the basis `a, (b_l)_{l ∈ H}`. -/
theorem expand {w : Γ → L} (hw : w ∈ F.S.W) :
    w = F.coefA w • F.a + ∑ l ∈ F.H, w l • F.b l := by
  set x := w - ∑ l ∈ F.H, w l • F.b l with hx
  have hxW : x ∈ F.S.W :=
    F.S.W.sub_mem hw (Submodule.sum_mem _ fun l _ => F.S.W.smul_mem _ (F.b_W l))
  have hxH : x ∈ van F.S.W F.H := by
    refine mem_van.2 ⟨hxW, fun j hj => ?_⟩
    rw [hx, Pi.sub_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [F.b_self hj]; ring
    · intro l hl hlj; rw [F.b_ne hl hj (Ne.symm hlj)]; ring
    · intro h; exact absurd hj h
  obtain ⟨c, hc⟩ := F.vanH_eq hxH
  have hc0 : c = F.coefA w := by
    have h1 := congrFun hc F.q0
    rw [hx, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ l ∈ F.H, F.b l F.q0 * w l = ∑ x ∈ F.H, w x * F.b x F.q0 :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [coefA_apply, h2, h1, mul_comm c, ← mul_assoc, inv_mul_cancel₀ (F.a_ne F.q0_out),
      one_mul]
  rw [← hc0, ← hc, hx, sub_add_cancel]

/-- `W(-H) ∩ W(-q) = 0` for `q ∉ H`; more generally a form vanishing outside `H` is zero. -/
theorem eq_zero_of_out {w : Γ → L} (hw : w ∈ F.S.W) (h : ∀ q, q ∉ F.H → w q = 0) : w = 0 := by
  have hmem : w ∈ van F.S.W (Finset.univ \ F.H) :=
    mem_van.2 ⟨hw, fun q hq => h q (Finset.mem_sdiff.1 hq).2⟩
  have hdim : finrank L (van F.S.W (Finset.univ \ F.H)) = 0 := by
    rw [F.S.finrank_van_W, F.card_compl]; omega
  rw [Submodule.finrank_eq_zero] at hdim
  rw [hdim, Submodule.mem_bot] at hmem
  exact hmem

/-- Elements of `W^⊥` supported on `H` vanish (since `W` has rank `r` on `H`). -/
theorem perpW_supp {f : Γ → L} (hf : ∀ w ∈ F.S.W, ∑ q, f q * w q = 0)
    (hL : ∀ q, q ∉ F.H → f q = 0) : f = 0 := by
  ext j
  by_cases hj : j ∈ F.H
  · have h := hf _ (F.b_W j)
    rw [Finset.sum_eq_single j] at h
    · rw [F.b_self hj, mul_one] at h; exact h
    · intro q _ hqj
      by_cases hq : q ∈ F.H
      · rw [F.b_ne hj hq hqj, mul_zero]
      · rw [hL q hq, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  · exact hL j hj

/-! ### The pairing `(s, t) = ∑ s t / a` -/

/-- The pairing of Lemma `s2-E`, summed over all of `Γ` (the terms on `H` are zero whenever it is
used, since `a⁻¹ = 0` there). -/
noncomputable def prB : (Γ → L) →ₗ[L] (Γ → L) →ₗ[L] L :=
  LinearMap.mk₂ L (fun s t => ∑ q, s q * t q * (F.a q)⁻¹)
    (fun s s' t => by simp [add_mul, Finset.sum_add_distrib])
    (fun c s t => by simp [mul_assoc, Finset.mul_sum])
    (fun s t t' => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c s t => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

theorem prB_apply (s t : Γ → L) : F.prB s t = ∑ q, s q * t q * (F.a q)⁻¹ := rfl

theorem prB_comm (s t : Γ → L) : F.prB s t = F.prB t s := by
  simp only [prB_apply]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `(a x, t) = ⟨x, t⟩` when `t` vanishes on `H`. -/
theorem prB_a_left (x t : Γ → L) (ht : ∀ q ∈ F.H, t q = 0) :
    F.prB (F.a * x) t = ∑ q, x q * t q := by
  rw [prB_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ F.H
  · simp [ht q hq]
  · simp only [Pi.mul_apply]
    field_simp [F.a_ne hq]

/-! ### The quotient `E = W²(-H)/aW` -/

/-- `W²(-H)`. -/
def W2H : Submodule L (Γ → L) := van (F.S.W ^ 2) F.H

/-- `aW`. -/
noncomputable def aW : Submodule L (Γ → L) := F.S.W.map (LinearMap.mulLeft L F.a)

theorem mem_aW {s : Γ → L} : s ∈ F.aW ↔ ∃ w ∈ F.S.W, F.a * w = s := by
  simp [aW]

theorem aW_le : F.aW ≤ F.W2H := by
  intro s hs
  obtain ⟨w, hw, rfl⟩ := F.mem_aW.1 hs
  refine mem_van.2 ⟨F.S.mul_mem_W2 F.a_W hw, fun q hq => ?_⟩
  simp [F.a_H hq]

/-- `aW` inside `W²(-H)`. -/
noncomputable def aW' : Submodule L F.W2H := F.aW.comap F.W2H.subtype

/-- `E = W²(-H)/aW`. -/
abbrev E := F.W2H ⧸ F.aW'

theorem finrank_aW : finrank L F.aW = F.S.r + 1 := by
  have hinj : Function.Injective ((LinearMap.mulLeft L F.a).domRestrict F.S.W) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have h0 : F.a * (w : Γ → L) = 0 := hw
    have : (w : Γ → L) = 0 := F.eq_zero_of_out w.2 fun q hq => by
      have := congrFun h0 q
      simp only [Pi.mul_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (F.a_ne hq)
    rw [Submodule.mem_bot]; exact Subtype.ext this
  have h := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict, F.S.finrank_W] at h
  exact h

theorem finrank_W2H : finrank L F.W2H = F.S.h - F.S.r := by
  unfold W2H; rw [F.S.finrank_van_W2, F.card_H]

theorem finrank_E : finrank L F.E = F.S.γ := by
  have h1 := Submodule.finrank_quotient_add_finrank F.aW'
  have h2 : finrank L F.aW' = finrank L F.aW := by
    rw [← Submodule.finrank_map_subtype_eq F.W2H F.aW', aW', Submodule.map_comap_subtype,
      inf_eq_right.2 F.aW_le]
  have h3 := F.finrank_aW
  have h4 := F.finrank_W2H
  unfold Setting.h at h4
  have h5 : finrank L F.E = finrank L (F.W2H ⧸ F.aW') := rfl
  omega

/-! ### The maps `B_i` and `C_i` -/

theorem b_mul_mem_W2H {i : Γ} {v : Γ → L} (hv : v ∈ F.S.W) (hvi : v i = 0) :
    F.b i * v ∈ F.W2H :=
  mem_van.2 ⟨F.S.mul_mem_W2 (F.b_W i) hv, fun _ hj => F.b_mul_H hvi hj⟩

/-- `W(-i) → W²(-H)`, `v ↦ b_i v`. -/
noncomputable def bMul (i : Γ) : ↥(van F.S.W {i}) →ₗ[L] F.W2H :=
  LinearMap.codRestrict F.W2H ((LinearMap.mulLeft L (F.b i)).comp (van F.S.W {i}).subtype)
    (fun v => F.b_mul_mem_W2H (van_le _ _ v.2) ((mem_van.1 v.2).2 i (Finset.mem_singleton_self i)))

/-- `B_i : W(-i) → E`, `v ↦ [b_i v]`. -/
noncomputable def B (i : Γ) : ↥(van F.S.W {i}) →ₗ[L] F.E := F.aW'.mkQ.comp (F.bMul i)

theorem B_apply (i : Γ) (v : ↥(van F.S.W {i})) :
    F.B i v = Submodule.Quotient.mk ⟨F.b i * v, F.b_mul_mem_W2H (van_le _ _ v.2)
      ((mem_van.1 v.2).2 i (Finset.mem_singleton_self i))⟩ := rfl

theorem B_eq_zero_iff (i : Γ) (v : ↥(van F.S.W {i})) :
    F.B i v = 0 ↔ ∃ w ∈ F.S.W, F.b i * (v : Γ → L) = F.a * w := by
  rw [B_apply, Submodule.Quotient.mk_eq_zero]
  simp only [aW', Submodule.mem_comap, Submodule.subtype_apply]
  rw [F.mem_aW]
  constructor
  · rintro ⟨w, hw, he⟩; exact ⟨w, hw, he.symm⟩
  · rintro ⟨w, hw, he⟩; exact ⟨w, hw, he.symm⟩

/-- The functional `s ↦ (s, b_i y)` on `W²(-H)`. -/
noncomputable def Chat (i : Γ) : ↥(van F.S.Z {i}) →ₗ[L] Module.Dual L F.W2H :=
  (LinearMap.lcomp L L F.W2H.subtype).comp
    (F.prB.flip.comp ((LinearMap.mulLeft L (F.b i)).comp (van F.S.Z {i}).subtype))

theorem Chat_apply (i : Γ) (y : ↥(van F.S.Z {i})) (s : F.W2H) :
    F.Chat i y s = F.prB s (F.b i * y) := rfl

theorem Chat_aW (i : Γ) (y : ↥(van F.S.Z {i})) : F.aW' ≤ LinearMap.ker (F.Chat i y) := by
  intro s hs
  rw [LinearMap.mem_ker, Chat_apply]
  have hs' : (s : Γ → L) ∈ F.aW := hs
  obtain ⟨w, hw, he⟩ := F.mem_aW.1 hs'
  have hyi : (y : Γ → L) i = 0 := (mem_van.1 y.2).2 i (Finset.mem_singleton_self i)
  rw [← he, F.prB_a_left w _ (fun q hq => F.b_mul_H hyi hq)]
  have := F.S.pair_Z hw (F.b_W i) (van_le _ _ y.2)
  rw [← this]
  exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring

/-- `C_i : Z(-i) → E^∨`, `y ↦ ([s] ↦ (s, b_i y))`. -/
noncomputable def C (i : Γ) : ↥(van F.S.Z {i}) →ₗ[L] Module.Dual L F.E where
  toFun y := F.aW'.liftQ (F.Chat i y) (F.Chat_aW i y)
  map_add' y y' := by
    apply Submodule.linearMap_qext
    ext s; simp
  map_smul' c y := by
    apply Submodule.linearMap_qext
    ext s; simp

theorem C_mk (i : Γ) (y : ↥(van F.S.Z {i})) (s : F.W2H) :
    F.C i y (Submodule.Quotient.mk s) = F.prB s (F.b i * y) := rfl

/-- `β_i = rank B_i = γ - δ_B`. -/
noncomputable def β (i : Γ) : ℕ := finrank L (LinearMap.range (F.B i))

/-- `κ_i = rank C_i = γ - δ_C`. -/
noncomputable def κ (i : Γ) : ℕ := finrank L (LinearMap.range (F.C i))

theorem β_le (i : Γ) : F.β i ≤ F.S.γ := by
  unfold β; rw [← F.finrank_E]; exact Submodule.finrank_le _

theorem κ_le (i : Γ) : F.κ i ≤ F.S.γ := by
  unfold κ; rw [← F.finrank_E, ← Subspace.dual_finrank_eq]; exact Submodule.finrank_le _

end Frame

end Castelnuovo.Q
