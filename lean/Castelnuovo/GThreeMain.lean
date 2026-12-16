import Castelnuovo.GThreeForm

/-!
# §4 of the genus paper (`secC_three.tex`), §§4.2–4.3: the enlargement `U ⊋ W`

Hypotheses (`Hyp`): (eq:three-hyp) `h₂ ≥ 3r`, `s = h₃ - h₂ ≤ 2r - 1`, `d ≥ 3s + 4`, and the
quartic relation `μ ⊥ W⁴` nowhere zero; symmetric position in the form of the paper (Galois image
contains `A_d`) is `hfull`: every even permutation comes from a symmetry fixing `W` and `μ` (`μ`
is defined over the base field; this is an external input).

`enlarge` (Proposition `three-U` and the end of §4.3): either there is `U ⊋ W` with
`dim U² ≤ dim U + s`, `dim U² < d` and the same symmetry, or the equality case (eq:three-eq),
(eq:three-ge) holds.

Deviation: the paper works in `E = V/W` and `F = Y^{⊥_μ}/Y`; here everything is in `L^Γ`:
subspaces `W ≤ U ≤ V` replace subspaces of `E`, and `WU` replaces `D(U/W) = WU/Y`
(`m(U/W) = fval W U + y - w`). Lemma `three-la` is used in the form `rank_count`, with the left
kernels written out (`key`, `step2`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.GThree

open Module Castelnuovo.Q

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The hypotheses of §4 (Theorem `three-main`, (eq:three-hyp)), with the quartic relation `μ`. -/
structure Hyp (W : Submodule L (Γ → L)) (r s : ℕ) (μ : Γ → L) : Prop where
  one_mem : (1 : Γ → L) ∈ W
  finrank_W : finrank L W = r + 1
  two_le_r : 2 ≤ r
  hs : finrank L ↥(W ^ 3) = finrank L ↥(W ^ 2) + s
  h2 : 3 * r ≤ finrank L ↥(W ^ 2)
  hs2 : s + 1 ≤ 2 * r
  hd : 3 * s + 4 ≤ Fintype.card Γ
  hμ : μ ∈ perp (W ^ 4)
  hμ0 : ∀ p, μ p ≠ 0
  hfull : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.mapS W = W ∧ g.act μ = μ

/-- `V = (W³)^{⊥_μ} = μ⁻¹ Z`. -/
def V (W : Submodule L (Γ → L)) (μ : Γ → L) : Submodule L (Γ → L) := orth μ (W ^ 3)

/-- A smallest maximizer of `fval W` on `{U | W ≤ U ≤ V}` (the space `U` of the paper). -/
structure IsMinMax (W V U₀ : Submodule L (Γ → L)) : Prop where
  le : W ≤ U₀
  leV : U₀ ≤ V
  max : ∀ U, W ≤ U → U ≤ V → fval W U ≤ fval W U₀
  min : ∀ U, W ≤ U → U ≤ V → fval W U₀ ≤ fval W U → U₀ ≤ U

variable {W : Submodule L (Γ → L)} {μ : Γ → L}

theorem pow3 (x a : Γ → L) (hx : x ∈ W) (ha : a ∈ W ^ 2) : x * a ∈ W ^ 3 := by
  rw [pow_succ']; exact Submodule.mul_mem_mul hx ha

/-- Lemma `three-form`(a): `W ⊆ V`. -/
theorem W_le_V (hμ : μ ∈ perp (W ^ 4)) : W ≤ V W μ := by
  intro w hw t ht
  have h4 : w * t ∈ W ^ 4 := by rw [pow_succ']; exact Submodule.mul_mem_mul hw ht
  have := hμ _ h4
  simp only [tr, Pi.mul_apply, LinearMap.mulLeft_apply] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Lemma `three-form`(a): `WV ⊆ Y^{⊥_μ}`. -/
theorem WV_le : W * V W μ ≤ orth μ (W ^ 2) :=
  Submodule.mul_le.2 fun x hx v hv => mem_orth.2 fun a ha => by
    have : μ * (x * v) * a = μ * v * (x * a) := by ring
    rw [this]
    exact hv _ (pow3 x a hx ha)

/-- `⟨xw, WV⟩ = 0` for `x, w ∈ W`. -/
theorem tr_W2 {U₀ : Submodule L (Γ → L)} (hU : U₀ ≤ V W μ) {x w c : Γ → L} (hx : x ∈ W)
    (hw : w ∈ W) (hc : c ∈ W * U₀) : tr (μ * (x * w) * c) = 0 := by
  have hc' : c ∈ orth μ (W ^ 2) := WV_le ((Submodule.mul_le.2 fun a ha u hu =>
    Submodule.mul_mem_mul ha (hU hu)) hc)
  have h := mem_orth.1 hc' (x * w) (by rw [sq]; exact Submodule.mul_mem_mul hx hw)
  rw [← h]; congr 1; ring

section Key

variable {U₀ : Submodule L (Γ → L)} (hU : IsMinMax W (V W μ) U₀)
include hU

/-- **Lemma `three-la`(a) with strictness** (Steps 1 and 3): if `⟨e W, W U₀⟩ = 0` then
`⟨e U₀, W U₀⟩ = 0`. -/
theorem key (e : Γ → L) (he : ∀ w ∈ W, ∀ c ∈ W * U₀, tr (μ * (e * w) * c) = 0) :
    ∀ u ∈ U₀, ∀ c ∈ W * U₀, tr (μ * (e * u) * c) = 0 := by
  set K := U₀ ⊓ Kx μ e (W * U₀) with hK
  have hWK : W ≤ K := fun w hw => Submodule.mem_inf.2 ⟨hU.le hw, mem_Kx.2 (he w hw)⟩
  have hKV : K ≤ V W μ := inf_le_left.trans hU.leV
  have hb : ∀ a ∈ U₀, ∀ c ∈ W * K, β μ e a c = 0 := by
    intro a ha c hc
    have hle : W * K ≤ LinearMap.ker (β μ e a) := Submodule.mul_le.2 fun x hx k hk => by
      rw [LinearMap.mem_ker, β_apply]
      have : μ * (e * a) * (x * k) = μ * (e * k) * (x * a) := by ring
      rw [this]
      exact mem_Kx.1 (Submodule.mem_inf.1 hk).2 _ (Submodule.mul_mem_mul hx ha)
    exact hle hc
  have hc : finrank L U₀ + finrank L ↥(W * K) ≤ finrank L K + finrank L ↥(W * U₀) :=
    rank_count U₀ (W * U₀) (W * K)
      (Submodule.mul_le.2 fun x hx k hk => Submodule.mul_mem_mul hx (Submodule.mem_inf.1 hk).1)
      (β μ e) hb
  have hge : fval W U₀ ≤ fval W K := by simp only [fval]; omega
  have hle := hU.min K hWK hKV hge
  intro u hu
  exact mem_Kx.1 (Submodule.mem_inf.1 (hle hu)).2

/-- Step 1: `⟨W U₀, W U₀⟩ = 0`. -/
theorem step1 : ∀ x ∈ W, ∀ u ∈ U₀, ∀ c ∈ W * U₀, tr (μ * (x * u) * c) = 0 := fun x hx =>
  key hU x fun _ hw _ hc => tr_W2 hU.leV hx hw hc

/-- `P_S = {v ∈ V | ⟨x v, W U₀⟩ = 0 for x ∈ S}`. -/
noncomputable def Pset (S : Finset (Γ → L)) : Submodule L (Γ → L) :=
  V W μ ⊓ ⨅ x ∈ S, Kx μ x (W * U₀)

/-- `D_S = Y + ∑_{x ∈ S} x U₀`. -/
noncomputable def Dset (S : Finset (Γ → L)) : Submodule L (Γ → L) :=
  W ^ 2 ⊔ ⨆ x ∈ S, U₀.map (LinearMap.mulLeft L x)

omit hU in
theorem mem_Pset {S : Finset (Γ → L)} {v : Γ → L} :
    v ∈ Pset (W := W) (μ := μ) (U₀ := U₀) S ↔ v ∈ V W μ ∧ ∀ x ∈ S, v ∈ Kx μ x (W * U₀) := by
  simp [Pset, Submodule.mem_iInf]

theorem Dset_le (S : Finset (Γ → L)) (hS : ∀ x ∈ S, x ∈ W) :
    Dset (W := W) (U₀ := U₀) S ≤ W * U₀ := by
  refine sup_le ?_ (iSup₂_le fun x hx => ?_)
  · rw [sq]; exact Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (hU.le hb)
  · rintro _ ⟨u, hu, rfl⟩
    exact Submodule.mul_mem_mul (hS x hx) hu

/-- `⟨x v, D_S⟩ = 0` for `v ∈ P_S`, `x ∈ W`. -/
theorem perp_Dset (S : Finset (Γ → L)) {v : Γ → L}
    (hv : v ∈ Pset (W := W) (μ := μ) (U₀ := U₀) S) (x : Γ → L) (hx : x ∈ W) :
    ∀ c ∈ Dset (W := W) (U₀ := U₀) S, tr (μ * (x * v) * c) = 0 := by
  obtain ⟨hvV, hvK⟩ := mem_Pset.1 hv
  intro c hc
  have hle : Dset (W := W) (U₀ := U₀) S ≤ LinearMap.ker (β μ x v) := by
    refine sup_le (fun a ha => ?_) (iSup₂_le fun x' hx' => ?_)
    · rw [LinearMap.mem_ker, β_apply]
      have : μ * (x * v) * a = μ * v * (x * a) := by ring
      rw [this]; exact hvV _ (pow3 x a hx ha)
    · rintro _ ⟨u, hu, rfl⟩
      rw [LinearMap.mem_ker, β_apply, LinearMap.mulLeft_apply]
      have : μ * (x * v) * (x' * u) = μ * (x' * v) * (x * u) := by ring
      rw [this]
      exact mem_Kx.1 (hvK x' hx') _ (Submodule.mul_mem_mul hx hu)
  have := LinearMap.mem_ker.1 (hle hc)
  rwa [β_apply] at this

/-- **Step 2** (Lemma `three-la`(b)): `codim_V P_S ≤ dim D_S - y`. -/
theorem step2 (S : Finset (Γ → L)) (hS : ∀ x ∈ S, x ∈ W) :
    finrank L (V W μ) + finrank L ↥(W ^ 2) ≤
      finrank L (Pset (W := W) (μ := μ) (U₀ := U₀) S) +
        finrank L (Dset (W := W) (U₀ := U₀) S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : V W μ ≤ Pset (W := W) (μ := μ) (U₀ := U₀) ∅ :=
      le_inf le_rfl (le_iInf₂ fun x hx => absurd hx (Finset.notMem_empty x))
    have h2 : W ^ 2 ≤ Dset (W := W) (U₀ := U₀) ∅ := le_sup_left
    have := Submodule.finrank_mono h1
    have := Submodule.finrank_mono h2
    omega
  | insert j S hj ih =>
    have hS' : ∀ x ∈ S, x ∈ W := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hjW : j ∈ W := hS j (Finset.mem_insert_self j S)
    have ih := ih hS'
    have hP : Pset (W := W) (μ := μ) (U₀ := U₀) (insert j S) =
        Pset (W := W) (μ := μ) (U₀ := U₀) S ⊓ Kx μ j (W * U₀) := by
      ext v
      simp only [mem_Pset, Submodule.mem_inf, Finset.mem_insert, forall_eq_or_imp]
      tauto
    have hD : Dset (W := W) (U₀ := U₀) (insert j S) =
        U₀.map (LinearMap.mulLeft L j) ⊔ Dset (W := W) (U₀ := U₀) S := by
      simp only [Dset, Finset.iSup_insert]
      exact sup_left_comm _ _ _
    set D := Dset (W := W) (U₀ := U₀) S with hDdef
    set T' := U₀ ⊓ D.comap (LinearMap.mulLeft L j) with hT'
    have h1 := codim_comap U₀ D (LinearMap.mulLeft L j)
    rw [← hT'] at h1
    have hWT : W ≤ T' := fun w hw => Submodule.mem_inf.2 ⟨hU.le hw, by
      show j * w ∈ D
      exact (le_sup_left : W ^ 2 ≤ D) (by rw [sq]; exact Submodule.mul_mem_mul hjW hw)⟩
    have hTV : T' ≤ V W μ := inf_le_left.trans hU.leV
    have h2 := hU.max T' hWT hTV
    have h3 : finrank L (Pset (W := W) (μ := μ) (U₀ := U₀) S) + finrank L ↥(W * T') ≤
        finrank L ↥(Pset (W := W) (μ := μ) (U₀ := U₀) S ⊓ Kx μ j (W * U₀)) +
          finrank L ↥(W * U₀) := by
      refine rank_count _ (W * U₀) (W * T')
        (Submodule.mul_le.2 fun x hx t ht => Submodule.mul_mem_mul hx (Submodule.mem_inf.1 ht).1)
        (β μ j) fun v hv c hc => ?_
      have hle : W * T' ≤ LinearMap.ker (β μ j v) := Submodule.mul_le.2 fun x hx t ht => by
        rw [LinearMap.mem_ker, β_apply]
        have : μ * (j * v) * (x * t) = μ * (x * v) * (j * t) := by ring
        rw [this]
        exact perp_Dset hU S hv x hx _ (Submodule.mem_inf.1 ht).2
      exact hle hc
    rw [hP, hD]
    simp only [fval] at h2
    omega

end Key

/-- `Symm.inv` is an involution. -/
theorem symm_inv_inv (g : Symm L Γ) : g.inv.inv = g := by cases g; rfl

theorem act_mem_mul (g : Symm L Γ) {A A' B B' : Submodule L (Γ → L)}
    (hA : ∀ a ∈ A, g.act a ∈ A') (hB : ∀ b ∈ B, g.act b ∈ B') : ∀ x ∈ A * B, g.act x ∈ A' * B' := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun u hu u' hu' => ?_) (fun x y hx hy => ?_)
  · rw [Symm.act_mul]; exact Submodule.mul_mem_mul (hA u hu) (hB u' hu')
  · rw [Symm.act_add]; exact Submodule.add_mem _ hx hy

/-- **Invariance** of the smallest maximizer under symmetries fixing `W` and `μ`. -/
theorem invariant {U₀ : Submodule L (Γ → L)} (hU : IsMinMax W (V W μ) U₀) (g : Symm L Γ)
    (hgW : g.mapS W = W) (hgμ : g.act μ = μ) : g.mapS U₀ = U₀ := by
  have hW1 : ∀ w ∈ W, g.act w ∈ W := fun w hw => by rw [← hgW]; exact ⟨w, hw, rfl⟩
  have hW2 : ∀ w ∈ W, g.inv.act w ∈ W := fun w hw => by
    rw [← hgW] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    show g.inv.act (g.act w') ∈ W
    rw [g.inv_act_act]; exact hw'
  have hμ' : g.inv.act μ = μ := by conv_lhs => rw [← hgμ]
                                   exact g.inv_act_act μ
  have h3 : g.Stab (W ^ 3) := by rw [pow_succ]; exact g.stab_mul (g.stab_sq hW1) hW1
  have h3' : g.inv.Stab (W ^ 3) := by
    rw [pow_succ]; exact g.inv.stab_mul (g.inv.stab_sq hW2) hW2
  have hVg : ∀ f ∈ V W μ, g.act f ∈ V W μ := fun f hf => by
    show μ * g.act f ∈ perp (W ^ 3)
    rw [← hgμ, ← Symm.act_mul]
    exact g.stab_perp h3' _ hf
  have hVg' : ∀ f ∈ V W μ, g.inv.act f ∈ V W μ := fun f hf => by
    show μ * g.inv.act f ∈ perp (W ^ 3)
    rw [← hμ', ← Symm.act_mul]
    refine g.inv.stab_perp ?_ _ hf
    rw [symm_inv_inv]; exact h3
  set U' := g.mapS U₀ with hU'
  have hin : ∀ u ∈ U₀, g.act u ∈ U' := fun u hu => ⟨u, hu, rfl⟩
  have hout : ∀ x ∈ U', g.inv.act x ∈ U₀ := by
    rintro _ ⟨u, hu, rfl⟩
    show g.inv.act (g.act u) ∈ U₀
    rw [g.inv_act_act]; exact hu
  have hWU' : W ≤ U' := fun w hw => by
    have := hin _ (hU.le (hW2 w hw))
    rwa [g.act_inv_act] at this
  have hU'V : U' ≤ V W μ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hVg u (hU.leV hu)
  have hf1 := finrank_eq_of_act g hin hout
  have hf2 := finrank_eq_of_act g (act_mem_mul g hW1 hin) (act_mem_mul g.inv hW2 hout)
  have hle := hU.min U' hWU' hU'V (by simp only [fval]; rw [hf1, hf2])
  exact (Submodule.eq_of_le_of_finrank_eq hle hf1).symm

end Castelnuovo.GThree
