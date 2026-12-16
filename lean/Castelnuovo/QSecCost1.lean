import Castelnuovo.QSecU
import Castelnuovo.QSecMac

/-!
# Theorem Q, §7.1: basic facts for the lower bound (31)

Helper file for `QSecCost.lean`. Since `Sec7Input` lives in `QSecCost.lean`, its fields are
copied here into the structure `C7.Inp`.

* normalized tangent functionals `xi q` and the functions `ϑ_q` (copied from `QSecU1.lean`);
* invariance of `D_P` under the symmetries preserving `H` (with `P` moved);
* Lemma `s7-decomp` (a) in the form `b_l S(-l) ⊆ D_{H-l}` (monotonicity + symmetry);
* `S` is nonzero on `H`, and `dim SW ≥ dim Dh + r` (Lemma `s7-S`);
* invariance of `Y_I`, uniform columns of `Y_I` on `H - I` (Lemma `s7-monotone`);
* the rank `rH U` of the restriction `U|_H`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace C7

/-- The restriction `L^Γ → L^H`. -/
noncomputable def eH (H : Finset Γ) : (Γ → L) →ₗ[L] (↥H → L) :=
  LinearMap.pi fun q => LinearMap.proj (q : Γ)

theorem eH_apply (H : Finset Γ) (f : Γ → L) (q : ↥H) : eH H f q = f q := rfl

theorem inf_ker_eH (H : Finset Γ) (U : Submodule L (Γ → L)) :
    U ⊓ LinearMap.ker (eH H) = van U H := by
  ext y
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_van]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun q hq => by have := congrFun h' ⟨q, hq⟩; simpa [eH_apply] using this⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, funext fun q => by simpa [eH_apply] using h' q q.2⟩

/-- The rank of `U|_H`. -/
noncomputable def rH (H : Finset Γ) (U : Submodule L (Γ → L)) : ℕ := finrank L (U.map (eH H))

theorem rH_add (H : Finset Γ) (U : Submodule L (Γ → L)) :
    rH H U + finrank L (van U H) = finrank L U := by
  have := finrank_map_add_inf_ker (eH H) U
  rw [inf_ker_eH] at this
  exact this

theorem rH_mono (H : Finset Γ) {U U' : Submodule L (Γ → L)} (h : U ≤ U') : rH H U ≤ rH H U' :=
  Submodule.finrank_mono (Submodule.map_mono h)

variable {S : Setting L Γ} {H : Finset Γ}

/-- Copy of `Sec7Input`. -/
structure Inp (S : Setting L Γ) (H : Finset Γ) where
  hs : S.Standing
  hT : S.TangentMain
  F : Frame S H
  ξ : Γ → Module.Dual L S.W
  hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p
  hξa : ∀ q ∈ H, ξ q ⟨F.a, F.a_mem⟩ ≠ 0
  hm3 : 2 * S.h ≤ 3 * m3 S.W ξ + Fintype.card Γ
  Sf : Submodule L (Γ → L)
  Sf_le : Sf ≤ S.W
  a_mem : F.a ∈ Sf
  inv : ∀ g : Symm L Γ, g.mapS S.W = S.W → (∀ x, g.π x ∈ H ↔ x ∈ H) → g.mapS Sf = Sf
  K_nz : ∀ l ∈ H, ∀ m ∈ H, l ≠ m → ∃ x ∈ Sf, x l = 0 ∧ x m = 1 ∧ F.b l * x ∈ F.aW

namespace Inp

variable (X : Inp S H)

/-! ### Normalized tangent functionals and `ϑ_q` (copied from `QSecU1.lean`) -/

/-- `ν_q = ξ_q(a)`. -/
noncomputable def ν (q : Γ) : L := X.ξ q ⟨X.F.a, X.F.a_mem⟩

/-- `ξ_q / ξ_q(a)`, extended to `L^Γ`. -/
noncomputable def xi (q : Γ) : (Γ → L) →ₗ[L] L :=
  (LinearMap.exists_extend ((X.ν q)⁻¹ • X.ξ q)).choose

theorem xi_spec (q : Γ) {x : Γ → L} (hx : x ∈ S.W) :
    X.xi q x = (X.ν q)⁻¹ * X.ξ q ⟨x, hx⟩ := by
  have := congrArg (fun f => f ⟨x, hx⟩) (LinearMap.exists_extend ((X.ν q)⁻¹ • X.ξ q)).choose_spec
  simpa [xi] using this

theorem xi_a {q : Γ} (hq : q ∈ H) : X.xi q X.F.a = 1 := by
  rw [X.xi_spec q X.F.a_mem]
  exact inv_mul_cancel₀ (X.hξa q hq)

theorem th_exists (q : Γ) : ∃ ϑ : Γ → L, ∀ x y : S.W,
    ∑ p, ϑ p * (x : Γ → L) p * (y : Γ → L) p =
      ((X.ν q)⁻¹ • X.ξ q) x * (y : Γ → L) q + (x : Γ → L) q * ((X.ν q)⁻¹ • X.ξ q) y :=
  (tangent_iff S.W _ q).1 ((tangent S.W q).smul_mem _ (X.hξ q).1)

/-- `ϑ_q` (Lemma `s8-t`). -/
noncomputable def th (q : Γ) : Γ → L := (X.th_exists q).choose

/-- `Θ_q f = ∑_Γ ϑ_q f`. -/
noncomputable def Θ (q : Γ) : (Γ → L) →ₗ[L] L := dotMap (X.th q)

theorem Θ_apply (q : Γ) (f : Γ → L) : X.Θ q f = ∑ p, X.th q p * f p := rfl

/-- Eq. (34): identities on `Γ` between products of two linear forms may be differentiated. -/
theorem Θ_mul (q : Γ) {x y : Γ → L} (hx : x ∈ S.W) (hy : y ∈ S.W) :
    X.Θ q (x * y) = X.xi q x * y q + x q * X.xi q y := by
  have h := (X.th_exists q).choose_spec ⟨x, hx⟩ ⟨y, hy⟩
  rw [Θ_apply, X.xi_spec q hx, X.xi_spec q hy]
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun p _ => by simp [th, mul_assoc]

/-! ### `D_P` -/

theorem finrank_Dh_le : finrank L (X.F.Dh X.Sf H) ≤ S.r + 1 + S.γ := by
  have h1 : finrank L (X.F.Dh X.Sf H) ≤ finrank L X.F.E0 :=
    Submodule.finrank_mono (U8.Dh_le_E0 X.F X.Sf_le (subset_refl H))
  have h2 := X.F.finrank_E0
  unfold Setting.h at h2
  omega

theorem van_of_Dh {x : Γ → L} (hx : x ∈ X.F.Dh X.Sf H) {q : Γ} (hq : q ∈ H) : x q = 0 :=
  U8.van_of_Dh X.F X.Sf_le (subset_refl H) hx hq

theorem mem_W2_of_Dh {x : Γ → L} (hx : x ∈ X.F.Dh X.Sf H) : x ∈ S.W ^ 2 :=
  U8.mem_W2_of_Dh X.F X.Sf_le (subset_refl H) hx

/-- Invariance of `D_P`, with `P` moved by the symmetry. -/
theorem act_mem_Dh {g : Symm L Γ} (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H)
    {P Q : Finset Γ} (hP : P ⊆ H) (hPQ : ∀ l ∈ P, g.π l ∈ Q) {x : Γ → L}
    (hx : x ∈ X.F.Dh X.Sf P) : g.act x ∈ X.F.Dh X.Sf Q := by
  have hS := X.inv g hW hH
  obtain ⟨c, -, hc⟩ := X.F.act_a g hW hH X.hs
  suffices h : U8.Dh X.F X.Sf P ≤ (U8.Dh X.F X.Sf Q).comap g.actₛₗ from h hx
  refine U8.Dh_le_of X.F (fun w hw => ?_) (fun l hl v hv hvl => ?_)
  · show g.act (X.F.a * w) ∈ U8.Dh X.F X.Sf Q
    rw [act_mul, hc, smul_mul_assoc, ← mul_smul_comm]
    exact U8.aW_le_Dh X.F _ _ (X.F.mem_aW.2 ⟨_, S.W.smul_mem _ (Frame.act_mem_W g hW hw), rfl⟩)
  · show g.act (X.F.b l * v) ∈ U8.Dh X.F X.Sf Q
    obtain ⟨cl, hcl⟩ := X.F.act_b g hW hH X.hs (hP hl)
    have hgv : g.act v ∈ X.Sf := by rw [← hS]; exact act_mem_mapS g hv
    rw [act_mul, hcl, add_mul, smul_mul_assoc, ← mul_smul_comm]
    refine Submodule.add_mem _ (U8.gen_mem_Dh X.F (hPQ l hl) hgv (by rw [act_apply_π, hvl,
      map_zero])) (U8.aW_le_Dh X.F _ _ (X.F.mem_aW.2 ⟨_, S.W.smul_mem _
        (Frame.act_mem_W g hW (X.Sf_le hv)), rfl⟩))

theorem swap_hH {j l : Γ} (hj : j ∈ H) (hl : l ∈ H) (x : Γ) :
    Equiv.swap j l x ∈ H ↔ x ∈ H := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact ⟨fun _ => hj, fun _ => hl⟩
  · subst h2; exact ⟨fun _ => hl, fun _ => hj⟩
  · exact Iff.rfl

/-- **Lemma `s7-decomp` (a)**: `b_l S(-l) ⊆ D_{H-l}`. -/
theorem mem_Dh_erase {l : Γ} (hl : l ∈ H) {x : Γ → L} (hx : x ∈ X.Sf) (hxl : x l = 0) :
    X.F.b l * x ∈ X.F.Dh X.Sf (H.erase l) := by
  by_contra hcon
  have step : ∀ P ⊆ H, ∀ j ∈ H, j ∉ P →
      ∃ v ∈ X.Sf, v j = 0 ∧ X.F.b j * v ∉ X.F.Dh X.Sf P := by
    intro P hP j hj hjP
    by_contra hall
    push Not at hall
    apply hcon
    by_cases hjl : j = l
    · subst hjl
      exact U8.Dh_mono X.F le_rfl
        (fun m hm => Finset.mem_erase.2 ⟨by rintro rfl; exact hjP hm, hP hm⟩) (hall x hx hxl)
    · obtain ⟨g, hgW, hH, hon⟩ := S.exists_sym_pres H
        (S.card_add_two_le (by rw [X.F.card_H])) (Equiv.swap j l) (swap_hH hj hl)
      have hgj : g.π j = l := by rw [hon j hj, Equiv.swap_apply_left]
      have hSf := X.inv g hgW hH
      have hv : (Sec.inv g).act x ∈ X.Sf := by
        rw [← inv_mapS g hSf]; exact act_mem_mapS _ hx
      have hvj : (Sec.inv g).act x j = 0 := by
        rw [act_apply]
        simp [Sec.inv, hgj, hxl]
      have h2 := X.act_mem_Dh hgW hH hP (Q := H.erase l) (fun m hm => by
        rw [hon m (hP hm)]
        refine Finset.mem_erase.2 ⟨fun h => ?_, (swap_hH hj hl m).2 (hP hm)⟩
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact hjP (h ▸ hm)) (hall _ hv hvj)
      obtain ⟨c, hc⟩ := X.F.act_b g hgW hH X.hs hj
      rw [act_mul, hc, hgj, act_inv_act] at h2
      have h3 : c • (X.F.a * x) ∈ X.F.Dh X.Sf (H.erase l) :=
        U8.aW_le_Dh X.F _ _ (X.F.mem_aW.2 ⟨c • x, S.W.smul_mem _ (X.Sf_le hx), by
          rw [mul_smul_comm]⟩)
      have := Submodule.sub_mem _ h2 h3
      convert this using 1
      rw [add_mul, smul_mul_assoc]; abel
  have ind : ∀ P : Finset Γ, P ⊆ H → S.r + 1 + P.card ≤ finrank L (X.F.Dh X.Sf P) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      have : finrank L (X.F.Dh X.Sf ∅) = S.r + 1 := by
        rw [show X.F.Dh X.Sf ∅ = X.F.aW from U8.Dh_empty X.F X.Sf, X.F.finrank_aW X.hs]
      simp [this]
    | insert j P hjP ih =>
      intro hP
      have hP' := Finset.insert_subset_iff.1 hP
      obtain ⟨v, hv, hvj, hvn⟩ := step P hP'.2 j hP'.1 hjP
      have hle : X.F.Dh X.Sf P ≤ X.F.Dh X.Sf (insert j P) :=
        U8.Dh_mono X.F le_rfl (Finset.subset_insert _ _)
      have hlt : X.F.Dh X.Sf P < X.F.Dh X.Sf (insert j P) := lt_of_le_of_ne hle (fun h => hvn
        (h ▸ U8.gen_mem_Dh X.F (Finset.mem_insert_self j P) hv hvj))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [Finset.card_insert_of_notMem hjP]
      have := ih hP'.2
      omega
  have h1 := ind H le_rfl
  have h2 := X.finrank_Dh_le
  have h3 := X.F.card_H
  have h4 := S.hγ
  omega

/-! ### Lemma `s7-S` -/

theorem exists_Sf_one {l : Γ} (hl : l ∈ H) : ∃ x ∈ X.Sf, x l = 1 := by
  have h1 : 1 < H.card := by rw [X.F.card_H]; have := X.hs.three_le_r; omega
  obtain ⟨m, hm, hml⟩ := Finset.exists_mem_ne h1 l
  obtain ⟨x, hx, -, hxl, -⟩ := X.K_nz m hm l hl hml
  exact ⟨x, hx, hxl⟩

theorem Dh_le_SfW : X.F.Dh X.Sf H ≤ X.Sf * S.W :=
  U8.Dh_le_of X.F (fun w hw => Submodule.mul_mem_mul X.a_mem hw)
    (fun l _ v hv _ => by rw [mul_comm (X.F.b l)]; exact Submodule.mul_mem_mul hv (X.F.b_mem l))

theorem SfW_le : X.Sf * S.W ≤ S.W ^ 2 := by
  rw [pow_two]
  exact Submodule.mul_le.2 fun s hs w hw => Submodule.mul_mem_mul (X.Sf_le hs) hw

/-- `dim SW ≥ dim Dh + r`, i.e. `dim W²/SW ≤ e`. -/
theorem finrank_SfW : finrank L (X.F.Dh X.Sf H) + S.r ≤ finrank L ↥(X.Sf * S.W) := by
  have h1 := finrank_map_add_inf_ker (eH H) (X.Sf * S.W)
  have hex : ∀ l : Γ, ∃ x, x ∈ X.Sf ∧ (l ∈ H → x l = 1) := fun l => by
    by_cases hl : l ∈ H
    · obtain ⟨x, hx, hxl⟩ := X.exists_Sf_one hl
      exact ⟨x, hx, fun _ => hxl⟩
    · exact ⟨0, X.Sf.zero_mem, fun h => absurd h hl⟩
  choose xs hxs using hex
  have h2 : (X.Sf * S.W).map (eH H) = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have hmem : ∀ q : ↥H, X.F.b q * xs q ∈ X.Sf * S.W := fun q => by
      rw [mul_comm (X.F.b q)]; exact Submodule.mul_mem_mul (hxs q).1 (X.F.b_mem q)
    refine ⟨∑ q : ↥H, t q • (X.F.b q * xs q),
      Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hmem q), ?_⟩
    funext q
    rw [eH_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q (fun q' _ hq' => by
      rw [X.F.b_other q'.2 q.2 (fun h => hq' (Subtype.ext h).symm), zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ q) h)]
    rw [X.F.b_self q.2, (hxs q).2 q.2, mul_one, mul_one]
  have h3 : X.F.Dh X.Sf H ≤ X.Sf * S.W ⊓ LinearMap.ker (eH H) := by
    refine le_inf X.Dh_le_SfW (fun f hf => ?_)
    rw [LinearMap.mem_ker]
    funext q
    exact X.van_of_Dh hf q.2
  rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, X.F.card_H] at h1
  have := Submodule.finrank_mono h3
  omega

/-! ### Lemma `s7-monotone`: invariance and uniform columns of `Y_I` -/

/-- Transport of the pairing `pr`. -/
theorem pr_act {g : Symm L Γ} (hH : ∀ x, g.π x ∈ H ↔ x ∈ H) {c : L} (hc0 : c ≠ 0)
    (hc : g.act X.F.a = c • X.F.a) (x t : Γ → L) :
    X.F.pr (g.act x) (g.act t) = c * g.σ (X.F.pr x t) := by
  rw [Frame.pr_apply, Frame.pr_apply, ← sum_compl_act g hH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : g.σ (X.F.a (g.π.symm q)) = c * X.F.a q := by
    have := congrFun hc q
    rw [act_apply] at this
    rw [this]; rfl
  rw [act_apply, act_apply, act_apply, map_div₀, map_mul, hq, ← mul_div_assoc, mul_div_mul_left _ _ hc0]

theorem pr_a_Z {x : Γ → L} (hx : x ∈ X.F.Dh X.Sf H) {t : Γ → L} (ht : t ∈ S.Z) :
    X.F.pr x (X.F.a * t) = 0 := by
  rw [Frame.pr_comm, Frame.pr_a_mul, Frame.sum_compl_eq _ (fun q hq => by
    rw [X.van_of_Dh hx hq, mul_zero])]
  rw [← ht x (X.mem_W2_of_Dh hx)]

theorem act_mem_YI {g : Symm L Γ} (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H)
    {Q Q' : Finset Γ} (hQH : Q ⊆ H) (hQ : ∀ x, g.π x ∈ Q' ↔ x ∈ Q) {y : Γ → L}
    (hy : y ∈ X.F.YI X.Sf Q ∅) : g.act y ∈ X.F.YI X.Sf Q' ∅ := by
  obtain ⟨hy1, hy2⟩ := hy
  rw [mem_van] at hy1
  have hgy : g.act y ∈ S.Z := by rw [← Setting.mapS_Z S hW]; exact act_mem_mapS g hy1.1
  refine ⟨mem_van.2 ⟨hgy, fun q hq => ?_⟩, fun i hi x hx => ?_⟩
  · rw [Finset.union_empty] at hq
    have : g.π.symm q ∈ Q := (hQ _).1 (by simpa using hq)
    rw [act_apply, hy1.2 _ (by rw [Finset.union_empty]; exact this), map_zero]
  · have hi' : g.π.symm i ∈ Q := (hQ _).1 (by simpa using hi)
    have hWi : (Sec.inv g).mapS S.W = S.W := inv_mapS g hW
    have hx' : (Sec.inv g).act x ∈ X.F.Dh X.Sf H :=
      X.act_mem_Dh hWi (Frame.inv_hH g hH) (subset_refl H)
        (fun l hl => (Frame.inv_hH g hH l).2 hl) hx
    obtain ⟨ca, hca0, hca⟩ := X.F.act_a g hW hH X.hs
    obtain ⟨c, hc⟩ := X.F.act_b g hW hH X.hs (hQH hi')
    rw [Equiv.apply_symm_apply] at hc
    have e : X.F.b i * g.act y = g.act (X.F.b (g.π.symm i) * y) - c • (X.F.a * g.act y) := by
      rw [act_mul, hc]; rw [add_mul, smul_mul_assoc]; abel
    rw [e, map_sub, map_smul, X.pr_a_Z hx hgy, smul_zero, sub_zero]
    have := X.pr_act hH hca0 hca ((Sec.inv g).act x) (X.F.b (g.π.symm i) * y)
    rw [act_inv_act] at this
    rw [this, hy2 _ hi' _ hx', map_zero, mul_zero]

theorem finrank_YI_le {g : Symm L Γ} (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H)
    {Q Q' : Finset Γ} (hQH : Q ⊆ H) (hQ : ∀ x, g.π x ∈ Q' ↔ x ∈ Q) :
    finrank L (X.F.YI X.Sf Q ∅) ≤ finrank L (X.F.YI X.Sf Q' ∅) := by
  have hle : g.mapS (X.F.YI X.Sf Q ∅) ≤ X.F.YI X.Sf Q' ∅ := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 hy
    exact X.act_mem_YI hW hH hQH hQ hu
  rw [← finrank_mapS g]
  exact Submodule.finrank_mono hle

theorem YI_le_van {Q : Finset Γ} : X.F.YI X.Sf Q ∅ ≤ van S.Z Q := fun y hy => by
  have := hy.1; rwa [Finset.union_empty] at this

theorem YI_anti {Q Q' : Finset Γ} (h : Q ⊆ Q') : X.F.YI X.Sf Q' ∅ ≤ X.F.YI X.Sf Q ∅ :=
  fun y hy => ⟨van_anti S.Z (Finset.union_subset_union h subset_rfl) hy.1,
    fun i hi x hx => hy.2 i (h hi) x hx⟩

theorem van_YI_eq {Q : Finset Γ} (hQ : Q ⊆ H) :
    van (X.F.YI X.Sf Q ∅) (H \ Q) = van (X.F.YI X.Sf Q ∅) H := by
  apply le_antisymm
  · intro y hy
    rw [mem_van] at hy ⊢
    refine ⟨hy.1, fun q hq => ?_⟩
    by_cases hqQ : q ∈ Q
    · exact (mem_van.1 (X.YI_le_van hy.1)).2 q hqQ
    · exact hy.2 q (Finset.mem_sdiff.2 ⟨hq, hqQ⟩)
  · exact van_anti _ Finset.sdiff_subset

/-- Uniform columns of `Y_Q` on `H - Q`. -/
theorem YI_uniform {Q : Finset Γ} (hQ : Q ⊆ H) {R : Finset Γ} (hR : R ⊆ H \ Q) :
    finrank L (X.F.YI X.Sf Q ∅) = finrank L (van (X.F.YI X.Sf Q ∅) R) +
      min R.card (rH H (X.F.YI X.Sf Q ∅)) := by
  have hrk : rH H (X.F.YI X.Sf Q ∅) =
      finrank L (X.F.YI X.Sf Q ∅) - finrank L (van (X.F.YI X.Sf Q ∅) (H \ Q)) := by
    have := rH_add H (X.F.YI X.Sf Q ∅)
    rw [X.van_YI_eq hQ]; omega
  rw [hrk]
  refine uniform_of_perm' _ (H \ Q) H Finset.sdiff_subset
    (S.card_add_two_le (by rw [X.F.card_H])) (fun π hπA hπH hπX hfix R _ => ?_) hR
  obtain ⟨g, hgπ, hgW⟩ := S.full' π hπA
  have hH : ∀ x, g.π x ∈ H ↔ x ∈ H := fun x => by rw [hgπ]; exact hπH x
  have hQ' : ∀ x, g.π x ∈ Q ↔ x ∈ Q := fun x => by
    rw [hgπ]
    by_cases hx : x ∈ Q
    · rw [hfix x (hQ hx) (fun h => (Finset.mem_sdiff.1 h).2 hx)]
    · refine iff_of_false (fun h => ?_) hx
      by_cases hxH : x ∈ H
      · exact (Finset.mem_sdiff.1 ((hπX x).2 (Finset.mem_sdiff.2 ⟨hxH, hx⟩))).2 h
      · exact hxH ((hπH x).1 (hQ h))
  have hle : g.mapS (X.F.YI X.Sf Q ∅) ≤ X.F.YI X.Sf Q ∅ := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 hy
    exact X.act_mem_YI hgW hH hQ hQ' hu
  have heq : g.mapS (X.F.YI X.Sf Q ∅) = X.F.YI X.Sf Q ∅ :=
    Submodule.eq_of_le_of_finrank_eq hle (finrank_mapS g _)
  have := mapS_van g (X.F.YI X.Sf Q ∅) R
  rw [heq, hgπ] at this
  rw [← this, finrank_mapS]

end Inp

end C7

end Castelnuovo.Q.Sec
