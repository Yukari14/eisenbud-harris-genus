import Castelnuovo.QSecCost1

/-!
# Theorem Q, §7.2: Lemma `s7-functional`, tensor-free

For `y, g : Γ → L` the functional `𝓕_y` of (28) on the cubic `x₁ x₂ x₃` is
`phi y g x₁ x₂ x₃ = ∑_Γ g x₁x₂x₃ + ∑_{i ∈ H} y(i) ∂̂_i(x₁x₂x₃)`, where `∂̂_i` is the derivative
along `ξ_i / ξ_i(a)` (the normalization `ξ_i(a) = 1` of the paper). For `x₂, x₃ ∈ W` it equals
`Psi y g x₁ (x₂ x₃)`, which is linear in the quadric `x₂ x₃` (this is how identities on `Γ` are
"differentiated", eq. (34)).

Main result: `exists_g` (Lemma `s7-functional`): under the hypotheses of Proposition `s7-cost`
every `y ∈ Y_Q` admits `g` with `g = y / a` off `H` such that `𝓕_y` kills `S W W`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace C7

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H)

/-- The functional `𝓕_y` (eq. (28)) on the cubic `x₁ x₂ x₃`. -/
noncomputable def phi (y g x1 x2 x3 : Γ → L) : L :=
  ∑ p, g p * x1 p * x2 p * x3 p +
    ∑ i ∈ H, y i * (X.xi i x1 * x2 i * x3 i + x1 i * X.xi i x2 * x3 i + x1 i * x2 i * X.xi i x3)

/-- `f ↦ 𝓕_y(x₁ f)` on quadrics `f`. -/
noncomputable def Psi (y g x1 : Γ → L) : (Γ → L) →ₗ[L] L :=
  dotMap (g * x1) + ∑ i ∈ H, y i • (X.xi i x1 • LinearMap.proj i + x1 i • X.Θ i)

theorem Psi_apply (y g x1 f : Γ → L) : X.Psi y g x1 f =
    ∑ p, g p * x1 p * f p + ∑ i ∈ H, y i * (X.xi i x1 * f i + x1 i * X.Θ i f) := by
  rw [Psi, LinearMap.add_apply, dotMap_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul,
    Pi.mul_apply]

theorem phi_eq_Psi (y g x1 : Γ → L) {x2 x3 : Γ → L} (hx2 : x2 ∈ S.W) (hx3 : x3 ∈ S.W) :
    X.phi y g x1 x2 x3 = X.Psi y g x1 (x2 * x3) := by
  rw [Psi_apply, phi]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => by simp only [Pi.mul_apply]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [X.Θ_mul i hx2 hx3]; simp only [Pi.mul_apply]; ring

theorem phi_comm12 (y g x1 x2 x3 : Γ → L) : X.phi y g x1 x2 x3 = X.phi y g x2 x1 x3 := by
  unfold phi
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_comm23 (y g x1 x2 x3 : Γ → L) : X.phi y g x1 x2 x3 = X.phi y g x1 x3 x2 := by
  unfold phi
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_add1 (y g x x' x2 x3 : Γ → L) :
    X.phi y g (x + x') x2 x3 = X.phi y g x x2 x3 + X.phi y g x' x2 x3 := by
  simp only [phi, Pi.add_apply, map_add]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_add2 (y g x1 x x' x3 : Γ → L) :
    X.phi y g x1 (x + x') x3 = X.phi y g x1 x x3 + X.phi y g x1 x' x3 := by
  simp only [phi, Pi.add_apply, map_add]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_add3 (y g x1 x2 x x' : Γ → L) :
    X.phi y g x1 x2 (x + x') = X.phi y g x1 x2 x + X.phi y g x1 x2 x' := by
  simp only [phi, Pi.add_apply, map_add]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_smul1 (y g : Γ → L) (c : L) (x x2 x3 : Γ → L) :
    X.phi y g (c • x) x2 x3 = c * X.phi y g x x2 x3 := by
  simp only [phi, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_smul2 (y g : Γ → L) (c : L) (x1 x x3 : Γ → L) :
    X.phi y g x1 (c • x) x3 = c * X.phi y g x1 x x3 := by
  simp only [phi, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_smul3 (y g : Γ → L) (c : L) (x1 x2 x : Γ → L) :
    X.phi y g x1 x2 (c • x) = c * X.phi y g x1 x2 x := by
  simp only [phi, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_add_yg (y y' g g' x1 x2 x3 : Γ → L) :
    X.phi (y + y') (g + g') x1 x2 x3 = X.phi y g x1 x2 x3 + X.phi y' g' x1 x2 x3 := by
  simp only [phi, Pi.add_apply]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_smul_yg (c : L) (y g x1 x2 x3 : Γ → L) :
    X.phi (c • y) (c • g) x1 x2 x3 = c * X.phi y g x1 x2 x3 := by
  simp only [phi, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring

theorem phi_zero_y (δ x1 x2 x3 : Γ → L) :
    X.phi 0 δ x1 x2 x3 = ∑ p, δ p * x1 p * x2 p * x3 p := by
  simp [phi]

/-! ### Cubics divisible by `a` (eq. (s7-a)) -/

theorem phi_a {y g : Γ → L} (hy : y ∈ S.Z) (hg : ∀ q ∉ H, g q * X.F.a q = y q)
    {x1 x : Γ → L} (hx1 : x1 ∈ S.W) (hx : x ∈ S.W) : X.phi y g x1 X.F.a x = 0 := by
  unfold phi
  have h1 : ∑ p, g p * x1 p * X.F.a p * x p = ∑ p ∈ Hᶜ, y p * x1 p * x p := by
    rw [← Frame.sum_compl_eq _ (fun q hq => by rw [X.F.a_van q hq]; ring)]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← hg q (Finset.mem_compl.1 hq)]; ring
  have h2 : ∑ i ∈ H, y i * (X.xi i x1 * X.F.a i * x i + x1 i * X.xi i X.F.a * x i +
      x1 i * X.F.a i * X.xi i x) = ∑ i ∈ H, y i * x1 i * x i :=
    Finset.sum_congr rfl fun i hi => by rw [X.F.a_van i hi, X.xi_a hi]; ring
  rw [h1, h2, Finset.sum_compl_add_sum, ← Frame.dot_Z hx1 hx hy]
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ### Mixed terms (eq. (s7-mixed)), Steps 1 and 2 -/

theorem phi_mixed {y g : Γ → L} (x : Γ → L) (hg : ∀ q ∉ H, g q * X.F.a q = y q) {l m : Γ}
    (hl : l ∈ H) (hm : m ∈ H) (hlm : l ≠ m) :
    X.phi y g (X.F.b l) (X.F.b m) x = X.F.pr (X.F.b m * x) (X.F.b l * y) +
      y m * x m * X.xi m (X.F.b l) + y l * x l * X.xi l (X.F.b m) := by
  unfold phi
  have h1 : ∑ p, g p * X.F.b l p * X.F.b m p * x p = X.F.pr (X.F.b m * x) (X.F.b l * y) := by
    rw [Frame.pr_apply, ← Frame.sum_compl_eq _ (fun q hq => by
      rw [X.F.b_eval l hl q hq, X.F.b_eval m hm q hq]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hlm
      · ring
      · ring
      · ring)]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_compl.1 hq
    have ha := X.F.a_ne q hq'
    simp only [Pi.mul_apply]; rw [← hg q hq']; field_simp
  have h2 : ∑ i ∈ H, y i * (X.xi i (X.F.b l) * X.F.b m i * x i +
      X.F.b l i * X.xi i (X.F.b m) * x i + X.F.b l i * X.F.b m i * X.xi i x) =
      ∑ i ∈ H, ((if i = m then y m * x m * X.xi m (X.F.b l) else 0) +
        (if i = l then y l * x l * X.xi l (X.F.b m) else 0)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [X.F.b_eval l hl i hi, X.F.b_eval m hm i hi]
    by_cases him : i = m
    · subst him
      have : ¬ i = l := fun h => hlm h.symm
      simp [this] <;> ring
    · by_cases hil : i = l
      · subst hil; simp [him] <;> ring
      · simp [him, hil]
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hm,
    if_pos hl]
  ring

/-- Step 1. -/
theorem phi_mixed_zero {y g : Γ → L} (hy : y ∈ S.Z) (hg : ∀ q ∉ H, g q * X.F.a q = y q)
    {l m : Γ} (hl : l ∈ H) (hm : m ∈ H) (hlm : l ≠ m) (hyl : y l = 0)
    (hcond : ∀ x ∈ X.F.Dh X.Sf H, X.F.pr x (X.F.b l * y) = 0) {x : Γ → L} (hx : x ∈ X.Sf) :
    X.phi y g (X.F.b l) (X.F.b m) x = 0 := by
  rw [X.phi_mixed x hg hl hm hlm, hyl, zero_mul, zero_mul, add_zero]
  obtain ⟨x0, hx0, -, hx0m, hbx0⟩ := X.K_nz l hl m hm hlm
  obtain ⟨x0', hx0', hab⟩ := X.F.mem_aW.1 hbx0
  have hv : x - x m • x0 ∈ X.Sf := X.Sf.sub_mem hx (X.Sf.smul_mem _ hx0)
  have hvm : (x - x m • x0) m = 0 := by simp [hx0m]
  have h1 : X.F.pr (X.F.b m * (x - x m • x0)) (X.F.b l * y) = 0 :=
    hcond _ (U8.gen_mem_Dh X.F hm hv hvm)
  have h2 : X.F.pr (X.F.b m * x0) (X.F.b l * y) = -(y m * X.xi m (X.F.b l)) := by
    have e1 : X.F.pr (X.F.b m * x0) (X.F.b l * y) = X.F.pr (X.F.a * x0') (X.F.b m * y) := by
      rw [hab, Frame.pr_apply, Frame.pr_apply]
      exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
    rw [e1, Frame.pr_a_mul]
    have e2 := Finset.sum_compl_add_sum H (fun q => x0' q * (X.F.b m * y) q)
    have e3 : ∑ q, x0' q * (X.F.b m * y) q = 0 := by
      rw [← Frame.dot_Z hx0' (X.F.b_mem m) hy]
      exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
    have e4 : ∑ q ∈ H, x0' q * (X.F.b m * y) q = x0' m * y m := by
      rw [Finset.sum_eq_single m (fun q hq hqm => by
        simp [X.F.b_other hm hq hqm]) (fun h => absurd hm h)]
      simp [X.F.b_self hm]
    have e5 : x0' m = X.xi m (X.F.b l) := by
      have := congrArg (X.Θ m) hab
      rw [X.Θ_mul m X.F.a_mem hx0', X.Θ_mul m (X.F.b_mem l) (X.Sf_le hx0), X.xi_a hm,
        X.F.a_van m hm, hx0m, X.F.b_other hl hm (Ne.symm hlm)] at this
      linear_combination this
    rw [e4, e5, e3] at e2
    linear_combination e2
  have e : X.F.b m * x = X.F.b m * (x - x m • x0) + x m • (X.F.b m * x0) := by
    funext q; simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, smul_eq_mul]
  ring

variable {Q : Finset Γ}

/-- The hypotheses of Proposition `s7-cost` on `Y_Q`, in the form used below. -/
structure CostHyp (X : Inp S H) (Q : Finset Γ) : Prop where
  sub : Q ⊆ H
  good : ∀ l ∈ H, ∀ y ∈ X.F.YI X.Sf Q ∅, y l = 0 →
    ∀ x ∈ X.F.Dh X.Sf H, X.F.pr x (X.F.b l * y) = 0
  split : ∀ l ∈ H, ∀ m ∈ H, l ∉ Q → m ∉ Q → l ≠ m → ∀ y ∈ X.F.YI X.Sf Q ∅,
    ∃ y1 ∈ X.F.YI X.Sf Q ∅, y1 l = 0 ∧ y1 m = y m

theorem YI_Z {y : Γ → L} (hy : y ∈ X.F.YI X.Sf Q ∅) : y ∈ S.Z :=
  (mem_van.1 (X.YI_le_van hy)).1

/-- Step 2: eq. (s7-mixed-zero). -/
theorem phi_mixed_Y (hC : X.CostHyp Q) {y g : Γ → L} (hy : y ∈ X.F.YI X.Sf Q ∅)
    (hg : ∀ q ∉ H, g q * X.F.a q = y q) {l m : Γ} (hl : l ∈ H) (hm : m ∈ H) (hlm : l ≠ m)
    {x : Γ → L} (hx : x ∈ X.Sf) : X.phi y g (X.F.b l) (X.F.b m) x = 0 := by
  have hvan : ∀ y' ∈ X.F.YI X.Sf Q ∅, ∀ q ∈ Q, y' q = 0 :=
    fun y' h q hq => (mem_van.1 (X.YI_le_van h)).2 q hq
  have c1 : ∀ y' g', y' ∈ X.F.YI X.Sf Q ∅ → (∀ q ∉ H, g' q * X.F.a q = y' q) → y' l = 0 →
      X.phi y' g' (X.F.b l) (X.F.b m) x = 0 := fun y' g' hy' hg' h0 =>
    X.phi_mixed_zero (X.YI_Z hy') hg' hl hm hlm h0 (hC.good l hl y' hy' h0) hx
  have c2 : ∀ y' g', y' ∈ X.F.YI X.Sf Q ∅ → (∀ q ∉ H, g' q * X.F.a q = y' q) → y' m = 0 →
      X.phi y' g' (X.F.b l) (X.F.b m) x = 0 := fun y' g' hy' hg' h0 => by
    rw [phi_comm12]
    exact X.phi_mixed_zero (X.YI_Z hy') hg' hm hl (Ne.symm hlm) h0 (hC.good m hm y' hy' h0) hx
  by_cases hlQ : l ∈ Q
  · exact c1 y g hy hg (hvan y hy l hlQ)
  by_cases hmQ : m ∈ Q
  · exact c2 y g hy hg (hvan y hy m hmQ)
  obtain ⟨y1, hy1, hy1l, hy1m⟩ := hC.split l hl m hm hlQ hmQ hlm y hy
  have e := X.phi_add_yg y1 (y - y1) (y1 / X.F.a) (g - y1 / X.F.a) (X.F.b l) (X.F.b m) x
  simp only [add_sub_cancel] at e
  rw [e, c1 y1 _ hy1 (fun q hq => by rw [Pi.div_apply]; exact div_mul_cancel₀ _ (X.F.a_ne q hq))
    hy1l, c2 (y - y1) _ (Submodule.sub_mem _ hy hy1) (fun q hq => by
      rw [Pi.sub_apply, Pi.sub_apply, sub_mul, hg q hq, Pi.div_apply,
        div_mul_cancel₀ _ (X.F.a_ne q hq)]) (by simp [hy1m]), add_zero]

/-- Step 3. -/
theorem phi_sq_zero (hC : X.CostHyp Q) {y g : Γ → L} (hy : y ∈ X.F.YI X.Sf Q ∅)
    (hg : ∀ q ∉ H, g q * X.F.a q = y q) {l : Γ} (hl : l ∈ H) {x : Γ → L} (hx : x ∈ X.Sf)
    (hxl : x l = 0) : X.phi y g (X.F.b l) (X.F.b l) x = 0 := by
  rw [X.phi_eq_Psi _ _ _ (X.F.b_mem l) (X.Sf_le hx)]
  have hle : U8.Dh X.F X.Sf (H.erase l) ≤ LinearMap.ker (X.Psi y g (X.F.b l)) := by
    refine U8.Dh_le_of X.F (fun w hw => ?_) (fun m hm v hv _ => ?_)
    · rw [LinearMap.mem_ker, ← X.phi_eq_Psi _ _ _ X.F.a_mem hw]
      exact X.phi_a (X.YI_Z hy) hg (X.F.b_mem l) hw
    · rw [LinearMap.mem_ker, ← X.phi_eq_Psi _ _ _ (X.F.b_mem m) (X.Sf_le hv)]
      exact X.phi_mixed_Y hC hy hg hl (Finset.mem_of_mem_erase hm)
        (Ne.symm (Finset.ne_of_mem_erase hm)) hv
  exact hle (X.mem_Dh_erase hl hx hxl)

/-- `𝓕_y` kills `S W W` once it kills the cubics `b_l b_m S`. -/
theorem phi_SWW {y g : Γ → L} (hy : y ∈ S.Z) (hg : ∀ q ∉ H, g q * X.F.a q = y q)
    (hbb : ∀ l ∈ H, ∀ m ∈ H, ∀ x ∈ X.Sf, X.phi y g (X.F.b l) (X.F.b m) x = 0)
    {s : Γ → L} (hs : s ∈ X.Sf) {w w' : Γ → L} (hw : w ∈ S.W) (hw' : w' ∈ S.W) :
    X.phi y g s w w' = 0 := by
  rw [X.phi_eq_Psi _ _ _ hw hw']
  have hsW := X.Sf_le hs
  have hA : ∀ v ∈ S.W, X.Psi y g s (X.F.a * v) = 0 := fun v hv => by
    rw [← X.phi_eq_Psi _ _ _ X.F.a_mem hv]; exact X.phi_a hy hg hsW hv
  have hB : ∀ l ∈ H, ∀ m ∈ H, X.Psi y g s (X.F.b l * X.F.b m) = 0 := fun l hl m hm => by
    rw [← X.phi_eq_Psi _ _ _ (X.F.b_mem l) (X.F.b_mem m), phi_comm12, phi_comm23]
    exact hbb l hl m hm s hs
  have hC : ∀ l ∈ H, ∀ v ∈ S.W, X.Psi y g s (X.F.b l * v) = 0 := fun l hl v hv => by
    obtain ⟨c, hc⟩ := X.F.decomp X.hs hv
    rw [hc, mul_add, Finset.mul_sum, map_add, map_sum, mul_smul_comm, map_smul,
      mul_comm (X.F.b l) X.F.a, hA _ (X.F.b_mem l), smul_zero, zero_add]
    exact Finset.sum_eq_zero fun m hm => by rw [mul_smul_comm, map_smul, hB l hl m hm, smul_zero]
  obtain ⟨c, hc⟩ := X.F.decomp X.hs hw
  rw [hc, add_mul, Finset.sum_mul, map_add, map_sum, smul_mul_assoc, map_smul, hA _ hw',
    smul_zero, zero_add]
  exact Finset.sum_eq_zero fun l hl => by rw [smul_mul_assoc, map_smul, hC l hl _ hw', smul_zero]

/-- **Lemma `s7-functional`** (Step 4 chooses `g` on `H`). -/
theorem exists_g (hC : X.CostHyp Q) {y : Γ → L} (hy : y ∈ X.F.YI X.Sf Q ∅) :
    ∃ g : Γ → L, (∀ q ∉ H, g q * X.F.a q = y q) ∧
      ∀ s ∈ X.Sf, ∀ w ∈ S.W, ∀ w' ∈ S.W, X.phi y g s w w' = 0 := by
  have hex : ∀ l : Γ, ∃ x, x ∈ X.Sf ∧ (l ∈ H → x l = 1) := fun l => by
    by_cases hl : l ∈ H
    · obtain ⟨x, hx, hxl⟩ := X.exists_Sf_one hl
      exact ⟨x, hx, fun _ => hxl⟩
    · exact ⟨0, X.Sf.zero_mem, fun h => absurd h hl⟩
  choose xs hxs using hex
  set g1 : Γ → L := y / X.F.a with hg1def
  have hg1 : ∀ q ∉ H, g1 q * X.F.a q = y q := fun q hq => by
    rw [hg1def, Pi.div_apply]; exact div_mul_cancel₀ _ (X.F.a_ne q hq)
  set δ : Γ → L := fun q => if q ∈ H then -X.phi y g1 (X.F.b q) (X.F.b q) (xs q) else 0
    with hδ
  refine ⟨g1 + δ, fun q hq => ?_, ?_⟩
  · rw [Pi.add_apply, hδ]; simp only [if_neg hq, add_zero]; exact hg1 q hq
  have hg : ∀ q ∉ H, (g1 + δ) q * X.F.a q = y q := fun q hq => by
    rw [Pi.add_apply, hδ]; simp only [if_neg hq, add_zero]; exact hg1 q hq
  have hphi : ∀ x1 x2 x3, X.phi y (g1 + δ) x1 x2 x3 =
      X.phi y g1 x1 x2 x3 + ∑ p, δ p * x1 p * x2 p * x3 p := fun x1 x2 x3 => by
    have := X.phi_add_yg y 0 g1 δ x1 x2 x3
    rw [add_zero] at this
    rw [this, X.phi_zero_y]
  have hsq : ∀ l ∈ H, ∀ x ∈ X.Sf, X.phi y (g1 + δ) (X.F.b l) (X.F.b l) x = 0 := by
    intro l hl x hx
    have hxl : x - x l • xs l ∈ X.Sf := X.Sf.sub_mem hx (X.Sf.smul_mem _ (hxs l).1)
    have h0 := X.phi_sq_zero hC hy hg hl hxl (by simp [(hxs l).2 hl])
    have e : X.phi y (g1 + δ) (X.F.b l) (X.F.b l) x =
        X.phi y (g1 + δ) (X.F.b l) (X.F.b l) (x - x l • xs l) +
          x l * X.phi y (g1 + δ) (X.F.b l) (X.F.b l) (xs l) := by
      rw [← phi_smul3, ← phi_add3, sub_add_cancel]
    have h1 : X.phi y (g1 + δ) (X.F.b l) (X.F.b l) (xs l) = 0 := by
      rw [hphi, Finset.sum_eq_single l (fun q _ hql => by
        by_cases hq : q ∈ H
        · rw [X.F.b_other hl hq hql]; ring
        · simp [hδ, hq]) (fun h => absurd (Finset.mem_univ l) h)]
      simp [hδ, hl, X.F.b_self hl, (hxs l).2 hl]
    rw [e, h0, h1]; ring
  have hbb : ∀ l ∈ H, ∀ m ∈ H, ∀ x ∈ X.Sf, X.phi y (g1 + δ) (X.F.b l) (X.F.b m) x = 0 := by
    intro l hl m hm x hx
    by_cases hlm : l = m
    · subst hlm; exact hsq l hl x hx
    · exact X.phi_mixed_Y hC hy hg hl hm hlm hx
  exact fun s hs w hw w' hw' => X.phi_SWW (X.YI_Z hy) hg hbb hs hw hw'

end Inp

end C7

end Castelnuovo.Q.Sec
