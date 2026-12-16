import Castelnuovo.QTanSixteen

/-!
# Theorem Q, §4.2: the convexity argument

Source: `sec4.tex`, §4.2, Lemma `s4-gk` (eq:18), Lemma `s4-19` (eq:19), Corollary `s4-20` (eq:20).

We work with `P_T = W(-T) W` and `g(T) = h - |T| - dim P_T`; this is the paper's `g_k`.
Instead of the spaces `Q_T` of quadrics we record the containment

  `P_{T+j} ∩ P_{T+l} ⊆ P_{T+j+l} + L b_j b_l`,

which is what the proof of Lemma `s4-19` shows to be equivalent to
`Q_T = Q_{T+j} + Q_{T+l}`. The corollary says that if it fails then `r - |T| ≤ β_o`, i.e.
`γ - δ_B ≥ r - k`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Two finite sets of the same size are exchanged by a permutation. -/
theorem exists_perm_of_card' {T T' : Finset Γ} (h : T.card = T'.card) :
    ∃ π : Equiv.Perm Γ, ∀ x, x ∈ T ↔ π x ∈ T' := by
  classical
  have e : {x // x ∈ T} ≃ {x // x ∈ T'} := Fintype.equivOfCardEq (by simp [h])
  have f : {x // ¬ x ∈ T} ≃ {x // ¬ x ∈ T'} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h])
  refine ⟨Equiv.subtypeCongr e f, fun x => ?_⟩
  by_cases hx : x ∈ T
  · have : Equiv.subtypeCongr e f x = e ⟨x, hx⟩ := by simp [Equiv.subtypeCongr, hx]
    rw [this]; exact ⟨fun _ => (e _).2, fun _ => hx⟩
  · have : Equiv.subtypeCongr e f x = f ⟨x, hx⟩ := by simp [Equiv.subtypeCongr, hx]
    rw [this]; exact ⟨fun h => absurd h hx, fun h => absurd h (f _).2⟩

/-- Two finite sets of the same size are exchanged by an even permutation (`d ≥ 3`). -/
theorem exists_perm_of_card {T T' : Finset Γ} (h : T.card = T'.card)
    (hd : 3 ≤ Fintype.card Γ) :
    ∃ π : Equiv.Perm Γ, π ∈ alternatingGroup Γ ∧ ∀ x, x ∈ T ↔ π x ∈ T' := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card' h
  obtain ⟨c, -, hcT, hA⟩ := exists_even_inside Finset.univ T (Finset.subset_univ T)
    (by rw [Finset.card_univ]; exact hd) π
  refine ⟨π * c, hA, fun x => ?_⟩
  rw [Equiv.Perm.mul_apply, ← hπ, hcT]

/-- A general dimension count for the image of a subspace. -/
theorem finrank_map_add_inf {V V' : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup V'] [Module L V'] (X : Submodule L V) (f : V →ₗ[L] V') :
    finrank L (X.map f) + finrank L ↥(X ⊓ LinearMap.ker f) = finrank L X := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict X)
  rw [LinearMap.range_domRestrict] at h
  have hk : (LinearMap.ker (f.domRestrict X)).map X.subtype = X ⊓ LinearMap.ker f := by
    ext x; simp [LinearMap.mem_ker]; exact and_comm
  rw [← Submodule.finrank_map_subtype_eq X (LinearMap.ker (f.domRestrict X)), hk] at h
  exact h

/-- The numerical part of Corollary `s4-20`. -/
theorem convex_num (g : ℕ → ℕ) {k r : ℕ} (hkr : k + 2 ≤ r)
    (mono : ∀ m, k ≤ m → m < r → g m ≤ g (m + 1))
    (conv : ∀ m, k ≤ m → m + 1 + 1 ≤ r → 0 < g (m + 1 + 1) →
      2 * g (m + 1) + 1 ≤ g m + g (m + 1 + 1))
    (strict : 2 * g (k + 1) + 2 ≤ g k + g (k + 1 + 1)) (hpos : 0 < g (k + 1 + 1)) :
    g (r - 1) + (r - k) ≤ g r := by
  have mono' : ∀ a b, k ≤ a → a ≤ b → b ≤ r → g a ≤ g b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hn ih => intro hb; exact (ih (by omega)).trans (mono n (by omega) (by omega))
  have key : ∀ m, k + 1 ≤ m → m + 1 ≤ r →
      (g (k + 1) : ℤ) - g k + 1 + m - k ≤ (g (m + 1) : ℤ) - g m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; push_cast; omega
    | succ m hm ih =>
      intro hr
      have h1 := ih (by omega)
      have hp : 0 < g (m + 1 + 1) := lt_of_lt_of_le hpos (mono' _ _ (by omega) (by omega) hr)
      have h2 := conv m (by omega) hr hp
      push_cast at h1 ⊢
      omega
  have h1 := key (r - 1) (by omega) (by omega)
  have h2 := mono k le_rfl (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h1
  have e : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
  rw [e] at h1
  omega

namespace Setting

variable (S : Setting L Γ)

/-- `P_T = W(-T) W`. -/
def PP (T : Finset Γ) : Submodule L (Γ → L) := van S.W T * S.W

theorem act_van_of {g : Symm L Γ} (hg : S.Good g) {T T' : Finset Γ}
    (hπ : ∀ x, x ∈ T ↔ g.π x ∈ T') {u : Γ → L} (hu : u ∈ van S.W T) :
    g.act u ∈ van S.W T' := by
  refine mem_van.2 ⟨hg.1 _ (mem_van.1 hu).1, fun q hq => ?_⟩
  have e : g.π (g.π.symm q) = q := g.π.apply_symm_apply q
  rw [← e, Symm.act_apply_π, (mem_van.1 hu).2 _ ((hπ _).2 (by rw [e]; exact hq)), map_zero]

theorem act_PP_of {g : Symm L Γ} (hg : S.Good g) {T T' : Finset Γ}
    (hπ : ∀ x, x ∈ T ↔ g.π x ∈ T') {u : Γ → L} (hu : u ∈ S.PP T) : g.act u ∈ S.PP T' := by
  refine Submodule.mul_induction_on hu (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [Symm.act_mul]; exact Submodule.mul_mem_mul (S.act_van_of hg hπ hx) (hg.1 _ hy)
  · rw [Symm.act_add]; exact Submodule.add_mem _ hx hy

/-- `dim P_T` depends only on `|T|` (the paper: "these numbers depend only on `k`"). -/
theorem finrank_PP_card {T T' : Finset Γ} (h : T.card = T'.card) :
    finrank L (S.PP T) = finrank L (S.PP T') := by
  obtain ⟨π, hπA, hπ⟩ := exists_perm_of_card h (by have := S.five_le_card; omega)
  obtain ⟨g, hgπ, hg⟩ := S.exists_good π hπA
  have h1 : ∀ x, x ∈ T ↔ g.π x ∈ T' := by rw [hgπ]; exact hπ
  have h2 : ∀ x, x ∈ T' ↔ g.inv.π x ∈ T := fun x => by
    show x ∈ T' ↔ g.π.symm x ∈ T
    rw [h1 (g.π.symm x), Equiv.apply_symm_apply]
  exact finrank_eq_of_act g (fun u hu => S.act_PP_of hg h1 hu)
    (fun u hu => S.act_PP_of hg.inv h2 hu)

theorem PP_le (T : Finset Γ) : S.PP T ≤ van (S.W ^ 2) T := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun u hu w hw => ?_)
    (fun x y hx hy => Submodule.add_mem _ hx hy)
  refine mem_van.2 ⟨S.mul_mem_W2 (mem_van.1 hu).1 hw, fun q hq => ?_⟩
  rw [Pi.mul_apply, (mem_van.1 hu).2 q hq, zero_mul]

theorem finrank_PP_le (T : Finset Γ) : finrank L (S.PP T) ≤ S.h - T.card :=
  (Submodule.finrank_mono (S.PP_le T)).trans (S.finrank_van_W2 T).le

theorem PP_mono {T T' : Finset Γ} (h : T ⊆ T') : S.PP T' ≤ S.PP T :=
  Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul (van_anti _ h hu) hw

end Setting

namespace Frame

variable (F : Frame L Γ)

theorem a_mem_van {T : Finset Γ} (hT : T ⊆ F.H) : F.a ∈ van F.S.W T :=
  mem_van.2 ⟨F.a_W, fun q hq => F.a_H (hT hq)⟩

theorem b_mem_van {T : Finset Γ} (hT : T ⊆ F.H) {j : Γ} (hj : j ∈ F.H) (hjT : j ∉ T) :
    F.b j ∈ van F.S.W T :=
  mem_van.2 ⟨F.b_W j, fun q hq => F.b_ne hj (hT hq) (fun e => hjT (e ▸ hq))⟩

/-- (b) of the plan: `dim P_{T+j} < dim P_T`, witnessed by `b_j²`. -/
theorem PP_insert_lt {T : Finset Γ} (hT : T ⊆ F.H) {j : Γ} (hj : j ∈ F.H) (hjT : j ∉ T) :
    finrank L (F.S.PP (insert j T)) + 1 ≤ finrank L (F.S.PP T) := by
  have hle : F.S.PP (insert j T) ≤ F.S.PP T := F.S.PP_mono (Finset.subset_insert j T)
  have hmem : F.b j * F.b j ∈ F.S.PP T :=
    Submodule.mul_mem_mul (F.b_mem_van hT hj hjT) (F.b_W j)
  have hnot : F.b j * F.b j ∉ F.S.PP (insert j T) := fun h => by
    have := (mem_van.1 (F.S.PP_le _ h)).2 j (Finset.mem_insert_self j T)
    rw [Pi.mul_apply, F.b_self hj, one_mul] at this
    exact one_ne_zero this
  have hlt : F.S.PP (insert j T) < F.S.PP T :=
    lt_of_le_of_ne hle (fun e => hnot (by rw [e]; exact hmem))
  exact Submodule.finrank_lt_finrank_of_lt hlt

theorem van_inf_insert (U : Submodule L (Γ → L)) (T : Finset Γ) (j l : Γ) :
    van U (insert j T) ⊓ van U (insert l T) = van U (insert j (insert l T)) := by
  ext x
  simp only [Submodule.mem_inf, mem_van, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hx, h1⟩, -, h2⟩
    refine ⟨hx, fun q hq => ?_⟩
    rcases hq with rfl | rfl | hq
    · exact h1 _ (Or.inl rfl)
    · exact h2 _ (Or.inl rfl)
    · exact h1 _ (Or.inr hq)
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun q hq => h q (by tauto)⟩, hx, fun q hq => h q (by tauto)⟩

theorem card_ins2 {T : Finset Γ} {j l : Γ} (hjT : j ∉ T) (hlT : l ∉ T) (hjl : j ≠ l) :
    (insert j (insert l T)).card = T.card + 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hjl, hjT]), Finset.card_insert_of_notMem hlT]

theorem card_le_r {T : Finset Γ} (hT : T ⊆ F.H) : T.card ≤ F.S.r := by
  rw [← F.card_H]; exact Finset.card_le_card hT

/-- `W(-T) = W(-T-j) + W(-T-l)`. -/
theorem van_sup {T : Finset Γ} {j l : Γ} (hjlT : insert j (insert l T) ⊆ F.H)
    (hjT : j ∉ T) (hlT : l ∉ T) (hjl : j ≠ l) :
    van F.S.W (insert j T) ⊔ van F.S.W (insert l T) = van F.S.W T := by
  have hle : van F.S.W (insert j T) ⊔ van F.S.W (insert l T) ≤ van F.S.W T :=
    sup_le (van_anti _ (Finset.subset_insert _ _)) (van_anti _ (Finset.subset_insert _ _))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (van F.S.W (insert j T))
    (van F.S.W (insert l T))
  rw [van_inf_insert, F.S.finrank_van_W, F.S.finrank_van_W, F.S.finrank_van_W,
    card_ins2 hjT hlT hjl, Finset.card_insert_of_notMem hjT,
    Finset.card_insert_of_notMem hlT] at h1
  have h2 := F.card_le_r hjlT
  rw [card_ins2 hjT hlT hjl] at h2
  rw [F.S.finrank_van_W]
  omega

theorem PP_sup {T : Finset Γ} {j l : Γ} (hjlT : insert j (insert l T) ⊆ F.H)
    (hjT : j ∉ T) (hlT : l ∉ T) (hjl : j ≠ l) :
    F.S.PP (insert j T) ⊔ F.S.PP (insert l T) = F.S.PP T := by
  unfold Setting.PP
  rw [← Submodule.sup_mul, F.van_sup hjlT hjT hlT hjl]

theorem swap_mem_iff {T : Finset Γ} {x y : Γ} (hx : x ∈ T) (hy : y ∈ T) (q : Γ) :
    q ∈ T ↔ Equiv.swap x y q ∈ T := by
  by_cases hqx : q = x
  · subst hqx; simp [hx, hy]
  by_cases hqy : q = y
  · subst hqy; simp [hx, hy]
  · rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]

/-- The products `b_j b_l` are permuted by the stabilizer (Lemma `s1-stab`(b)). -/
theorem bb_swap {T : Finset Γ} (hT : T ⊆ F.H) {x y : Γ} (hx : x ∈ T) (hy : y ∈ T) {j l : Γ}
    (hj : j ∈ F.H) (hl : l ∈ F.H) (h : F.b j * F.b l ∈ F.S.PP T) :
    F.b (Equiv.swap x y j) * F.b (Equiv.swap x y l) ∈ F.S.PP T := by
  obtain ⟨g, hg, hH, hon⟩ := F.exists_good_onH _ (F.presH_swap (hT hx) (hT hy))
  have hπ : ∀ q, q ∈ T ↔ g.π q ∈ T := fun q => by
    by_cases hq : q ∈ F.H
    · rw [hon q hq]; exact swap_mem_iff hx hy q
    · exact ⟨fun h => absurd (hT h) hq, fun h => absurd ((hH q).2 (hT h)) hq⟩
  have h1 := F.S.act_PP_of hg hπ h
  obtain ⟨t, ht⟩ := F.act_b hg hH hj
  obtain ⟨t', ht'⟩ := F.act_b hg hH hl
  rw [Symm.act_mul, ht, ht', hon j hj, hon l hl] at h1
  have e : F.b (Equiv.swap x y j) * F.b (Equiv.swap x y l) =
      (F.b (Equiv.swap x y j) + t • F.a) * (F.b (Equiv.swap x y l) + t' • F.a) -
        F.a * (t • F.b (Equiv.swap x y l) + t' • F.b (Equiv.swap x y j) + (t * t') • F.a) := by
    ext q
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine Submodule.sub_mem _ h1 (Submodule.mul_mem_mul (F.a_mem_van hT) ?_)
  exact F.S.W.add_mem (F.S.W.add_mem (F.S.W.smul_mem _ (F.b_W _)) (F.S.W.smul_mem _ (F.b_W _)))
    (F.S.W.smul_mem _ F.a_W)

theorem bb_all {T : Finset Γ} (hT : T ⊆ F.H) {j l : Γ} (hj : j ∈ T) (hl : l ∈ T) (hjl : j ≠ l)
    (h : F.b j * F.b l ∈ F.S.PP T) {x y : Γ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    F.b x * F.b y ∈ F.S.PP T := by
  have h1 := F.bb_swap hT hj hx (hT hj) (hT hl) h
  rw [Equiv.swap_apply_left] at h1
  have hl1T : Equiv.swap j x l ∈ T := (swap_mem_iff hj hx l).1 hl
  have hl1x : Equiv.swap j x l ≠ x := by
    intro e
    apply hjl
    have : Equiv.swap j x l = Equiv.swap j x j := by rw [Equiv.swap_apply_left]; exact e
    exact (Equiv.injective _ this).symm
  have h2 := F.bb_swap hT hl1T hy (hT hx) (hT hl1T) h1
  rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hl1x) hxy] at h2

/-- (d) of the plan: if all products `b_x b_y` (`x ≠ y` in `T`) lie in `P_T`, then
`P_T = W²(-T)`, i.e. `g(T) = 0`. -/
theorem vanW2_le_PP {T : Finset Γ} (hT : T ⊆ F.H)
    (hall : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → F.b x * F.b y ∈ F.S.PP T) :
    van (F.S.W ^ 2) T ≤ F.S.PP T := by
  set φ : (Γ → L) →ₗ[L] (Γ → L) :=
    ∑ l ∈ T, (LinearMap.proj l : (Γ → L) →ₗ[L] L).smulRight (F.b l * F.b l) with hφ
  have φ_apply : ∀ c : Γ → L, φ c = ∑ l ∈ T, c l • (F.b l * F.b l) := fun c => by
    rw [hφ, LinearMap.sum_apply]; rfl
  have hsq : ∀ l ∈ T, F.b l * F.b l ∈ F.S.PP T ⊔ LinearMap.range φ := fun l hl => by
    refine Submodule.mem_sup_right ⟨Pi.single l 1, ?_⟩
    rw [φ_apply, Finset.sum_eq_single l (fun l' _ hne => by
      rw [Pi.single_eq_of_ne hne, zero_smul]) (fun h => absurd hl h), Pi.single_eq_same, one_smul]
  have hPP : ∀ x ∈ F.S.PP T, x ∈ F.S.PP T ⊔ LinearMap.range φ :=
    fun x hx => Submodule.mem_sup_left hx
  have key1 : ∀ l ∈ F.H, ∀ w ∈ F.S.W, F.b l * w ∈ F.S.PP T ⊔ LinearMap.range φ := by
    intro l hl w hw
    by_cases hlT : l ∈ T
    · rw [F.expand hw, mul_add, Finset.mul_sum]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun m hm => ?_)
      · rw [mul_smul_comm, mul_comm]
        exact Submodule.smul_mem _ _ (hPP _ (Submodule.mul_mem_mul (F.a_mem_van hT) (F.b_W l)))
      · rw [mul_smul_comm]
        refine Submodule.smul_mem _ _ ?_
        by_cases hmT : m ∈ T
        · by_cases hml : m = l
          · subst hml; exact hsq m hlT
          · exact hPP _ (hall l hlT m hmT (Ne.symm hml))
        · rw [mul_comm]
          exact hPP _ (Submodule.mul_mem_mul (F.b_mem_van hT hm hmT) (F.b_W l))
    · exact hPP _ (Submodule.mul_mem_mul (F.b_mem_van hT hl hlT) hw)
  have key2 : F.S.W ^ 2 ≤ F.S.PP T ⊔ LinearMap.range φ := by
    rw [sq]
    refine Submodule.mul_le.2 fun w hw w' hw' => ?_
    rw [F.expand hw, add_mul, Finset.sum_mul]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun l hl => ?_)
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (hPP _ (Submodule.mul_mem_mul (F.a_mem_van hT) hw'))
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (key1 l hl w' hw')
  intro f hf
  obtain ⟨π, hπ, d, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (key2 (mem_van.1 hf).1)
  have hc : ∀ m ∈ T, c m = 0 := by
    intro m hm
    have h1 := (mem_van.1 hf).2 m hm
    have h2 := (mem_van.1 (F.S.PP_le T hπ)).2 m hm
    rw [Pi.add_apply, h2, zero_add, φ_apply, Finset.sum_apply,
      Finset.sum_eq_single m (fun l hl hne => by
        rw [Pi.smul_apply, Pi.mul_apply, F.b_ne (hT hl) (hT hm) (Ne.symm hne), zero_mul,
          smul_zero])
        (fun h => absurd hm h),
      Pi.smul_apply, Pi.mul_apply, F.b_self (hT hm), mul_one, smul_eq_mul, mul_one] at h1
    exact h1
  have hφ0 : φ c = 0 := by
    rw [φ_apply]
    exact Finset.sum_eq_zero fun l hl => by rw [hc l hl, zero_smul]
  rw [hφ0, add_zero]
  exact hπ

theorem PP_eq_vanW2 {T : Finset Γ} (hT : T ⊆ F.H)
    (hall : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → F.b x * F.b y ∈ F.S.PP T) :
    finrank L (F.S.PP T) = F.S.h - T.card :=
  le_antisymm (F.S.finrank_PP_le T)
    ((F.S.finrank_van_W2 T).symm.le.trans (Submodule.finrank_mono (F.vanW2_le_PP hT hall)))

/-- (e): `P_H = aW`, so `g(H) = γ`. -/
theorem PP_H : F.S.PP F.H = F.aW := by
  apply le_antisymm
  · refine Submodule.mul_le.2 fun u hu w hw => ?_
    obtain ⟨c, rfl⟩ := F.vanH_eq hu
    rw [F.mem_aW]
    exact ⟨c • w, F.S.W.smul_mem c hw, by rw [mul_smul_comm, smul_mul_assoc]⟩
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := F.mem_aW.1 hs
    exact Submodule.mul_mem_mul F.a_mem_vanH hw

theorem finrank_PP_H : finrank L (F.S.PP F.H) = F.S.r + 1 := by
  rw [F.PP_H, F.finrank_aW]

/-- (e): `dim (aW + b_o W) = r + 2 + β_o`, so `g(H - o) = γ - β_o`. -/
theorem finrank_PP_erase {o : Γ} (ho : o ∈ F.H) :
    finrank L (F.S.PP (F.H.erase o)) = F.S.r + 2 + F.β o := by
  set X := van F.S.W {o} with hX
  set f := LinearMap.mulLeft L (F.b o) with hf
  set R := X.map f with hR
  have hMX : F.M o ≤ X := fun x hx => hx.1
  have hKM : X ⊓ LinearMap.ker f ≤ F.M o := fun x hx =>
    ⟨hx.1, 0, F.S.W.zero_mem, by
      have : F.b o * x = 0 := hx.2
      rw [this, mul_zero]⟩
  have hMK : F.M o ⊓ LinearMap.ker f = X ⊓ LinearMap.ker f :=
    le_antisymm (inf_le_inf_right _ hMX) (le_inf hKM inf_le_right)
  have hinf : F.aW ⊓ R = (F.M o).map f := by
    apply le_antisymm
    · rintro s ⟨hs1, hs2⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hs2
      obtain ⟨w, hw, e⟩ := F.mem_aW.1 hs1
      exact Submodule.mem_map.2 ⟨x, ⟨hx, w, hw, e.symm⟩, rfl⟩
    · rintro s hs
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hs
      obtain ⟨w, hw, e⟩ := hx.2
      exact ⟨F.mem_aW.2 ⟨w, hw, e.symm⟩, Submodule.mem_map.2 ⟨x, hMX hx, rfl⟩⟩
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq F.aW R
  have d2 := finrank_map_add_inf X f
  rw [← hR] at d2
  have d3 := finrank_map_add_inf (F.M o) f
  rw [hMK] at d3
  rw [hinf] at d1
  have d4 := F.finrank_M o
  have d5 : finrank L X = F.S.r := by
    rw [hX, F.S.finrank_van_W, Finset.card_singleton]; omega
  have d6 := F.finrank_aW
  -- the extra element `b_o`
  have hvan : F.aW ⊔ R ≤ LinearMap.ker (LinearMap.proj o : (Γ → L) →ₗ[L] L) := by
    refine sup_le (fun s hs => ?_) (fun s hs => ?_)
    · obtain ⟨w, _, rfl⟩ := F.mem_aW.1 hs
      simp [F.a_H ho]
    · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hs
      have : x o = 0 := (mem_van.1 hx).2 o (Finset.mem_singleton_self o)
      simp [hf, this]
  have hbo : F.b o ≠ 0 := fun h => by
    have := F.b_self ho; rw [h] at this; exact zero_ne_one this
  have hdisj : (F.aW ⊔ R) ⊓ (L ∙ F.b o) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
    have := hvan hx1
    simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.smul_apply, F.b_self ho,
      smul_eq_mul, mul_one] at this
    rw [this, zero_smul]; exact Submodule.zero_mem _
  have d7 := Submodule.finrank_sup_add_finrank_inf_eq (F.aW ⊔ R) (L ∙ F.b o)
  rw [hdisj, finrank_bot, finrank_span_singleton hbo] at d7
  have heq : F.S.PP (F.H.erase o) = F.aW ⊔ R ⊔ (L ∙ F.b o) := by
    have hbE : F.b o ∈ van F.S.W (F.H.erase o) :=
      F.b_mem_van (Finset.erase_subset o F.H) ho (Finset.notMem_erase o F.H)
    have haE : F.a ∈ van F.S.W (F.H.erase o) := F.a_mem_van (Finset.erase_subset o F.H)
    apply le_antisymm
    · refine Submodule.mul_le.2 fun u hu w hw => ?_
      have hu' : u = F.coefA u • F.a + u o • F.b o := by
        conv_lhs => rw [F.expand (mem_van.1 hu).1]
        rw [Finset.sum_eq_single o (fun l hl hlo => by
          rw [(mem_van.1 hu).2 l (Finset.mem_erase.2 ⟨hlo, hl⟩), zero_smul])
          (fun h => absurd ho h)]
      have hw' : w - w o • (1 : Γ → L) ∈ X :=
        mem_van.2 ⟨F.S.W.sub_mem hw (F.S.W.smul_mem _ F.S.one_mem_W), fun q hq => by
          rw [Finset.mem_singleton.1 hq]; simp⟩
      have e : u * w = F.coefA u • (F.a * w) + u o • (F.b o * (w - w o • (1 : Γ → L))) +
          (u o * w o) • F.b o := by
        conv_lhs => rw [hu']
        ext q
        simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
          smul_eq_mul]
        ring
      rw [e]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ ?_ ?_))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (F.mem_aW.2 ⟨w, hw, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_map.2 ⟨_, hw', rfl⟩))
    · refine sup_le (sup_le (fun s hs => ?_) (fun s hs => ?_)) ?_
      · obtain ⟨w, hw, rfl⟩ := F.mem_aW.1 hs
        exact Submodule.mul_mem_mul haE hw
      · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hs
        exact Submodule.mul_mem_mul hbE (mem_van.1 hx).1
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have := Submodule.mul_mem_mul hbE F.S.one_mem_W
        rwa [mul_one] at this
  rw [heq]
  omega

/-! ### The function `g` -/

/-- `g(T) = h - |T| - dim P_T`. -/
noncomputable def Gs (T : Finset Γ) : ℕ := F.S.h - T.card - finrank L (F.S.PP T)

/-- A chosen subset of `H` with `m` elements. -/
noncomputable def chooseSet (m : ℕ) : Finset Γ :=
  if h : m ≤ F.H.card then (Finset.exists_subset_card_eq h).choose else ∅

theorem chooseSet_spec {m : ℕ} (hm : m ≤ F.S.r) :
    F.chooseSet m ⊆ F.H ∧ (F.chooseSet m).card = m := by
  have h : m ≤ F.H.card := by rw [F.card_H]; exact hm
  unfold chooseSet
  rw [dif_pos h]
  exact (Finset.exists_subset_card_eq h).choose_spec

/-- `g_m`. -/
noncomputable def gk (m : ℕ) : ℕ := F.Gs (F.chooseSet m)

theorem Gs_eq {T : Finset Γ} (hT : T.card ≤ F.S.r) : F.Gs T = F.gk T.card := by
  have hs := F.chooseSet_spec hT
  unfold gk Gs
  rw [F.S.finrank_PP_card hs.2.symm, hs.2]

theorem exists_two {T : Finset Γ} (hT : T ⊆ F.H) (h2 : T.card + 2 ≤ F.S.r) :
    ∃ j ∈ F.H, ∃ l ∈ F.H, j ∉ T ∧ l ∉ T ∧ j ≠ l := by
  have hc : 1 < (F.H \ T).card := by
    rw [Finset.card_sdiff_of_subset hT, F.card_H]; omega
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.1 hc
  rw [Finset.mem_sdiff] at hj hl
  exact ⟨j, hj.1, l, hl.1, hj.2, hl.2, hjl⟩

/-- The containment of Lemma `s4-19`. -/
def Contain (T : Finset Γ) (j l : Γ) : Prop :=
  F.S.PP (insert j T) ⊓ F.S.PP (insert l T) ≤
    F.S.PP (insert j (insert l T)) ⊔ (L ∙ (F.b j * F.b l))

/-- The dimension count in the proof of Lemma `s4-19`. -/
theorem level {T : Finset Γ} {j l : Γ} (hjlT : insert j (insert l T) ⊆ F.H)
    (hjT : j ∉ T) (hlT : l ∉ T) (hjl : j ≠ l) :
    (0 < F.Gs (insert j (insert l T)) →
      2 * F.Gs (insert j T) + 1 ≤ F.Gs T + F.Gs (insert j (insert l T))) ∧
    (¬ F.Contain T j l →
      0 < F.Gs (insert j (insert l T)) ∧
      2 * F.Gs (insert j T) + 2 ≤ F.Gs T + F.Gs (insert j (insert l T))) := by
  have hT : T ⊆ F.H := fun x hx => hjlT (by simp [hx])
  have hj : j ∈ F.H := hjlT (by simp)
  have hl : l ∈ F.H := hjlT (by simp)
  have hcj : (insert j T).card = T.card + 1 := Finset.card_insert_of_notMem hjT
  have hcl : (insert l T).card = T.card + 1 := Finset.card_insert_of_notMem hlT
  have hc2 := card_ins2 hjT hlT hjl
  have hr := F.card_le_r hjlT
  rw [hc2] at hr
  unfold Gs
  rw [hcj, hc2]
  have dsum := Submodule.finrank_sup_add_finrank_inf_eq (F.S.PP (insert j T)) (F.S.PP (insert l T))
  rw [F.PP_sup hjlT hjT hlT hjl] at dsum
  have hjl_eq : finrank L (F.S.PP (insert j T)) = finrank L (F.S.PP (insert l T)) := F.S.finrank_PP_card (by rw [hcj, hcl])
  have hA := F.S.finrank_PP_le T
  have hB := F.S.finrank_PP_le (insert j T)
  have hC := F.S.finrank_PP_le (insert j (insert l T))
  rw [hcj] at hB
  rw [hc2] at hC
  have hP2le : (F.S.PP (insert j (insert l T))) ≤ (F.S.PP (insert j T)) ⊓ (F.S.PP (insert l T)) :=
    le_inf (F.S.PP_mono (by intro x; simp; tauto)) (F.S.PP_mono (by intro x; simp; tauto))
  have hbb : F.b j * F.b l ∈ (F.S.PP (insert j T)) ⊓ (F.S.PP (insert l T)) := by
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact Submodule.mul_mem_mul (F.b_mem_van (Finset.insert_subset hj hT) hl
        (by simp [Ne.symm hjl, hlT])) (F.b_W j)
    · exact Submodule.mul_mem_mul (F.b_mem_van (Finset.insert_subset hl hT) hj
        (by simp [hjl, hjT])) (F.b_W l)
  -- if `b_j b_l ∈ P_{T+j+l}` then `g(T+j+l) = 0`
  have hzero : F.b j * F.b l ∈ (F.S.PP (insert j (insert l T))) → finrank L (F.S.PP (insert j (insert l T))) = F.S.h - (T.card + 2) := by
    intro h
    rw [← hc2]
    refine F.PP_eq_vanW2 hjlT fun x hx y hy hxy => ?_
    exact F.bb_all hjlT (by simp) (by simp) hjl h hx hy hxy
  -- if `g(T+j+l) = 0` then the containment holds
  have hcont : finrank L (F.S.PP (insert j (insert l T))) = F.S.h - (T.card + 2) → F.Contain T j l := by
    intro h
    have heq : (F.S.PP (insert j (insert l T))) = van (F.S.W ^ 2) (insert j (insert l T)) := by
      refine Submodule.eq_of_le_of_finrank_eq (F.S.PP_le _) ?_
      rw [h, F.S.finrank_van_W2, hc2]
    refine le_trans ?_ le_sup_left
    rintro x ⟨hx1, hx2⟩
    have h1 := mem_van.1 (F.S.PP_le _ hx1)
    have h2 := mem_van.1 (F.S.PP_le _ hx2)
    rw [show F.S.PP (insert j (insert l T)) = van (F.S.W ^ 2) (insert j (insert l T)) from heq]
    refine mem_van.2 ⟨h1.1, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact h1.2 _ (Finset.mem_insert_self _ _)
    · exact h2.2 _ hq
  -- strict growth when `b_j b_l ∉ P_{T+j+l}`
  have hgrow : F.b j * F.b l ∉ (F.S.PP (insert j (insert l T))) →
      finrank L (F.S.PP (insert j (insert l T))) + 1 = finrank L ↥((F.S.PP (insert j (insert l T))) ⊔ (L ∙ (F.b j * F.b l))) := by
    intro h
    have hd : (F.S.PP (insert j (insert l T))) ⊓ (L ∙ (F.b j * F.b l)) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      by_cases hc : c = 0
      · rw [hc, zero_smul]; exact Submodule.zero_mem _
      · exact absurd ((Submodule.smul_mem_iff _ hc).1 hx1) h
    have hne : F.b j * F.b l ≠ 0 := fun e => h (by rw [e]; exact Submodule.zero_mem _)
    have := Submodule.finrank_sup_add_finrank_inf_eq (F.S.PP (insert j (insert l T))) (L ∙ (F.b j * F.b l))
    rw [hd, finrank_bot, finrank_span_singleton hne] at this
    omega
  have hsup_le : (F.S.PP (insert j (insert l T))) ⊔ (L ∙ (F.b j * F.b l)) ≤ (F.S.PP (insert j T)) ⊓ (F.S.PP (insert l T)) :=
    sup_le hP2le ((Submodule.span_singleton_le_iff_mem _ _).2 hbb)
  refine ⟨fun hpos => ?_, fun hfail => ?_⟩
  · by_cases hm : F.b j * F.b l ∈ (F.S.PP (insert j (insert l T)))
    · have := hzero hm; omega
    · have h1 := hgrow hm
      have h2 := Submodule.finrank_mono hsup_le
      omega
  · have hm : F.b j * F.b l ∉ (F.S.PP (insert j (insert l T))) := fun hm => hfail (hcont (hzero hm))
    have h1 := hgrow hm
    have hlt : (F.S.PP (insert j (insert l T))) ⊔ (L ∙ (F.b j * F.b l)) < (F.S.PP (insert j T)) ⊓ (F.S.PP (insert l T)) :=
      lt_of_le_of_ne hsup_le (fun e => hfail (by unfold Contain; rw [← e]))
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    have hpos : finrank L (F.S.PP (insert j (insert l T))) ≠ F.S.h - (T.card + 2) := fun e => hfail (hcont e)
    omega

theorem exists_one {T : Finset Γ} (hT : T ⊆ F.H) (h : T.card < F.S.r) : ∃ x ∈ F.H, x ∉ T := by
  have hc : 0 < (F.H \ T).card := by
    rw [Finset.card_sdiff_of_subset hT, F.card_H]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  rw [Finset.mem_sdiff] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- **Corollary `s4-20`**: if the containment fails at `T`, then `r - |T| ≤ β_o`. -/
theorem cor20 {T : Finset Γ} {j l : Γ} (hjlT : insert j (insert l T) ⊆ F.H)
    (hjT : j ∉ T) (hlT : l ∉ T) (hjl : j ≠ l) (hfail : ¬ F.Contain T j l)
    {o : Γ} (ho : o ∈ F.H) : F.S.r - T.card ≤ F.β o := by
  have hr := F.card_le_r hjlT
  rw [card_ins2 hjT hlT hjl] at hr
  have mono : ∀ m, T.card ≤ m → m < F.S.r → F.gk m ≤ F.gk (m + 1) := by
    intro m _ hm
    obtain ⟨hs, hc⟩ := F.chooseSet_spec hm.le
    obtain ⟨x, hx, hxT⟩ := F.exists_one hs (by omega)
    have h1 := F.PP_insert_lt hs hx hxT
    have h2 := F.S.finrank_PP_le (F.chooseSet m)
    have e1 := F.Gs_eq (T := F.chooseSet m) (by omega)
    have e2 := F.Gs_eq (T := insert x (F.chooseSet m))
      (by rw [Finset.card_insert_of_notMem hxT]; omega)
    rw [Finset.card_insert_of_notMem hxT, hc] at e2
    rw [hc] at e1 h2
    rw [← e1, ← e2]
    unfold Gs
    rw [Finset.card_insert_of_notMem hxT, hc]
    omega
  have conv : ∀ m, T.card ≤ m → m + 1 + 1 ≤ F.S.r → 0 < F.gk (m + 1 + 1) →
      2 * F.gk (m + 1) + 1 ≤ F.gk m + F.gk (m + 1 + 1) := by
    intro m _ hm hpos
    obtain ⟨hs, hc⟩ := F.chooseSet_spec (by omega : m ≤ F.S.r)
    obtain ⟨x, hx, y, hy, hxT, hyT, hxy⟩ := F.exists_two hs (by omega)
    have hsub : insert x (insert y (F.chooseSet m)) ⊆ F.H :=
      Finset.insert_subset hx (Finset.insert_subset hy hs)
    have hl := (F.level hsub hxT hyT hxy).1
    have e0 := F.Gs_eq (T := F.chooseSet m) (by omega)
    have e1 := F.Gs_eq (T := insert x (F.chooseSet m))
      (by rw [Finset.card_insert_of_notMem hxT]; omega)
    have e2 := F.Gs_eq (T := insert x (insert y (F.chooseSet m)))
      (by rw [card_ins2 hxT hyT hxy]; omega)
    rw [hc] at e0
    rw [Finset.card_insert_of_notMem hxT, hc] at e1
    rw [card_ins2 hxT hyT hxy, hc] at e2
    rw [e0, e1, e2] at hl
    exact hl hpos
  obtain ⟨hpos, hstrict⟩ := (F.level hjlT hjT hlT hjl).2 hfail
  have e0 := F.Gs_eq (T := T) (by omega)
  have e1 := F.Gs_eq (T := insert j T) (by rw [Finset.card_insert_of_notMem hjT]; omega)
  have e2 := F.Gs_eq (T := insert j (insert l T)) (by rw [card_ins2 hjT hlT hjl]; omega)
  rw [Finset.card_insert_of_notMem hjT] at e1
  rw [card_ins2 hjT hlT hjl] at e2
  rw [e0, e1, e2] at hstrict
  rw [e2] at hpos
  have hmain := convex_num F.gk (k := T.card) (r := F.S.r) (by omega) mono conv hstrict hpos
  have eH := F.Gs_eq (T := F.H) (by rw [F.card_H])
  have eE := F.Gs_eq (T := F.H.erase o) (by rw [Finset.card_erase_of_mem ho, F.card_H]; omega)
  rw [F.card_H] at eH
  rw [Finset.card_erase_of_mem ho, F.card_H] at eE
  rw [← eH, ← eE] at hmain
  unfold Gs at hmain
  rw [F.finrank_PP_H, F.finrank_PP_erase ho, Finset.card_erase_of_mem ho, F.card_H,
    F.S.h_eq] at hmain
  have := F.β_le o
  omega

end Frame

end Castelnuovo.Q
