import Castelnuovo.PartialInterval

/-!
# Partially defined linear maps: adding orthogonality conditions, formulas (13) and (11)

Source: `eh_quadratic.md`, §3.2. `codim_Y Y_I ≤ |I| + dim D_I` whenever `|I| + b + 1 ≤ l_Y`.
-/

namespace Castelnuovo.Partial

open Module Submodule

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J]
variable {T Y E : Type*} [AddCommGroup T] [Module k T] [AddCommGroup Y] [Module k Y]
  [AddCommGroup E] [Module k E]
variable [FiniteDimensional k T] [FiniteDimensional k E] [FiniteDimensional k Y]

namespace Data

variable {d : Data k J T Y E} {G : Set d.Symm} {S : Submodule k T} {bstar : ℕ}

theorem A_mem_D (d : Data k J T Y E) {V : Submodule k T} {l : J} {v : T} (hv : v ∈ V)
    (hl : d.eT l v = 0) : d.A l v ∈ d.D V := by
  rw [D_eq_iSup]
  exact Submodule.mem_iSup_of_mem l
    (Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨hv, LinearMap.mem_ker.2 hl⟩))

theorem img_le_D (d : Data k J T Y E) (I : Finset J) (V : Submodule k T) : d.img I V ≤ d.D V := by
  unfold D img
  exact iSup₂_le fun j _ => le_iSup₂_of_le j (Finset.mem_univ j) le_rfl

theorem img_insert (d : Data k J T Y E) (I : Finset J) (j : J) (V : Submodule k T) :
    d.img (insert j I) V = (V ⊓ LinearMap.ker (d.eT j)).map (d.A j) ⊔ d.img I V := by
  unfold img
  rw [Finset.iSup_insert]

theorem mem_ker_evY (d : Data k J T Y E) {y : Y} :
    y ∈ LinearMap.ker d.evY ↔ ∀ j, d.eY j y = 0 := by
  simp [evY, funext_iff]

/-- Formula (13): `(C_l Y_I(-l), D_I) = 0` for `l ∉ I`. -/
theorem orth13 (h : d.Hyp G S bstar) {I : Finset J} {l : J} (hl : l ∉ I) {y : Y}
    (hy : y ∈ d.YI S I) (hyl : d.eY l y = 0) : d.img I S ≤ LinearMap.ker (d.C l y) := by
  obtain ⟨hy0, hyD⟩ := d.mem_YI.1 hy
  unfold img
  refine iSup₂_le fun j hj => ?_
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨hvS, hvk⟩ := Submodule.mem_inf.1 hv
  have hvj : d.eT j v = 0 := LinearMap.mem_ker.1 hvk
  have hlj : l ≠ j := fun e => hl (by rw [e]; exact hj)
  obtain ⟨w, hw, hwl⟩ := nz_Kj h hlj
  have hwS : w ∈ S := (Submodule.mem_inf.1 (d.Kj_le S j hw)).1
  have hwj : d.eT j w = 0 := LinearMap.mem_ker.1 (d.Kj_le_ker S j hw)
  have hwA : d.A j w = 0 := by
    unfold Kj at hw
    exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hw).2
  obtain ⟨c, hc⟩ : ∃ c : k, c = d.eT l v / d.eT l w := ⟨_, rfl⟩
  have hv' : d.A j (v - c • w) = d.A j v := by
    rw [map_sub, map_smul, hwA, smul_zero, sub_zero]
  have hv'j : d.eT j (v - c • w) = 0 := by
    rw [map_sub, map_smul, hvj, hwj, smul_zero, sub_zero]
  have hv'l : d.eT l (v - c • w) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hwl, sub_self]
  have hv'S : v - c • w ∈ S := S.sub_mem hvS (S.smul_mem _ hwS)
  have hex := h.exch j l hlj.symm (v - c • w) hv'j hv'l y (hy0 j hj) hyl
  rw [LinearMap.mem_ker, ← hv', hex]
  exact hyD j hj _ (d.A_mem_D hv'S hv'l)

/-- `y ↦ (C_j y)|_{D(S)}`. -/
def rho (d : Data k J T Y E) (S : Submodule k T) (j : J) : Y →ₗ[k] Module.Dual k (d.D S) :=
  (d.D S).dualRestrict.comp (d.C j)

theorem mem_ker_rho (d : Data k J T Y E) {S : Submodule k T} {j : J} {y : Y} :
    y ∈ LinearMap.ker (d.rho S j) ↔ ∀ x ∈ d.D S, d.C j y x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    have := congrArg (fun φ : Module.Dual k (d.D S) => φ ⟨x, hx⟩) h
    simpa [rho] using this
  · intro h
    ext ⟨x, hx⟩
    simpa [rho] using h x hx

/-- If `C_j y` kills `R ⊆ D(S)` for all `y ∈ P`, then killing all of `D(S)` costs at most
`dim D(S) - dim R` further conditions. -/
theorem finrank_le_ker_rho (d : Data k J T Y E) (S : Submodule k T) (j : J) (P : Submodule k Y)
    (R : Submodule k E) (hR : R ≤ d.D S) (horth : ∀ y ∈ P, R ≤ LinearMap.ker (d.C j y)) :
    finrank k P + finrank k R ≤
      finrank k (P ⊓ LinearMap.ker (d.rho S j) : Submodule k Y) + finrank k (d.D S) := by
  have h1 := finrank_map_add_inf_ker (d.rho S j) P
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule k (d.D S), Q = R.comap (d.D S).subtype := ⟨_, rfl⟩
  have hQR : finrank k Q = finrank k R := by
    rw [hQ]
    exact (Submodule.comapSubtypeEquivOfLe hR).finrank_eq
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq Q
  have h3 : P.map (d.rho S j) ≤ Q.dualAnnihilator := by
    intro φ hφ
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hφ
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [hQ] at hw
    have hwR : (w : E) ∈ R := hw
    simpa [rho] using LinearMap.mem_ker.1 (horth y hy hwR)
  have h4 := Submodule.finrank_mono h3
  omega

theorem YI_insert (d : Data k J T Y E) (S : Submodule k T) (I : Finset J) (j : J) :
    d.YI S (insert j I) =
      d.YI S I ⊓ LinearMap.ker (d.eY j) ⊓ LinearMap.ker (d.rho S j) := by
  ext y
  simp only [Submodule.mem_inf, d.mem_YI, d.mem_ker_rho, LinearMap.mem_ker, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨fun i hi => h1 i (Or.inr hi), fun i hi => h2 i (Or.inr hi)⟩, h1 j (Or.inl rfl)⟩,
      h2 j (Or.inl rfl)⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rcases hi with rfl | hi
      · exact h3
      · exact h1 i hi
    · rcases hi with rfl | hi
      · exact h4
      · exact h2 i hi

/-- A symmetry fixing `I` pointwise maps `Y_I` into itself. -/
theorem YI_gY (h : d.Hyp G S bstar) {g : d.Symm} (hg : g ∈ G) {I : Finset J}
    (hfix : ∀ i ∈ I, g.π i = i) {y : Y} (hy : y ∈ d.YI S I) : g.gY y ∈ d.YI S I := by
  obtain ⟨hy0, hyD⟩ := d.mem_YI.1 hy
  refine d.mem_YI.2 ⟨fun i hi => ?_, fun i hi x hx => ?_⟩
  · have := g.eY_map i y
    rw [hfix i hi, hy0 i hi] at this
    simpa using this
  · have hDS : g.mapE (d.D S) = d.D S := by
      rw [← g.D_mapT, g.mapT_eq_of_inv h.inv hg]
    rw [← hDS] at hx
    obtain ⟨x', hx', rfl⟩ := g.mem_mapE.1 hx
    have := g.C_map i y (hy0 i hi) x'
    rw [hfix i hi, hyD i hi x' hx'] at this
    simpa using this

/-- Formula (11). -/
theorem lemma11 (h : d.Hyp G S bstar) : d.Lemma11 S := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    have : d.YI S ∅ = ⊤ := by
      ext y
      simp [d.mem_YI]
    rw [this, finrank_top]
    omega
  | insert j I hj ih =>
    intro hI
    rw [Finset.card_insert_of_notMem hj] at hI ⊢
    have ih' := ih (by omega)
    have hDI : d.img I S ≤ d.D S := d.img_le_D I S
    have hP1 := finrank_le_inf_ker_add_one (d.eY j) (d.YI S I)
    have hnew := d.YI_insert S I j
    -- the rough bound
    have hrough := d.finrank_le_ker_rho S j (d.YI S I ⊓ LinearMap.ker (d.eY j)) (d.img I S) hDI
      (fun y hy => orth13 h hj (Submodule.mem_inf.1 hy).1
        (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hy).2))
    rw [← hnew] at hrough
    have hdI := Submodule.finrank_mono hDI
    -- the new space has a nonzero value at every remaining mark
    have hnz : ∀ l, l ∉ insert j I → ∃ y ∈ d.YI S (insert j I), d.eY l y ≠ 0 := by
      have hY := finrank_map_add_inf_ker d.evY (⊤ : Submodule k Y)
      rw [top_inf_eq, finrank_top, Submodule.map_top] at hY
      unfold rankY at hI
      have hex : ∃ l0, ∃ y ∈ d.YI S (insert j I), d.eY l0 y ≠ 0 := by
        by_contra hc
        have hle : d.YI S (insert j I) ≤ LinearMap.ker d.evY := by
          intro y hy
          rw [mem_ker_evY]
          intro l
          by_contra hne
          exact hc ⟨l, y, hy, hne⟩
        have := Submodule.finrank_mono hle
        omega
      obtain ⟨l0, y0, hy0, hne0⟩ := hex
      intro l hl
      have hl0 : l0 ∉ insert j I := fun hm => hne0 ((d.mem_YI.1 hy0).1 l0 hm)
      obtain ⟨g, hg, hπ⟩ := h.perm (Equiv.swap l0 l)
      have hfix : ∀ i ∈ insert j I, g.π i = i := by
        intro i hi
        rw [hπ]
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hl0 (by rw [← e]; exact hi))
          (fun e => hl (by rw [← e]; exact hi))
      refine ⟨g.gY y0, YI_gY h hg hfix hy0, ?_⟩
      have := g.eY_map l0 y0
      rw [hπ, Equiv.swap_apply_left] at this
      rw [this]
      exact mul_ne_zero (g.lamY_ne l0) (fun e => hne0 (by simpa using e))
    -- the subspace `V = {v ∈ S(-j) : A_j v ∈ D_I}`
    obtain ⟨M, hM⟩ : ∃ M : Submodule k T, M = S ⊓ LinearMap.ker (d.eT j) := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : Submodule k T, V = M ⊓ (d.img I S).comap (d.A j) := ⟨_, rfl⟩
    have hKV : d.Kj S j ≤ V := by
      intro w hw
      rw [hV, hM]
      refine Submodule.mem_inf.2 ⟨d.Kj_le S j hw, ?_⟩
      have hwA : d.A j w = 0 := by
        unfold Kj at hw
        exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hw).2
      rw [Submodule.mem_comap, hwA]
      exact Submodule.zero_mem _
    have hVM : V ≤ S ⊓ LinearMap.ker (d.eT j) := by
      rw [hV, hM]; exact inf_le_left
    have h12 := lemma12 h j V hKV hVM
    have hmapV : V.map (d.A j) = M.map (d.A j) ⊓ d.img I S := by
      rw [hV]
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
        exact Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem (Submodule.mem_inf.1 hv).1,
          (Submodule.mem_inf.1 hv).2⟩
      · intro hx
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx1
        exact Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨hv, hx2⟩)
    have hkerV : V ⊓ LinearMap.ker (d.A j) = M ⊓ LinearMap.ker (d.A j) := by
      rw [hV]
      apply le_antisymm
      · exact inf_le_inf_right _ inf_le_left
      · intro v hv
        obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
        refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hv1, ?_⟩, hv2⟩
        rw [Submodule.mem_comap, LinearMap.mem_ker.1 hv2]
        exact Submodule.zero_mem _
    have e1 := finrank_map_add_inf_ker (d.A j) M
    have e2 := finrank_map_add_inf_ker (d.A j) V
    rw [hmapV, hkerV] at e2
    have e3 := Submodule.finrank_sup_add_finrank_inf_eq (M.map (d.A j)) (d.img I S)
    have e4 := finrank_le_inf_ker_add_one (d.eT j) S
    rw [← hM] at e4
    have hins := d.img_insert I j S
    rw [← hM] at hins
    have hDV : d.D V ≤ d.D S := d.D_mono (hVM.trans inf_le_left)
    have horth : ∀ y ∈ d.YI S I ⊓ LinearMap.ker (d.eY j), d.D V ≤ LinearMap.ker (d.C j y) := by
      intro y hy
      obtain ⟨hyI, hyj'⟩ := Submodule.mem_inf.1 hy
      have hyj : d.eY j y = 0 := LinearMap.mem_ker.1 hyj'
      obtain ⟨hy0, hyD⟩ := d.mem_YI.1 hyI
      rw [D_eq_iSup]
      refine iSup_le fun l => ?_
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
      obtain ⟨hvV, hvl'⟩ := Submodule.mem_inf.1 hv
      have hvl : d.eT l v = 0 := LinearMap.mem_ker.1 hvl'
      rw [hV] at hvV
      obtain ⟨hvM, hvc⟩ := Submodule.mem_inf.1 hvV
      rw [hM] at hvM
      obtain ⟨hvS, hvj'⟩ := Submodule.mem_inf.1 hvM
      have hvj : d.eT j v = 0 := LinearMap.mem_ker.1 hvj'
      have hAj : d.A j v ∈ d.img I S := hvc
      rw [LinearMap.mem_ker]
      by_cases hlj : l = j
      · rw [hlj]
        exact LinearMap.mem_ker.1 (orth13 h hj hyI hyj hAj)
      by_cases hlI : l ∈ I
      · have hex := h.exch j l (Ne.symm hlj) v hvj hvl y hyj (hy0 l hlI)
        rw [← hex]
        exact hyD l hlI _ (hDI hAj)
      · have hlins : l ∉ insert j I := by simp [hlj, hlI]
        obtain ⟨y0, hy0', hne⟩ := hnz l hlins
        obtain ⟨hy00, hy0D⟩ := d.mem_YI.1 hy0'
        have hy0I : y0 ∈ d.YI S I := d.mem_YI.2
          ⟨fun i hi => hy00 i (Finset.mem_insert_of_mem hi),
            fun i hi => hy0D i (Finset.mem_insert_of_mem hi)⟩
        have hy0j : d.eY j y0 = 0 := hy00 j (Finset.mem_insert_self j I)
        have hAl : d.A l v ∈ d.D S := d.A_mem_D hvS hvl
        have hC0 : d.C j y0 (d.A l v) = 0 := hy0D j (Finset.mem_insert_self j I) _ hAl
        obtain ⟨t, ht⟩ : ∃ t : k, t = d.eY l y / d.eY l y0 := ⟨_, rfl⟩
        have hy'I : y - t • y0 ∈ d.YI S I :=
          (d.YI S I).sub_mem hyI ((d.YI S I).smul_mem _ hy0I)
        have hy'j : d.eY j (y - t • y0) = 0 := by
          rw [map_sub, map_smul, hyj, hy0j, smul_zero, sub_zero]
        have hy'l : d.eY l (y - t • y0) = 0 := by
          rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hne, sub_self]
        have hex := h.exch j l (Ne.symm hlj) v hvj hvl (y - t • y0) hy'j hy'l
        have h13 := LinearMap.mem_ker.1 (orth13 h hlI hy'I hy'l hAj)
        rw [h13] at hex
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hC0, smul_zero,
          sub_zero] at hex
        exact hex.symm
    have hprec := d.finrank_le_ker_rho S j (d.YI S I ⊓ LinearMap.ker (d.eY j)) (d.D V) hDV horth
    rw [← hnew] at hprec
    rw [hins]
    unfold m at h12
    omega

/-- The lemma of §3. -/
theorem statement (d : Data k J T Y E) : d.Statement := fun _ _ _ h =>
  ⟨lemma12 h, d.lemma10 h, lemma11 h⟩

end Data

end Castelnuovo.Partial

#print axioms Castelnuovo.Partial.Data.statement
