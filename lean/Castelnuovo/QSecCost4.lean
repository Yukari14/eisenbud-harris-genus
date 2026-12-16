import Castelnuovo.QSecCost3

/-!
# Theorem Q, §7.3: Proposition `s7-growth` (eq. (30)) and Corollary `s7-restricted` (eq. (31))

`restricted` is eq. (31) in additive form. In the case where `Y_P` is nonzero at `i` it is
eq. (30), proved as in the paper: if it failed, `f` would stall somewhere below `P`
(`exists_stall`); there Lemma `s7-monotone` (c) and the uniform columns give the hypotheses of
Proposition `s7-cost` (`costHyp`), and (27) contradicts the lower bound (eq. (25)) for `m₃`.
(The bound `rk Y_Q|_H ≥ rk Y_P|_H` replaces the paper's `k ≤ f_k`; the arithmetic still closes.)
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace C7

theorem two_s_le {s γ : ℕ} (h1 : 1 ≤ s) (h29 : s * (s + 1) ≤ 2 * γ + 2) : 2 * s ≤ γ + 2 := by
  rcases Nat.lt_or_ge s 2 with h | h
  · omega
  · nlinarith

theorem quad {e j s : ℕ} (he : e + 1 ≤ j) (hj : j + 1 ≤ s) : e ^ 2 + 6 * j ≤ s * (s + 1) + e := by
  rcases Nat.lt_or_ge s 3 with h | h
  · have he0 : e = 0 := by omega
    subst he0
    have : j ≤ 1 := by omega
    interval_cases s <;> omega
  · zify at he hj h ⊢
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ s - 2 - e) (by linarith : (0 : ℤ) ≤ s + e - 3)]

theorem swap_insert {l l' : Γ} {Q : Finset Γ} (hl : l ∉ Q) (hl' : l' ∉ Q) (x : Γ) :
    Equiv.swap l l' x ∈ insert l' Q ↔ x ∈ insert l Q := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact absurd h hl
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact absurd h hl'
  · simp only [Finset.mem_insert, h1, h2, false_or]

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H)

theorem YI_insert_le {Q : Finset Γ} {l : Γ} :
    X.F.YI X.Sf (insert l Q) ∅ ≤ van (X.F.YI X.Sf Q ∅) {l} := fun y hy =>
  mem_van.2 ⟨X.YI_anti (Finset.subset_insert l Q) hy, fun q hq => by
    rw [Finset.mem_singleton] at hq; subst hq
    exact (mem_van.1 (X.YI_le_van hy)).2 _ (Finset.mem_insert_self _ _)⟩

theorem YI_single_le {P : Finset Γ} {i : Γ} : X.F.YI X.Sf P {i} ≤ X.F.YI X.Sf P ∅ :=
  fun _ hy => ⟨van_anti S.Z (Finset.union_subset_union subset_rfl (Finset.empty_subset _)) hy.1,
    hy.2⟩

theorem YI_single_van {P : Finset Γ} {i : Γ} {y : Γ → L} (hy : y ∈ X.F.YI X.Sf P {i}) :
    y i = 0 :=
  (mem_van.1 hy.1).2 i (by simp)

theorem finrank_YI_insert_le {Q : Finset Γ} (hQ : Q ⊆ H) {l l' : Γ} (hl : l ∈ H) (hl' : l' ∈ H)
    (hlQ : l ∉ Q) (hl'Q : l' ∉ Q) :
    finrank L (X.F.YI X.Sf (insert l Q) ∅) ≤ finrank L (X.F.YI X.Sf (insert l' Q) ∅) := by
  obtain ⟨g, hgW, hH, hon⟩ := S.exists_sym_pres H (S.card_add_two_le (by rw [X.F.card_H]))
    (Equiv.swap l l') (swap_hH hl hl')
  refine X.finrank_YI_le hgW hH (Finset.insert_subset hl hQ) (fun x => ?_)
  by_cases hx : x ∈ H
  · rw [hon x hx]; exact swap_insert hlQ hl'Q x
  · exact iff_of_false (fun h => hx ((hH x).1 (Finset.insert_subset hl' hQ h)))
      (fun h => hx (Finset.insert_subset hl hQ h))

/-- If `dim Y_P + 2|P| > z`, then `f` stalls at some `Q ⊆ P`. -/
theorem exists_stall : ∀ P : Finset Γ,
    finrank L S.Z < finrank L (X.F.YI X.Sf P ∅) + 2 * P.card →
    ∃ Q ⊆ P, ∃ l ∈ P, l ∉ Q ∧
      finrank L (X.F.YI X.Sf Q ∅) ≤ finrank L (X.F.YI X.Sf (insert l Q) ∅) + 1 := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro h
    have := Submodule.finrank_mono ((X.YI_le_van (Q := ∅)).trans (van_le S.Z ∅))
    simp at h
    omega
  | insert q P0 hq ih =>
    intro h
    by_cases hst : finrank L (X.F.YI X.Sf P0 ∅) ≤ finrank L (X.F.YI X.Sf (insert q P0) ∅) + 1
    · exact ⟨P0, Finset.subset_insert _ _, q, Finset.mem_insert_self _ _, hq, hst⟩
    · rw [Finset.card_insert_of_notMem hq] at h
      obtain ⟨Q, hQ, l, hl, hlQ, hle⟩ := ih (by omega)
      exact ⟨Q, hQ.trans (Finset.subset_insert _ _), l, Finset.mem_insert_of_mem hl, hlQ, hle⟩

/-- Lemma `s7-monotone` (c) and Step 2 of Lemma `s7-functional`: a stall gives the hypotheses
of Proposition `s7-cost`. -/
theorem costHyp {Q : Finset Γ} (hQ : Q ⊆ H) (hrk : 2 ≤ rH H (X.F.YI X.Sf Q ∅)) {l : Γ}
    (hl : l ∈ H) (hlQ : l ∉ Q)
    (hst : finrank L (X.F.YI X.Sf Q ∅) ≤ finrank L (X.F.YI X.Sf (insert l Q) ∅) + 1) :
    X.CostHyp Q where
  sub := hQ
  good := by
    intro l' hl' y hy hyl' x hx
    by_cases hl'Q : l' ∈ Q
    · exact hy.2 l' hl'Q x hx
    · have hU := X.YI_uniform hQ (R := {l'}) (by
        intro q hq; rw [Finset.mem_singleton] at hq; subst hq
        exact Finset.mem_sdiff.2 ⟨hl', hl'Q⟩)
      rw [Finset.card_singleton, min_eq_left (by omega : 1 ≤ rH H (X.F.YI X.Sf Q ∅))] at hU
      have h1 := X.finrank_YI_insert_le hQ hl hl' hlQ hl'Q
      have heq : X.F.YI X.Sf (insert l' Q) ∅ = van (X.F.YI X.Sf Q ∅) {l'} :=
        Submodule.eq_of_le_of_finrank_le X.YI_insert_le (by omega)
      have hy' : y ∈ X.F.YI X.Sf (insert l' Q) ∅ := by
        rw [heq]
        exact mem_van.2 ⟨hy, fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hyl'⟩
      exact hy'.2 l' (Finset.mem_insert_self _ _) x hx
  split := by
    intro l1 hl1 m hm hl1Q hmQ hlm y hy
    have hsub : ({l1, m} : Finset Γ) ⊆ H \ Q := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_sdiff.2 ⟨hl1, hl1Q⟩
      · rw [Finset.mem_singleton.1 hq]; exact Finset.mem_sdiff.2 ⟨hm, hmQ⟩
    have hU := X.YI_uniform hQ hsub
    rw [Finset.card_pair hlm, min_eq_left hrk] at hU
    obtain ⟨y1, hy1, hy1'⟩ := exists_interp (U := X.F.YI X.Sf Q ∅) (Q := {l1, m})
      (by rw [Finset.card_pair hlm, min_eq_left (by omega)]; exact hU)
      (by rw [Finset.card_pair hlm]; omega) (fun q => if q = l1 then 0 else y m)
    refine ⟨y1, hy1, ?_, ?_⟩
    · simpa using hy1' l1 (by simp)
    · have := hy1' m (by simp)
      rwa [if_neg (Ne.symm hlm)] at this

/-- **Corollary `s7-restricted`**, eq. (31) in additive form (with Proposition `s7-growth`). -/
theorem restricted (s : ℕ) (h1 : 1 ≤ s) (h29 : s * (s + 1) ≤ 2 * S.γ + 2) :
    ∀ P ⊆ H, P.card < s → ∀ i ∈ H, i ∉ P →
      finrank L (X.F.Dh X.Sf H) + P.card + 1 + finrank L (X.F.YI X.Sf P {i}) ≤
        2 * S.r + finrank L (van S.Z (insert i P)) := by
  intro P hP hPs i hi hiP
  have hs2 := two_s_le h1 h29
  have hz := Setting.finrank_Z_eq S X.hs
  have hεc : (S.ε = 1 ∧ S.γ + 2 = S.r) ∨ (S.ε = 0 ∧ S.γ + 2 ≠ S.r) := by
    unfold Setting.ε; split_ifs with h <;> simp [h]
  have hr := X.F.card_H
  have hγ := S.hγ
  have hD := X.finrank_Dh_le
  have hZH := Setting.uniform_Z S H
  rw [X.F.card_H] at hZH
  have hZP := Setting.uniform_Z S P
  have hZiP := Setting.uniform_Z S (insert i P)
  rw [Finset.card_insert_of_notMem hiP] at hZiP
  have hYP : finrank L (X.F.YI X.Sf P ∅) ≤ finrank L (van S.Z P) :=
    Submodule.finrank_mono X.YI_le_van
  have hsub := Submodule.finrank_mono (X.YI_single_le (P := P) (i := i))
  have hrkP := rH_add H (X.F.YI X.Sf P ∅)
  have hvP : finrank L (van (X.F.YI X.Sf P ∅) H) ≤ finrank L (van S.Z H) :=
    Submodule.finrank_mono (fun y hy => mem_van.2 ⟨X.YI_le_van.trans (van_le S.Z P)
      (mem_van.1 hy).1, (mem_van.1 hy).2⟩)
  by_cases hA : ∃ y ∈ X.F.YI X.Sf P ∅, y i ≠ 0
  · obtain ⟨y0, hy0, hy0i⟩ := hA
    have hlt : finrank L (X.F.YI X.Sf P {i}) < finrank L (X.F.YI X.Sf P ∅) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne X.YI_single_le (fun h => hy0i
        (X.YI_single_van (h ▸ hy0))))
    by_contra hfail
    push Not at hfail
    obtain ⟨Q, hQP, l, hlP, hlQ, hst⟩ := X.exists_stall P (by omega)
    have hQH := hQP.trans hP
    have hrkQ := rH_mono H (X.YI_anti hQP)
    have hcost := X.cost (X.costHyp hQH (by omega) (hP hlP) hlQ hst)
    have hm3 := X.hm3
    have hcard := X.hs.card
    unfold Setting.h at hm3
    have hq := quad (e := S.r + 1 + S.γ - finrank L (X.F.Dh X.Sf H)) (j := P.card) (s := s)
      (by omega) (by omega)
    generalize (S.r + 1 + S.γ - finrank L (X.F.Dh X.Sf H)) ^ 2 = E2 at hcost hq
    generalize m3 S.W X.ξ = M at hcost hm3
    generalize s * (s + 1) = SS at hq h29
    omega
  · push Not at hA
    have hU := X.YI_uniform hP (R := {i}) (by
      intro q hq; rw [Finset.mem_singleton] at hq; subst hq
      exact Finset.mem_sdiff.2 ⟨hi, hiP⟩)
    have hvi : van (X.F.YI X.Sf P ∅) {i} = X.F.YI X.Sf P ∅ :=
      le_antisymm (van_le _ _) (fun y hy => mem_van.2 ⟨hy, fun q hq => by
        rw [Finset.mem_singleton.1 hq]; exact hA y hy⟩)
    rw [hvi, Finset.card_singleton] at hU
    omega

end Inp

end C7

end Castelnuovo.Q.Sec
