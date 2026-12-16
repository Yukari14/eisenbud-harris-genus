import Castelnuovo.QSecU3

/-!
# Theorem Q, §8.4: Corollary `s8-lambda`, Lemmas `s8-separate` and `s8-edge`

Fix `p ∈ H` and `I ⊆ H - p` with `|I| = s`; `Σ = H - I`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace U8

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H)

/-- **Corollary `s8-lambda`**: `λ(𝒱_I) ≠ 0` and it has codimension at most `b` in `L^Σ`. -/
theorem lamV_I {I : Finset Γ} (hI : I ⊆ H) (hcard : I.card = X.s) :
    X.lamV I ≠ ⊥ ∧ (H \ I).card + (S.r + 1) ≤ finrank L (X.lamV I) + finrank L (Dh X.F X.Sf H) := by
  constructor
  · obtain ⟨i, hi⟩ : I.Nonempty := by
      rw [← Finset.card_pos, hcard]; exact X.one_le_s
    have e : insert i (I.erase i) = I := Finset.insert_erase hi
    have hc : (I.erase i).card + 1 = X.s := by rw [Finset.card_erase_of_mem hi, hcard]; have := X.one_le_s; omega
    have hcost := X.cost (I.erase i) ((Finset.erase_subset i I).trans hI) (by omega)
    have := X.lamV_ne_bot (P := I.erase i) (i := i) (by rw [e]; exact hI)
      (Finset.notMem_erase i I) (by rw [e, hcard]) hcost
    rwa [e] at this
  · have h1 := finrank_map_sub_le (LinearMap.snd L (Γ → L) (Γ → L)) (X.VV_le_UU I)
    have h2 := X.le_finrank_lamU (P := I) (by omega)
    have h3 := X.cost I hI (by omega)
    have h4 := Submodule.finrank_mono (Dh_mono X.F (le_refl X.Sf) hI)
    have h5 : finrank L ((X.VV I).map (LinearMap.snd L (Γ → L) (Γ → L))) =
        finrank L (X.lamV I) := rfl
    omega

/-- **Lemma `s8-separate`**. -/
theorem separate {p : Γ} {I : Finset Γ} (hp : p ∈ H) (hI : I ⊆ H) (hpI : p ∉ I)
    (hcard : I.card = X.s) :
    ∃ u ∈ X.VV I, ∃ v ∈ X.Sf, u.2 p ≠ 0 ∧ v p = 1 ∧ ∀ q, q ≠ p → u.2 q * v q = 0 := by
  obtain ⟨hne, hdim⟩ := X.lamV_I hI hcard
  have hpS : p ∈ H \ I := Finset.mem_sdiff.2 ⟨hp, hpI⟩
  have hn1 : 1 ≤ finrank L (X.lamV I) := Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.1 h))
  have hnS : finrank L (X.lamV I) ≤ (H \ I).card := by
    have := X.lamV_uniform hI (subset_refl (H \ I))
    rw [X.van_lamV_eq_bot, finrank_bot] at this
    omega
  obtain ⟨Q0, hQ0, hQ0c⟩ := Finset.exists_subset_card_eq (s := (H \ I).erase p) (n := finrank L (X.lamV I) - 1)
    (by rw [Finset.card_erase_of_mem hpS]; omega)
  have hQ0S : Q0 ⊆ H \ I := hQ0.trans (Finset.erase_subset p _)
  have hpQ0 : p ∉ Q0 := fun h => by simpa using hQ0 h
  have hu1 := X.lamV_uniform hI hQ0S
  have hu2 := X.lamV_uniform hI (Finset.insert_subset hpS hQ0S)
  rw [hQ0c, min_eq_left (by omega)] at hu1
  rw [Finset.card_insert_of_notMem hpQ0, hQ0c, min_eq_left (by omega)] at hu2
  have hbot : van (X.lamV I) (insert p Q0) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hne0 : van (X.lamV I) Q0 ≠ ⊥ := fun h => by rw [h, finrank_bot] at hu1; omega
  obtain ⟨Λ, hΛ, hΛ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
  have hΛp : Λ p ≠ 0 := by
    intro h
    apply hΛ0
    have : Λ ∈ van (X.lamV I) (insert p Q0) := mem_van.2 ⟨(mem_van.1 hΛ).1, fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact h
      · exact (mem_van.1 hΛ).2 q hq⟩
    rw [hbot] at this; exact (Submodule.mem_bot L).1 this
  obtain ⟨G, hG⟩ := (X.mem_lamV).1 (mem_van.1 hΛ).1
  have hQsub : (H \ I) \ Q0 ⊆ H := (Finset.sdiff_subset).trans (Finset.sdiff_subset)
  have hQc : ((H \ I) \ Q0).card = (H \ I).card - (finrank L (X.lamV I) - 1) := by
    rw [Finset.card_sdiff_of_subset hQ0S, hQ0c]
  obtain ⟨v, hv, hvp, hv0⟩ := X.sep _ hQsub (by rw [hQc]; omega) p
    (Finset.mem_sdiff.2 ⟨hpS, hpQ0⟩)
  refine ⟨(G, Λ), hG, v, hv, hΛp, hvp, fun q hqp => ?_⟩
  show Λ q * v q = 0
  by_cases hqS : q ∈ H \ I
  · by_cases hqQ0 : q ∈ Q0
    · rw [(mem_van.1 hΛ).2 q hqQ0, zero_mul]
    · rw [hv0 q (Finset.mem_sdiff.2 ⟨hqS, hqQ0⟩) hqp, mul_zero]
  · rw [X.lamV_supp (mem_van.1 hΛ).1 hqS, zero_mul]

/-- The pairing identity for `v₁ ∈ S(-l)`, `j ∈ I` (eq. (s8-edge1)). -/
theorem edge1 {I : Finset Γ} {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.VV I)
    {j l : Γ} (hj : j ∈ I) (hl : l ∈ H) {v1 : Γ → L} (hv1 : v1 ∈ X.Sf) (hv1l : v1 l = 0) :
    ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v1 q * u.1 q / X.F.a q =
      ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * v1 q) +
        u.2 l * (X.xi l (X.F.b j) * X.xi l v1) := by
  have huU := X.VV_le_UU I hu
  have h := ((X.mem_VV).1 hu).2 j hj _ (gen_mem_Dh X.F hl hv1 hv1l)
  rw [Ct_apply, sub_eq_zero] at h
  have e1 : ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v1 q * u.1 q / X.F.a q =
      ∑ q ∈ Hᶜ, (X.F.b l * v1) q * (X.F.b j q * u.1 q) / X.F.a q :=
    Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  rw [e1, h, sum_lam_congr huU (ψ := fun q => X.xi q (X.F.b j) * X.xi q (X.F.b l) * v1 q +
    if q = l then X.xi q (X.F.b j) * X.xi q v1 else 0) ?_]
  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  intro q hq _
  rw [X.Θ_mul q (X.F.b_mem l) (X.Sf_le hv1), X.F.b_eval l hl q hq]
  split_ifs <;> ring

/-- **Lemma `s8-edge`**, eq. (40). -/
theorem edge {p : Γ} {I : Finset Γ} (hI : I ⊆ H) {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.VV I)
    {v : Γ → L} (hv : v ∈ X.Sf) (hsep : ∀ q, q ≠ p → u.2 q * v q = 0)
    {j l : Γ} (hj : j ∈ I) (hl : l ∈ H) (hlj : l ≠ j) (hlp : l ≠ p) :
    ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v q * u.1 q / X.F.a q =
      ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * v q) +
        u.2 l * (X.xi l (X.F.b j) * X.xi l v) - X.xi l (X.F.b j) * v l * u.1 l := by
  have huU := X.VV_le_UU I hu
  by_cases hvl : v l = 0
  · rw [X.edge1 hu hj hl hv hvl, hvl]; ring
  have hlaml : u.2 l = 0 := (mul_eq_zero.1 (hsep l hlp)).resolve_right hvl
  have hjH := hI hj
  obtain ⟨v0, hv0, hv0j, hv0l, hbx⟩ := X.K_nz j hjH l hl hlj.symm
  obtain ⟨v0', hv0', hbw⟩ := X.F.mem_aW.1 hbx
  -- the partner identity (s7-partner)
  have hpart : ∀ q ∈ H, q ≠ j → v0' q = X.xi q (X.F.b j) * v0 q := by
    intro q hq hqj
    have h := congrArg (X.Θ q) hbw
    rw [X.Θ_mul q X.F.a_mem hv0', X.Θ_mul q (X.F.b_mem j) (X.Sf_le hv0), X.xi_a hq,
      X.F.a_van q hq, X.F.b_other hjH hq hqj] at h
    linear_combination h
  -- the identity for `v₀`
  have hT0 : ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v0 q * u.1 q / X.F.a q =
      ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * v0 q) -
        X.xi l (X.F.b j) * u.1 l := by
    have e1 : ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v0 q * u.1 q / X.F.a q =
        ∑ q ∈ Hᶜ, u.1 q * (X.F.b l * v0') q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have haq := X.F.a_ne q (Finset.mem_compl.1 hq)
      have h := congrFun hbw q
      simp only [Pi.mul_apply] at h ⊢
      field_simp
      linear_combination (-(X.F.b l q * u.1 q)) * h
    have e2 := Finset.sum_compl_add_sum H (fun q => u.1 q * (X.F.b l * v0') q)
    rw [huU.2.2 _ (by rw [pow_two]; exact Submodule.mul_mem_mul (X.F.b_mem l) hv0')] at e2
    have e3 : ∑ q ∈ H, u.1 q * (X.F.b l * v0') q = u.1 l * v0' l := by
      rw [Finset.sum_eq_single l (fun q hq hql => by
        simp [X.F.b_other hl hq hql]) (fun h => absurd hl h)]
      simp [X.F.b_self hl]
    rw [e1, eq_sub_of_add_eq e2, e3, hpart l hl hlj, hv0l, mul_one]
    rw [sum_lam_congr huU (ψ := fun q => X.xi q (X.F.b j) * X.xi q (X.F.b l) * v0 q +
      if q = l then X.xi q v0' else 0) ?_]
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hlaml, zero_mul, add_zero]
      ring
    intro q hq hqI
    have hqj : q ≠ j := fun h => hqI (h ▸ hj)
    rw [X.Θ_mul q (X.F.b_mem l) hv0', hpart q hq hqj, X.F.b_eval l hl q hq]
    split_ifs <;> ring
  -- `v = v₁ + v(l) v₀` with `v₁ ∈ S(-l)`
  have hv1 : v - v l • v0 ∈ X.Sf := X.Sf.sub_mem hv (X.Sf.smul_mem _ hv0)
  have hv1l : (v - v l • v0) l = 0 := by simp [hv0l]
  have h1 := X.edge1 hu hj hl hv1 hv1l
  have eT : ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v q * u.1 q / X.F.a q =
      ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * (v - v l • v0) q * u.1 q / X.F.a q +
        v l * ∑ q ∈ Hᶜ, X.F.b j q * X.F.b l q * v0 q * u.1 q / X.F.a q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have eS : ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * v q) =
      ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * (v - v l • v0) q) +
        v l * ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b l) * v0 q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [eT, eS, h1, hT0, hlaml]
  ring

end Inp

end U8

end Castelnuovo.Q.Sec
