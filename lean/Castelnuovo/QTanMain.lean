import Castelnuovo.QTanConvex
import Castelnuovo.QTanTangent

/-!
# Theorem Q: Proposition `s4-main` (eq:14)

Source: `sec4.tex`, the proof of Proposition `s4-main`, with §2 (`ξ_p`) and §4.1–4.2.

Fix a frame `H ∋ p`. The direction `ξ_p` is the functional
`ξ_p(w) = coefA(w) + ∑_{l ∈ H - p} w(l) ρ(p, l)`, so `ξ_p(a) = 1` and `ξ_p(b_l) = ρ(p, l)`.
For `T ⊆ H` with `p ∈ T`, the image of `Q_T` under the map `G ↦ Λ G` of `QTanTangent` lies in
`Λ_T = W(-T) ∩ W(-T) W(-p)`. We show by descending induction on `|T|` that `ξ_p` kills `Λ_T`;
for `T = {p}` this is `ξ_p(W(-p) ∩ W(-p)²) = 0`, which gives (eq:14).

Deviation from the paper: all sets `T` are taken inside one frame `H ∋ p`, so the gluing of
§2.3 is not needed, and `ξ_p` is written down explicitly.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Frame

variable (F : Frame L Γ)

/-- `ξ_p`, normalized by `ξ_p(a) = 1`. -/
noncomputable def xi (p : Γ) : (Γ → L) →ₗ[L] L :=
  F.coefA + ∑ l ∈ F.H.erase p, F.ρ p l • (LinearMap.proj l : (Γ → L) →ₗ[L] L)

theorem xi_apply (p : Γ) (f : Γ → L) :
    F.xi p f = F.coefA f + ∑ l ∈ F.H.erase p, f l * F.ρ p l := by
  simp only [xi, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem coefA_a : F.coefA F.a = 1 := by
  rw [coefA_apply, Finset.sum_eq_zero fun l hl => by rw [F.a_H hl, mul_zero], sub_zero,
    inv_mul_cancel₀ (F.a_ne F.q0_out)]

theorem xi_a (p : Γ) : F.xi p F.a = 1 := by
  rw [xi_apply, F.coefA_a, Finset.sum_eq_zero fun l hl => by
    rw [F.a_H (Finset.mem_of_mem_erase hl), zero_mul], add_zero]

/-- `Λ_T = W(-T) ∩ W(-T) W(-p)`. -/
def Lam (p : Γ) (T : Finset Γ) : Submodule L (Γ → L) :=
  van F.S.W T ⊓ (van F.S.W T * van F.S.W {p})

/-- The step of §4.2: under the containment of Lemma `s4-19`,
`Λ_T ⊆ Λ_{T+j} + Λ_{T+l}`. -/
theorem step {p : Γ} {T : Finset Γ} (hpT : p ∈ T) {j l : Γ}
    (hjlT : insert j (insert l T) ⊆ F.H) (hjT : j ∉ T) (hlT : l ∉ T) (hjl : j ≠ l)
    (hC : F.Contain T j l) : F.Lam p T ≤ F.Lam p (insert j T) ⊔ F.Lam p (insert l T) := by
  have hT : T ⊆ F.H := fun x hx => hjlT (by simp [hx])
  have hj : j ∈ F.H := hjlT (by simp)
  have hl : l ∈ F.H := hjlT (by simp)
  have hp : p ∈ F.H := hT hpT
  have hpj : p ≠ j := fun e => hjT (e ▸ hpT)
  have hpl : p ≠ l := fun e => hlT (e ▸ hpT)
  have hU := F.van_sup hjlT hjT hlT hjl
  have hUV : van F.S.W T * van F.S.W {p} =
      van F.S.W (insert j T) * van F.S.W {p} ⊔ van F.S.W (insert l T) * van F.S.W {p} := by
    rw [← hU, Submodule.sup_mul]
  have hVW : van F.S.W {p} ≤ F.S.W := van_le _ _
  have hsubj : insert j T ⊆ insert j (insert l T) :=
    Finset.insert_subset_insert j (Finset.subset_insert l T)
  have hsubl : insert l T ⊆ insert j (insert l T) := Finset.subset_insert j _
  have hmulle : ∀ {A B : Finset Γ}, A ⊆ B → van F.S.W B * van F.S.W {p} ≤
      van F.S.W A * van F.S.W {p} := fun h =>
    Submodule.mul_le.2 fun u hu v hv => Submodule.mul_mem_mul (van_anti _ h hu) hv
  have hbV : ∀ {m : Γ}, m ∈ F.H → m ≠ p → F.b m ∈ van F.S.W {p} := fun hm hmp =>
    F.b_mem_van (Finset.singleton_subset_iff.2 hp) hm (by simp [hmp])
  -- the containment, in the form used below
  have hC' : F.S.PP (insert j T) ⊓ F.S.PP (insert l T) ≤ van F.S.W (insert j (insert l T)) ⊔
      (van F.S.W (insert j T) * van F.S.W {p} ⊓ van F.S.W (insert l T) * van F.S.W {p}) := by
    refine hC.trans (sup_le ?_ ?_)
    · refine Submodule.mul_le.2 fun u hu w hw => ?_
      have hw' : w - w p • (1 : Γ → L) ∈ van F.S.W {p} :=
        mem_van.2 ⟨F.S.W.sub_mem hw (F.S.W.smul_mem _ F.S.one_mem_W), fun q hq => by
          rw [Finset.mem_singleton.1 hq]; simp⟩
      have e : u * w = w p • u + u * (w - w p • (1 : Γ → L)) := by
        ext q; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          Pi.one_apply, smul_eq_mul]; ring
      rw [e]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hu))
        (Submodule.mem_sup_right ⟨hmulle hsubj (Submodule.mul_mem_mul hu hw'),
          hmulle hsubl (Submodule.mul_mem_mul hu hw')⟩)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.mem_sup_right ⟨?_, ?_⟩
      · rw [mul_comm (F.b j)]
        exact Submodule.mul_mem_mul (F.b_mem_van (Finset.insert_subset hj hT) hl
          (by simp [Ne.symm hjl, hlT])) (hbV hj (Ne.symm hpj))
      · exact Submodule.mul_mem_mul (F.b_mem_van (Finset.insert_subset hl hT) hj
          (by simp [hjl, hjT])) (hbV hl (Ne.symm hpl))
  have hUP : ∀ {A : Finset Γ}, van F.S.W A ≤ F.S.PP A := fun {A} u hu => by
    have := Submodule.mul_mem_mul hu F.S.one_mem_W
    rwa [mul_one] at this
  have hUVP : ∀ {A : Finset Γ}, van F.S.W A * van F.S.W {p} ≤ F.S.PP A := fun {A} =>
    Submodule.mul_le.2 fun u hu v hv => Submodule.mul_mem_mul hu (hVW hv)
  rintro x ⟨hxU, hxUV⟩
  rw [← hU] at hxU
  rw [hUV] at hxUV
  obtain ⟨α, hα, β, hβ, rfl⟩ := Submodule.mem_sup.1 hxU
  obtain ⟨lj, hlj, ll, hll, hsum⟩ := Submodule.mem_sup.1 hxUV
  have hδj : α - lj ∈ F.S.PP (insert j T) := Submodule.sub_mem _ (hUP hα) (hUVP hlj)
  have hδl : α - lj ∈ F.S.PP (insert l T) := by
    have e : α - lj = ll - β := by linear_combination -hsum
    rw [e]; exact Submodule.sub_mem _ (hUVP hll) (hUP hβ)
  obtain ⟨μ, hμ, ν, hν, hδ⟩ := Submodule.mem_sup.1 (hC' ⟨hδj, hδl⟩)
  refine Submodule.mem_sup.2 ⟨α - μ, ⟨?_, ?_⟩, β + μ, ⟨?_, ?_⟩, by ring⟩
  · exact Submodule.sub_mem _ hα (van_anti _ hsubj hμ)
  · have e : α - μ = lj + ν := by linear_combination -hδ
    rw [e]; exact Submodule.add_mem _ hlj hν.1
  · exact Submodule.add_mem _ hβ (van_anti _ hsubl hμ)
  · have e : β + μ = ll - ν := by linear_combination hδ - hsum
    rw [e]; exact Submodule.sub_mem _ hll hν.2

/-- Expansion of an element of `W(-T)`, `T ⊆ H`. -/
theorem expand_van {T : Finset Γ} (hT : T ⊆ F.H) {u : Γ → L} (hu : u ∈ van F.S.W T) :
    u = F.coefA u • F.a + ∑ l ∈ F.H \ T, u l • F.b l := by
  conv_lhs => rw [F.expand (mem_van.1 hu).1]
  congr 1
  refine (Finset.sum_subset Finset.sdiff_subset fun l hl hl' => ?_).symm
  have : l ∈ T := by
    by_contra h; exact hl' (Finset.mem_sdiff.2 ⟨hl, h⟩)
  rw [(mem_van.1 hu).2 l this, zero_smul]

/-- From the relation form of §4.1 to `ξ_p(Λ_T) = 0`. -/
theorem bridge {p : Γ} {T : Finset Γ} (hT : T ⊆ F.H) (hpT : p ∈ T)
    (hrel : ∀ w₀ : Γ → L, w₀ ∈ F.S.W → ∀ w : Γ → Γ → L, (∀ j ∈ F.H \ T, w j ∈ F.S.W) →
      F.a * w₀ + ∑ j ∈ F.H \ T, F.b j * w j = 0 →
      w₀ p + ∑ j ∈ F.H \ T, w j p * F.ρ p j = 0) :
    ∀ x ∈ F.Lam p T, F.xi p x = 0 := by
  rintro x ⟨hxU, hxUV⟩
  set I := F.H \ T with hI
  have hVW : van F.S.W {p} ≤ F.S.W := van_le _ _
  -- elements of `W(-T) W(-p)`
  have hrep : ∃ v₀ ∈ van F.S.W {p}, ∃ v : Γ → Γ → L, (∀ j ∈ I, v j ∈ van F.S.W {p}) ∧
      x = F.a * v₀ + ∑ j ∈ I, F.b j * v j := by
    refine Submodule.mul_induction_on hxUV (fun u hu v hv => ?_) (fun y z hy hz => ?_)
    · refine ⟨F.coefA u • v, Submodule.smul_mem _ _ hv, fun j => u j • v,
        fun j _ => Submodule.smul_mem _ _ hv, ?_⟩
      conv_lhs => rw [F.expand_van hT hu]
      rw [add_mul, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm]
    · obtain ⟨v₀, hv₀, v, hv, rfl⟩ := hy
      obtain ⟨v₀', hv₀', v', hv', rfl⟩ := hz
      refine ⟨v₀ + v₀', Submodule.add_mem _ hv₀ hv₀', fun j => v j + v' j,
        fun j hj => Submodule.add_mem _ (hv j hj) (hv' j hj), ?_⟩
      rw [mul_add, Finset.sum_congr rfl fun j _ => mul_add (F.b j) (v j) (v' j),
        Finset.sum_add_distrib]
      ring
  obtain ⟨v₀, hv₀, v, hv, hx1⟩ := hrep
  have hx2 := F.expand_van hT hxU
  set w₀ := v₀ - F.coefA x • (1 : Γ → L) with hw₀
  set w : Γ → Γ → L := fun j => v j - x j • (1 : Γ → L) with hw
  have hw₀W : w₀ ∈ F.S.W := F.S.W.sub_mem (hVW hv₀) (F.S.W.smul_mem _ F.S.one_mem_W)
  have hwW : ∀ j ∈ I, w j ∈ F.S.W := fun j hj =>
    F.S.W.sub_mem (hVW (hv j hj)) (F.S.W.smul_mem _ F.S.one_mem_W)
  have hrel0 : F.a * w₀ + ∑ j ∈ I, F.b j * w j = 0 := by
    have e : F.a * w₀ + ∑ j ∈ I, F.b j * w j =
        (F.a * v₀ + ∑ j ∈ I, F.b j * v j) - (F.coefA x • F.a + ∑ j ∈ I, x j • F.b j) := by
      simp only [hw₀, hw, mul_sub, Finset.sum_sub_distrib, mul_smul_comm, mul_one]
      abel
    rw [e, ← hx1, ← hx2, sub_self]
  have h := hrel w₀ hw₀W w hwW hrel0
  have hv₀p : v₀ p = 0 := (mem_van.1 hv₀).2 p (Finset.mem_singleton_self p)
  have e1 : w₀ p = -F.coefA x := by simp [hw₀, hv₀p]
  have e2 : ∀ j ∈ I, w j p * F.ρ p j = -(x j * F.ρ p j) := fun j hj => by
    have : v j p = 0 := (mem_van.1 (hv j hj)).2 p (Finset.mem_singleton_self p)
    simp [hw, this]
  rw [e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib] at h
  have hsub : I ⊆ F.H.erase p := fun l hl => by
    rw [hI, Finset.mem_sdiff] at hl
    exact Finset.mem_erase.2 ⟨fun e => hl.2 (e ▸ hpT), hl.1⟩
  have e3 : ∑ l ∈ F.H.erase p, x l * F.ρ p l = ∑ l ∈ I, x l * F.ρ p l := by
    refine (Finset.sum_subset hsub fun l hl hl' => ?_).symm
    have : l ∈ T := by
      by_contra h'
      exact hl' (by rw [hI, Finset.mem_sdiff]; exact ⟨Finset.mem_of_mem_erase hl, h'⟩)
    rw [(mem_van.1 hxU).2 l this, zero_mul]
  rw [xi_apply, e3]
  linear_combination -h

/-- The base case `|T| = r - 1` (Proposition `s2-tangent`(a)): a relation `a w₀ + b_i w_i = 0`
forces `w₀(p) + w_i(p) ρ(p, i) = 0`. -/
theorem rel_base {p i : Γ} (hp : p ∈ F.H) (hi : i ∈ F.H) (hpi : p ≠ i) {w₀ wi : Γ → L}
    (hw₀ : w₀ ∈ F.S.W) (hwi : wi ∈ F.S.W) (hrel : F.a * w₀ + F.b i * wi = 0) :
    w₀ p + wi p * F.ρ p i = 0 := by
  have hii : wi i = 0 := by
    have := congrFun hrel i
    simpa [F.a_H hi, F.b_self hi] using this
  have hx : -wi ∈ F.M i :=
    ⟨mem_van.2 ⟨F.S.W.neg_mem hwi, fun q hq => by
      rw [Finset.mem_singleton.1 hq]; simp [hii]⟩, w₀, hw₀, by
        rw [mul_neg]; linear_combination -hrel⟩
  have := F.ratio_M hi hp hpi hx hw₀ (by rw [mul_neg]; linear_combination -hrel)
  rw [this, Pi.neg_apply]
  ring

/-- **The induction of the proof of Proposition `s4-main`.** -/
theorem kill_all {p : Γ} (hp : p ∈ F.H) : ∀ n : ℕ, ∀ T : Finset Γ, T ⊆ F.H → p ∈ T →
    T.card + n + 1 = F.S.r → ∀ x ∈ F.Lam p T, F.xi p x = 0 := by
  intro n
  induction n with
  | zero =>
    intro T hT hpT hc
    obtain ⟨i, hi, hiT⟩ := F.exists_one hT (by omega)
    have hTeq : T = F.H.erase i := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2
        ⟨fun e => hiT (e ▸ hx), hT hx⟩) ?_
      rw [Finset.card_erase_of_mem hi, F.card_H]; omega
    have hI : F.H \ T = {i} := by
      rw [hTeq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, h⟩; by_contra hne; exact h ⟨hne, hx⟩
      · rintro rfl; exact ⟨hi, fun h => h.1 rfl⟩
    refine F.bridge hT hpT fun w₀ hw₀ w hw hrel => ?_
    rw [hI, Finset.sum_singleton] at hrel ⊢
    exact F.rel_base hp hi (fun e => hiT (e ▸ hpT)) hw₀ (hw i (by rw [hI]; simp)) hrel
  | succ n ih =>
    intro T hT hpT hc
    obtain ⟨j, hj, l, hl, hjT, hlT, hjl⟩ := F.exists_two hT (by omega)
    have hjlT : insert j (insert l T) ⊆ F.H :=
      Finset.insert_subset hj (Finset.insert_subset hl hT)
    by_cases hC : F.Contain T j l
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (F.step hpT hjlT hjT hlT hjl hC hx)
      rw [map_add,
        ih (insert j T) (Finset.insert_subset hj hT) (Finset.mem_insert_of_mem hpT)
          (by rw [Finset.card_insert_of_notMem hjT]; omega) y hy,
        ih (insert l T) (Finset.insert_subset hl hT) (Finset.mem_insert_of_mem hpT)
          (by rw [Finset.card_insert_of_notMem hlT]; omega) z hz, add_zero]
    · have hβ : ∀ o ∈ F.H, F.S.r - T.card ≤ F.β o := fun o ho =>
        F.cor20 hjlT hjT hlT hjl hC ho
      have h2 : 1 < T.card := by
        have := hβ p hp; have := F.β_le p; have := F.hγ; omega
      obtain ⟨o, ho, hop⟩ := Finset.exists_mem_ne h2 p
      have hoH := hT ho
      refine F.bridge hT hpT fun w₀ hw₀ w hw hrel => ?_
      have hIsub : F.H \ T ⊆ F.H.erase o := fun x hx => by
        rw [Finset.mem_sdiff] at hx
        exact Finset.mem_erase.2 ⟨fun e => hx.2 (e ▸ ho), hx.1⟩
      have hIcard : (F.H \ T).card ≤ F.β o := by
        rw [Finset.card_sdiff_of_subset hT, F.card_H]; exact hβ o hoH
      exact F.sixteen hoH hIsub hIcard hw₀ hw hrel (Finset.mem_erase.2 ⟨Ne.symm hop, hp⟩)
        (fun h => (Finset.mem_sdiff.1 h).2 hpT)

/-- Proposition `s4-main` at a point of the frame. -/
theorem tangentMain_at {p : Γ} (hp : p ∈ F.H) :
    finrank L (tangent F.S.W p) = 2 ∧ finrank L ↥((van F.S.W {p}) ^ 2) = F.S.h - 2 := by
  have hk := F.kill_all hp (F.S.r - 2) {p} (Finset.singleton_subset_iff.2 hp)
    (Finset.mem_singleton_self p) (by rw [Finset.card_singleton]; have := F.three_le_r; omega)
  refine F.S.tangentMain_of_xi F.hS p ((F.xi p).comp F.S.W.subtype) (fun x hx => ?_)
    ⟨⟨F.a, F.a_W⟩, F.a_H hp, by simp [F.xi_a]⟩
  rw [sq] at hx
  exact hk x hx

end Frame

/-- **Proposition `s4-main`** (eq:14). -/
theorem Setting.tangentMain {L Γ : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Fintype Γ] [DecidableEq Γ] (S : Setting L Γ) (h : S.Standing) : S.TangentMain := by
  intro p
  have hr := h.three_le_r
  have hcardΓ := h.card
  obtain ⟨H₀, hH₀, hc₀⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.erase p) (n := S.r - 1)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega)
  have hpH₀ : p ∉ H₀ := fun hp => by simpa using hH₀ hp
  have hcard : (insert p H₀).card = S.r := by
    rw [Finset.card_insert_of_notMem hpH₀, hc₀]; omega
  exact Frame.tangentMain_at ⟨S, h, insert p H₀, hcard⟩ (Finset.mem_insert_self p H₀)

end Castelnuovo.Q
