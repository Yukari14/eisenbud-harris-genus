import Castelnuovo.QSecU1

/-!
# Theorem Q, §8.2: Lemma `s8-choices` (b) — uniform columns of `λ(𝒱_P)`

A symmetry `g` preserving `W`, `H` and `P` carries `(G, Λ) ∈ 𝒱_P` to
`(g G + h, c⁻¹ g Λ) ∈ 𝒱_P`, where `g a = c a` and `h` is a correction supported on `H - P`
coming from `ξ_{π q} ∘ g = c σ ξ_q + β_q σ ev_q` (the frame comparison of Lemma `s8-choices` (a)).
Hence `λ(𝒱_P)` is stable under `g` and has uniform columns on `H - P`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace U8

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H) {g : Symm L Γ} (hW : g.mapS S.W = S.W) (hH : ∀ x, g.π x ∈ H ↔ x ∈ H)

include hW hH in
/-- `D` is invariant. -/
theorem act_mem_Dh {x : Γ → L} (hx : x ∈ Dh X.F X.Sf H) : g.act x ∈ Dh X.F X.Sf H := by
  have hS := X.inv g hW hH
  obtain ⟨c, -, hc⟩ := X.F.act_a g hW hH X.hs
  suffices Dh X.F X.Sf H ≤ (Dh X.F X.Sf H).comap g.actₛₗ from this hx
  refine Dh_le_of X.F (fun w hw => ?_) (fun l hl v hv hvl => ?_)
  · show g.act (X.F.a * w) ∈ Dh X.F X.Sf H
    rw [act_mul, hc, smul_mul_assoc, ← mul_smul_comm]
    exact aW_le_Dh X.F _ _ (X.F.mem_aW.2 ⟨_, S.W.smul_mem _ (Frame.act_mem_W g hW hw), rfl⟩)
  · show g.act (X.F.b l * v) ∈ Dh X.F X.Sf H
    obtain ⟨cl, hcl⟩ := X.F.act_b g hW hH X.hs hl
    have hgv : g.act v ∈ X.Sf := by rw [← hS]; exact act_mem_mapS g hv
    rw [act_mul, hcl, add_mul, smul_mul_assoc, ← mul_smul_comm]
    refine Submodule.add_mem _ (gen_mem_Dh X.F ((hH l).2 hl) hgv (by rw [act_apply_π, hvl,
      map_zero])) (aW_le_Dh X.F _ _ (X.F.mem_aW.2 ⟨_, S.W.smul_mem _
        (Frame.act_mem_W g hW (X.Sf_le hv)), rfl⟩))

include hW hH in
/-- Frame comparison for the normalized tangent functionals. -/
theorem xi_transport {c : L} (hc0 : c ≠ 0) (hc : g.act X.F.a = c • X.F.a) :
    ∃ β : Γ → L, ∀ p ∈ H, ∀ x ∈ S.W,
      X.xi (g.π p) (g.act x) = c * g.σ (X.xi p x) + β p * g.σ (x p) := by
  have h : ∀ p, ∃ β : L, p ∈ H → ∀ x ∈ S.W,
      X.xi (g.π p) (g.act x) = c * g.σ (X.xi p x) + β * g.σ (x p) := by
    intro p
    by_cases hp : p ∈ H
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    obtain ⟨α, β0, hα, hab⟩ := exists_ab S X.hT X.ξ X.hξ hW p
    have hπp : g.π p ∈ H := (hH p).2 hp
    have hν : X.ν (g.π p) ≠ 0 := X.hξa _ hπp
    have hσα : g.σ α ≠ 0 := by simpa using hα
    -- evaluate at `a`
    have ha := hab ⟨X.F.a, X.F.a_mem⟩
    have hga : gW hW ⟨X.F.a, X.F.a_mem⟩ = c • ⟨X.F.a, X.F.a_mem⟩ :=
      Subtype.ext (by rw [gW_coe, hc]; rfl)
    rw [hga, map_smul, smul_eq_mul, show ((⟨X.F.a, X.F.a_mem⟩ : S.W) : Γ → L) p = 0 from
      X.F.a_van p hp, map_zero, mul_zero, add_zero] at ha
    -- ha : σ (ν p) = σ α * (c * ν (π p))
    refine ⟨-(g.σ β0 / (g.σ α * X.ν (g.π p))), fun _ x hx => ?_⟩
    have h1 := hab ⟨x, hx⟩
    rw [X.xi_spec _ (Frame.act_mem_W g hW hx), X.xi_spec _ hx, map_mul, map_inv₀]
    have e : (⟨g.act x, Frame.act_mem_W g hW hx⟩ : S.W) = gW hW ⟨x, hx⟩ := rfl
    rw [e]
    change g.σ (X.ν p) = g.σ α * (c * X.ν (g.π p)) at ha
    have hνp : g.σ (X.ν p) ≠ 0 := (map_ne_zero _).2 (X.hξa p hp)
    field_simp
    simp only at h1
    rw [ha] at hνp ⊢
    have : X.ξ (g.π p) (gW hW ⟨x, hx⟩) =
        (g.σ (X.ξ p ⟨x, hx⟩) - g.σ β0 * g.σ (x p)) / g.σ α := by
      rw [h1]; field_simp; ring
    rw [this]
    field_simp
    ring
  choose β hβ using h
  exact ⟨β, fun p hp x hx => hβ p hp x hx⟩

include hW in
theorem Θ_transport {c : L} {β : Γ → L}
    (hβ : ∀ p ∈ H, ∀ x ∈ S.W, X.xi (g.π p) (g.act x) = c * g.σ (X.xi p x) + β p * g.σ (x p))
    {p : Γ} (hp : p ∈ H) {f : Γ → L} (hf : f ∈ S.W ^ 2) :
    X.Θ (g.π p) (g.act f) = c * g.σ (X.Θ p f) + 2 * β p * g.σ (f p) := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [act_mul, X.Θ_mul _ (Frame.act_mem_W g hW hx) (Frame.act_mem_W g hW hy),
      X.Θ_mul _ hx hy, hβ p hp x hx, hβ p hp y hy, act_apply_π, act_apply_π, Pi.mul_apply]
    simp only [map_add, map_mul]
    ring
  · rw [act_add, map_add, hx, hy, map_add, map_add, Pi.add_apply, map_add]
    ring

include hH in
/-- Reindexing a sum over `Hᶜ` along `π`. -/
theorem sum_compl_perm (F : Γ → L) : ∑ q ∈ Hᶜ, F q = ∑ q ∈ Hᶜ, F (g.π q) := by
  refine Finset.sum_nbij' g.π.symm g.π (fun q hq => ?_) (fun q hq => ?_) (fun q _ => by simp)
    (fun q _ => by simp) (fun q _ => by simp)
  · rw [Finset.mem_compl] at hq ⊢
    intro h; apply hq; have := (hH _).2 h; simpa using this
  · rw [Finset.mem_compl] at hq ⊢
    intro h; exact hq ((hH q).1 h)

include hW hH in
/-- **Lemma `s8-choices`**: transport of `𝒱_P` along a symmetry preserving `W`, `H`, `P`. -/
theorem VV_transport {P : Finset Γ} (hPH : P ⊆ H) (hP : ∀ x, g.π x ∈ P ↔ x ∈ P)
    {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.VV P) :
    ∃ c : L, c ≠ 0 ∧ ∃ G : Γ → L, (G, c⁻¹ • g.act u.2) ∈ X.VV P := by
  obtain ⟨c, hc0, hc⟩ := X.F.act_a g hW hH X.hs
  obtain ⟨β, hβ⟩ := X.xi_transport hW hH hc0 hc
  have huU := X.VV_le_UU P hu
  have hHs : ∀ q, g.π.symm q ∈ H ↔ q ∈ H := fun q => by
    have := hH (g.π.symm q); simp only [Equiv.apply_symm_apply] at this; exact this.symm
  have hPs : ∀ q, g.π.symm q ∈ P ↔ q ∈ P := fun q => by
    have := hP (g.π.symm q); simp only [Equiv.apply_symm_apply] at this; exact this.symm
  have hsd : ∀ q, g.π.symm q ∈ H \ P ↔ q ∈ H \ P := fun q => by
    rw [Finset.mem_sdiff, Finset.mem_sdiff, hHs, hPs]
  set G : Γ → L := g.act u.1 + fun q => 2 * c⁻¹ * β (g.π.symm q) * g.act u.2 q with hGdef
  have hGπ : ∀ q, G (g.π q) = g.σ (u.1 q) + 2 * c⁻¹ * β q * g.σ (u.2 q) := fun q => by
    simp [hGdef]
  refine ⟨c, hc0, G, (X.mem_VV).2 ⟨⟨fun q hq => ?_, fun q hq => ?_, fun f hf => ?_⟩, ?_⟩⟩
  · -- support of `λ`
    simp only [Pi.smul_apply, act_apply, smul_eq_mul]
    rw [lam_zero huU (fun h => hq ((hsd q).1 h)), map_zero, mul_zero]
  · -- `G` vanishes on `P`
    have h1 : g.π.symm q ∈ P := (hPs q).2 hq
    have h2 : g.π.symm q ∉ H \ P := fun h => (Finset.mem_sdiff.1 h).2 h1
    simp only [hGdef, Pi.add_apply, act_apply, g_zero huU h1, lam_zero huU h2, map_zero,
      mul_zero, add_zero]
  · -- the integrated identity
    obtain ⟨f0, hf0, rfl⟩ : ∃ f0 ∈ S.W ^ 2, g.act f0 = f :=
      ⟨(Sec.inv g).act f, by
        rw [← Setting.mapS_W2 S (inv_mapS g hW)]; exact act_mem_mapS _ hf, act_inv_act g f⟩
    conv_lhs => rw [← Equiv.sum_comp g.π]
    conv_rhs => rw [← Equiv.sum_comp g.π]
    simp only [hGπ, act_apply_π, Pi.smul_apply, smul_eq_mul]
    have hσ := congrArg g.σ (huU.2.2 f0 hf0)
    simp only [map_sum, map_mul] at hσ
    calc ∑ q, (g.σ (u.1 q) + 2 * c⁻¹ * β q * g.σ (u.2 q)) * g.σ (f0 q)
        = ∑ q, g.σ (u.1 q) * g.σ (f0 q) + ∑ q, 2 * c⁻¹ * β q * g.σ (u.2 q) * g.σ (f0 q) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q, g.σ (u.2 q) * g.σ (X.Θ q f0) +
            ∑ q, 2 * c⁻¹ * β q * g.σ (u.2 q) * g.σ (f0 q) := by rw [hσ]
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : q ∈ H
          · rw [X.Θ_transport hW hβ hq hf0]
            field_simp
          · rw [lam_zero huU (fun h => hq (Finset.mem_sdiff.1 h).1), map_zero]
            ring
  · -- the conditions `C̃_i ⊥ D`
    intro i hi x hx
    set j := g.π.symm i with hjdef
    have hj : j ∈ P := (hPs i).2 hi
    have hij : i = g.π j := by simp [hjdef]
    set y := (Sec.inv g).act x with hydef
    have hy : y ∈ Dh X.F X.Sf H :=
      X.act_mem_Dh (inv_mapS g hW) (Frame.inv_hH g hH) hx
    have hxy : x = g.act y := (act_inv_act g x).symm
    have hyW2 : y ∈ S.W ^ 2 := mem_W2_of_Dh X.F X.Sf_le subset_rfl hy
    have hyH : ∀ q ∈ H, y q = 0 := fun q hq => van_of_Dh X.F X.Sf_le subset_rfl hy hq
    obtain ⟨cj, hcj⟩ := X.F.act_b g hW hH X.hs (hPH hj)
    have e0 := ((X.mem_VV).1 hu).2 j hj y hy
    rw [Ct_apply] at e0
    rw [hxy, hij, Ct_apply]
    have haπ : ∀ q, X.F.a (g.π q) = c⁻¹ * g.σ (X.F.a q) := fun q => by
      have := congrFun hc (g.π q)
      rw [act_apply_π, Pi.smul_apply, smul_eq_mul] at this
      rw [this]; field_simp
    have hbπ : ∀ q, X.F.b (g.π j) (g.π q) = g.σ (X.F.b j q) - cj * X.F.a (g.π q) := fun q => by
      have := congrFun hcj (g.π q)
      rw [act_apply_π, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    have e1 : ∑ q ∈ Hᶜ, g.act y q * (X.F.b (g.π j) q * G q) / X.F.a q =
        c * g.σ (∑ q ∈ Hᶜ, y q * (X.F.b j q * u.1 q) / X.F.a q) -
          cj * g.σ (∑ q ∈ Hᶜ, y q * u.1 q) := by
      rw [sum_compl_perm hH, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqH : q ∉ H := Finset.mem_compl.1 hq
      have haq : g.σ (X.F.a q) ≠ 0 := (map_ne_zero _).2 (X.F.a_ne q hqH)
      rw [act_apply_π, hGπ, lam_zero huU (fun h => hqH (Finset.mem_sdiff.1 h).1), hbπ, haπ]
      simp only [map_mul, map_div₀, map_zero, mul_zero, add_zero]
      field_simp
    have e2 : ∑ q, (c⁻¹ • g.act u.2) q * (X.xi q (X.F.b (g.π j)) * X.Θ q (g.act y)) =
        c * g.σ (∑ q, u.2 q * (X.xi q (X.F.b j) * X.Θ q y)) -
          cj * g.σ (∑ q, u.2 q * X.Θ q y) := by
      rw [← Equiv.sum_comp g.π, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.smul_apply, act_apply_π, smul_eq_mul]
      by_cases hq : q ∈ H \ P
      · rw [Finset.mem_sdiff] at hq
        have hqj : q ≠ j := fun h => hq.2 (h ▸ hj)
        have hb : X.F.b (g.π j) = g.act (X.F.b j) - cj • X.F.a := by rw [hcj]; abel
        rw [hb, map_sub, map_smul, X.xi_a ((hH q).2 hq.1), hβ q hq.1 _ (X.F.b_mem j),
          X.F.b_other (hPH hj) hq.1 hqj, X.Θ_transport hW hβ hq.1 hyW2, hyH q hq.1]
        simp only [map_mul, map_zero, mul_zero, add_zero, smul_eq_mul, mul_one]
        field_simp
      · rw [lam_zero huU hq]
        simp
    have e3 : ∑ q ∈ Hᶜ, y q * u.1 q = ∑ q, u.2 q * X.Θ q y := by
      rw [sum_compl_of_van (f := fun q => y q * u.1 q) (fun q hq => by simp [hyH q hq]),
        ← huU.2.2 y hyW2]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2, e3]
    have e4 := congrArg g.σ e0
    rw [map_sub, map_zero] at e4
    linear_combination c * e4

/-! ### Uniform columns of `λ(𝒱_P)` -/

/-- `λ(𝒱_P)`. -/
noncomputable def lamV (P : Finset Γ) : Submodule L (Γ → L) :=
  (X.VV P).map (LinearMap.snd L (Γ → L) (Γ → L))

theorem mem_lamV {P : Finset Γ} {Λ : Γ → L} : Λ ∈ X.lamV P ↔ ∃ G, (G, Λ) ∈ X.VV P := by
  simp only [lamV, Submodule.mem_map, LinearMap.snd_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u.1, hu⟩
  · rintro ⟨G, hG⟩; exact ⟨_, hG, rfl⟩

theorem lamV_supp {P : Finset Γ} {Λ : Γ → L} (hΛ : Λ ∈ X.lamV P) {q : Γ} (hq : q ∉ H \ P) :
    Λ q = 0 := by
  obtain ⟨G, hG⟩ := (X.mem_lamV).1 hΛ
  exact lam_zero (X.VV_le_UU P hG) hq

end Inp

section Perm

theorem perm_mem_iff {π : Equiv.Perm Γ} {Y : Finset Γ} (hπ : ∀ x, x ∉ Y → π x = x) (x : Γ) :
    π x ∈ Y ↔ x ∈ Y := by
  by_cases hx : x ∈ Y
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_contra h
    have := hπ (π x) h
    exact h (by rw [π.injective this]; exact hx)
  · rw [hπ x hx]

end Perm

namespace Inp

variable (X : Inp S H)

theorem van_le_van {U U' : Submodule L (Γ → L)} (h : U ≤ U') (Q : Finset Γ) :
    van U Q ≤ van U' Q := inf_le_inf_right _ h

theorem finrank_van_lamV_le {P : Finset Γ} (hPH : P ⊆ H) {π : Equiv.Perm Γ}
    (hπA : π ∈ alternatingGroup Γ) (hπH : ∀ x, π x ∈ H ↔ x ∈ H) (hπP : ∀ x, π x ∈ P ↔ x ∈ P)
    (Q : Finset Γ) :
    finrank L (van (X.lamV P) Q) ≤ finrank L (van (X.lamV P) (Q.map π.toEmbedding)) := by
  obtain ⟨g, hgπ, hgW⟩ := S.full' π hπA
  have hP : ∀ x, g.π x ∈ P ↔ x ∈ P := fun x => by rw [hgπ]; exact hπP x
  have hH : ∀ x, g.π x ∈ H ↔ x ∈ H := fun x => by rw [hgπ]; exact hπH x
  have h1 := mapS_van g (X.lamV P) Q
  have h2 : g.mapS (X.lamV P) ≤ X.lamV P := by
    intro x hx
    obtain ⟨Λ, hΛ, rfl⟩ := (mem_mapS g).1 hx
    obtain ⟨G0, hG0⟩ := (X.mem_lamV).1 hΛ
    obtain ⟨c, hc0, G, hG⟩ := X.VV_transport hgW hH hPH hP hG0
    have h3 : c⁻¹ • g.act Λ ∈ X.lamV P := (X.mem_lamV).2 ⟨G, hG⟩
    have h4 := (X.lamV P).smul_mem c h3
    rwa [smul_smul, mul_inv_cancel₀ hc0, one_smul] at h4
  have h3 := Submodule.finrank_mono (van_le_van h2 (Q.map g.π.toEmbedding))
  rw [← h1, finrank_mapS, hgπ] at h3
  exact h3

theorem van_lamV_eq_bot (P : Finset Γ) : van (X.lamV P) (H \ P) = ⊥ := by
  rw [eq_bot_iff]
  intro Λ hΛ
  rw [mem_van] at hΛ
  rw [Submodule.mem_bot]
  funext q
  by_cases hq : q ∈ H \ P
  · exact hΛ.2 q hq
  · exact X.lamV_supp hΛ.1 hq

/-- **Lemma `s8-choices` (b)**: `λ(𝒱_P)` has uniform columns on `H - P`. -/
theorem lamV_uniform {P : Finset Γ} (hPH : P ⊆ H) {Q : Finset Γ} (hQ : Q ⊆ H \ P) :
    finrank L (X.lamV P) = finrank L (van (X.lamV P) Q) + min Q.card (finrank L (X.lamV P)) := by
  have h := uniform_of_perm' (X.lamV P) (H \ P) H Finset.sdiff_subset
    (S.card_add_two_le (by rw [X.F.card_H])) (fun π hπA hπH hπX hfix Q _ => ?_) hQ
  · rwa [X.van_lamV_eq_bot P, finrank_bot, Nat.sub_zero] at h
  have hπP : ∀ x, π x ∈ P ↔ x ∈ P := fun x => by
    by_cases hx : x ∈ P
    · rw [hfix x (hPH hx) (fun h => (Finset.mem_sdiff.1 h).2 hx)]
    · refine iff_of_false (fun h => ?_) hx
      by_cases hxH : x ∈ H
      · exact (Finset.mem_sdiff.1 ((hπX x).2 (Finset.mem_sdiff.2 ⟨hxH, hx⟩))).2 h
      · exact hxH ((hπH x).1 (hPH h))
  refine le_antisymm ?_ (X.finrank_van_lamV_le hPH hπA hπH hπP Q)
  have hsymm : ∀ {Y : Finset Γ}, (∀ x, π x ∈ Y ↔ x ∈ Y) → ∀ x, π.symm x ∈ Y ↔ x ∈ Y :=
    fun hY x => by rw [← hY (π.symm x), Equiv.apply_symm_apply]
  have := X.finrank_van_lamV_le (π := π.symm) hPH (inv_mem hπA) (hsymm hπH) (hsymm hπP)
    (Q.map π.toEmbedding)
  have e : (Q.map π.toEmbedding).map π.symm.toEmbedding = Q := by
    ext x; simp
  rwa [e] at this

/-- A nonzero `λ(𝒱_P)` has no zero column on `H - P`. -/
theorem exists_lamV_ne {P : Finset Γ} (hPH : P ⊆ H) (hne : X.lamV P ≠ ⊥) {l : Γ}
    (hl : l ∈ H \ P) : ∃ Λ ∈ X.lamV P, Λ l ≠ 0 := by
  by_contra hc
  push_neg at hc
  have h := X.lamV_uniform hPH (Q := {l}) (Finset.singleton_subset_iff.2 hl)
  have h1 : X.lamV P ≤ van (X.lamV P) {l} := fun Λ hΛ =>
    mem_van.2 ⟨hΛ, fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hc Λ hΛ⟩
  have h2 := Submodule.finrank_mono h1
  have h3 : 0 < finrank L (X.lamV P) :=
    Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.1 h))
  rw [Finset.card_singleton] at h
  omega

end Inp

end U8

end Castelnuovo.Q.Sec
