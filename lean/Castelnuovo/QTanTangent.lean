import Castelnuovo.QTanUniform

/-!
# Theorem Q: tangent vectors from functionals killing `V ⊓ V²`

Let `V = W(-p)`. A functional `ξ ∈ W^∨` that kills `V ⊓ V²` is tangent at `p`: the derivative
`deriv ξ p` factors as `ξ ∘ Λ + 2 ξ(1) · EE`, where `Λ(a ⊗ b) = a(p) b + b(p) a - 2 a(p) b(p) 1`
maps `I₂` into `V ⊓ V²` and `EE(a ⊗ b) = a(p) b(p)` kills `I₂`.
If moreover such a `ξ` is independent of `ev_p`, then the tangent space is exactly
`2`-dimensional and `dim V² = h - 2`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module TensorProduct

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

section Lambda

variable (W : Submodule L (Γ → L)) (hW : (1 : Γ → L) ∈ W) (p : Γ)

/-- The bilinear map `(a, b) ↦ a(p) b + b(p) a - 2 a(p) b(p) 1`. -/
noncomputable def lamB : W →ₗ[L] W →ₗ[L] W :=
  LinearMap.mk₂ L
    (fun a b => (ev W p a) • b + (ev W p b) • a - (2 * ev W p a * ev W p b) • (⟨1, hW⟩ : W))
    (by intro a a' b; apply Subtype.ext; funext q; simp [ev]; ring)
    (by intro c a b; apply Subtype.ext; funext q; simp [ev]; ring)
    (by intro a b b'; apply Subtype.ext; funext q; simp [ev]; ring)
    (by intro c a b; apply Subtype.ext; funext q; simp [ev]; ring)

/-- `Λ : W ⊗ W → W`. -/
noncomputable def lam : W ⊗[L] W →ₗ[L] W := TensorProduct.lift (lamB W hW p)

theorem lam_tmul (a b : W) :
    lam W hW p (a ⊗ₜ b) =
      (ev W p a) • b + (ev W p b) • a - (2 * ev W p a * ev W p b) • (⟨1, hW⟩ : W) := by
  simp [lam, lamB]

/-- `EE(a ⊗ b) = a(p) b(p)`. -/
noncomputable def EE : W ⊗[L] W →ₗ[L] L :=
  TensorProduct.lift ((LinearMap.mul L L).compl₁₂ (ev W p) (ev W p))

theorem EE_eq : EE W p = (LinearMap.proj p).comp (mulMap W) := by
  apply TensorProduct.ext'; intro a b; simp [EE, mulMap, ev]

theorem deriv_eq_lam (ξ : Module.Dual L W) :
    deriv W ξ p = ξ.comp (lam W hW p) + (2 * ξ ⟨1, hW⟩) • EE W p := by
  apply TensorProduct.ext'; intro a b
  simp only [deriv, LinearMap.add_apply, LinearMap.comp_apply, lam_tmul, LinearMap.smul_apply,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', EE, map_add, map_sub,
    map_smul, smul_eq_mul]
  ring

theorem ev_lam : (ev W p).comp (lam W hW p) = 0 := by
  apply TensorProduct.ext'; intro a b
  simp only [LinearMap.comp_apply, lam_tmul, map_add, map_sub, map_smul, smul_eq_mul,
    LinearMap.zero_apply]
  have h1 : ev W p (⟨1, hW⟩ : W) = 1 := by simp [ev]
  rw [h1]; ring

/-- `P : W → V`, `w ↦ w - w(p) 1`. -/
noncomputable def proj0 : W →ₗ[L] van W {p} where
  toFun a := ⟨(a : Γ → L) - (a : Γ → L) p • 1,
    mem_van.2 ⟨W.sub_mem a.2 (W.smul_mem _ hW), by simp⟩⟩
  map_add' a b := by apply Subtype.ext; funext q; simp; ring
  map_smul' c a := by apply Subtype.ext; funext q; simp; ring

theorem lam_identity :
    W.subtype.comp (lam W hW p) =
      mulMap W - (mulMap (van W {p})).comp (TensorProduct.map (proj0 W hW p) (proj0 W hW p))
        - (EE W p).smulRight (1 : Γ → L) := by
  apply TensorProduct.ext'; intro a b; funext q
  simp [lam_tmul, mulMap, EE, ev, proj0]
  ring

theorem mulMap_mem_sq (V : Submodule L (Γ → L)) (G : V ⊗[L] V) : mulMap V G ∈ V ^ 2 := by
  induction G using TensorProduct.inductionOn with
  | tmul a b => rw [sq]; simpa [mulMap] using Submodule.mul_mem_mul a.2 b.2
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem EE_of_mem_I2 {G : W ⊗[L] W} (hG : G ∈ I2 W) : EE W p G = 0 := by
  have hG' : mulMap W G = 0 := LinearMap.mem_ker.1 hG
  rw [EE_eq]; simp [hG']

theorem lam_mem {G : W ⊗[L] W} (hG : G ∈ I2 W) :
    ((lam W hW p G : W) : Γ → L) ∈ van W {p} ⊓ (van W {p}) ^ 2 := by
  have hG' : mulMap W G = 0 := LinearMap.mem_ker.1 hG
  have hE : EE W p G = 0 := EE_of_mem_I2 W p hG
  refine Submodule.mem_inf.2 ⟨mem_van.2 ⟨(lam W hW p G).2, ?_⟩, ?_⟩
  · intro q hq
    rw [Finset.mem_singleton.1 hq]
    have := LinearMap.congr_fun (ev_lam W hW p) G
    simpa [ev] using this
  · have := LinearMap.congr_fun (lam_identity W hW p) G
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Submodule.subtype_apply, hG', hE,
      LinearMap.smulRight_apply, zero_smul, sub_zero, zero_sub] at this
    rw [this]; exact Submodule.neg_mem _ (mulMap_mem_sq _ _)

end Lambda

theorem Setting.tangent_of_kill (S : Setting L Γ) (p : Γ) (ξ : Module.Dual L S.W)
    (hξ : ∀ x : S.W, (x : Γ → L) ∈ van S.W {p} ⊓ (van S.W {p}) ^ 2 → ξ x = 0) :
    ξ ∈ tangent S.W p := by
  show ∀ G ∈ I2 S.W, deriv S.W ξ p G = 0
  intro G hG
  rw [deriv_eq_lam S.W S.one_mem p ξ, LinearMap.add_apply, LinearMap.comp_apply,
    hξ _ (lam_mem S.W S.one_mem p hG), LinearMap.smul_apply, EE_of_mem_I2 S.W p hG]
  simp

theorem Setting.tangentMain_of_xi (S : Setting L Γ) (hS : S.Standing) (p : Γ)
    (ξ : Module.Dual L S.W)
    (hξ : ∀ x : S.W, (x : Γ → L) ∈ van S.W {p} ⊓ (van S.W {p}) ^ 2 → ξ x = 0)
    (ha : ∃ x : S.W, (x : Γ → L) p = 0 ∧ ξ x ≠ 0) :
    Module.finrank L (tangent S.W p) = 2 ∧
      Module.finrank L ↥((van S.W {p}) ^ 2) = S.h - 2 := by
  set V := van S.W {p} with hV
  set K : Submodule L S.W := (V ⊓ V ^ 2).comap S.W.subtype with hK
  have hAnn : K.dualAnnihilator ≤ tangent S.W p := by
    intro η hη
    apply S.tangent_of_kill p η
    intro x hx
    exact (Submodule.mem_dualAnnihilator _).1 hη x hx
  have hVp : ∀ f ∈ V, f p = 0 := fun f hf => (mem_van.1 hf).2 p (Finset.mem_singleton_self p)
  have hev : ev S.W p ∈ K.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]; intro x hx
    exact hVp _ (Submodule.mem_inf.1 hx).1
  have hξK : ξ ∈ K.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 (fun x hx => hξ x hx)
  obtain ⟨x0, hx0p, hx0⟩ := ha
  have hli : LinearIndependent L ![ev S.W p, ξ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := LinearMap.congr_fun hst x0
    have h2 := LinearMap.congr_fun hst ⟨1, S.one_mem⟩
    have he1 : ev S.W p x0 = 0 := hx0p
    have he2 : ev S.W p (⟨1, S.one_mem⟩ : S.W) = 1 := by simp [ev]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      he1, he2, mul_zero, zero_add, mul_one] at h1 h2
    have ht : t = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hx0
    subst ht
    simp at h2
    exact ⟨h2, rfl⟩
  have h2le : 2 ≤ finrank L K.dualAnnihilator := by
    have hspan : Submodule.span L (Set.range ![ev S.W p, ξ]) ≤ K.dualAnnihilator := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · exact hev
      · exact hξK
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at this
    simpa using this
  have hT := hS.tau p
  have hTge := Submodule.finrank_mono hAnn
  have hAnn2 : finrank L K.dualAnnihilator = 2 := by omega
  refine ⟨by omega, ?_⟩
  have hKdim : finrank L K = S.r - 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq K
    rw [S.finrank_W, hAnn2] at this; omega
  have hVle : V ⊓ V ^ 2 ≤ S.W := inf_le_left.trans (van_le _ _)
  have hinf : finrank L ↥(V ⊓ V ^ 2) = S.r - 1 := by
    rw [← hKdim]; exact (Submodule.comapSubtypeEquivOfLe hVle).finrank_eq.symm
  have hVr : finrank L V = S.r := by rw [hV, S.finrank_van_W]; simp
  have hV2 : V ^ 2 ≤ van (S.W ^ 2) {p} := by
    rw [show V ^ 2 = V * V from sq V, Submodule.mul_le]
    intro m hm n hn
    refine mem_van.2 ⟨S.mul_mem_W2 (van_le _ _ hm) (van_le _ _ hn), ?_⟩
    intro q hq; rw [Finset.mem_singleton.1 hq]; simp [hVp m hm]
  have hV1 : V ≤ van (S.W ^ 2) {p} := van_mono S.W_le_W2 _
  have hup : finrank L ↥(V ⊔ V ^ 2) ≤ S.h - 1 := by
    have := Submodule.finrank_mono (sup_le hV1 hV2)
    rw [S.finrank_van_W2] at this; simpa using this
  have hW2 : S.W ^ 2 ≤ (V ⊔ V ^ 2) ⊔ Submodule.span L {(1 : Γ → L)} := by
    rw [show S.W ^ 2 = S.W * S.W from sq S.W, Submodule.mul_le]
    intro a ha b hb
    have ha' : a - a p • (1 : Γ → L) ∈ V :=
      mem_van.2 ⟨S.W.sub_mem ha (S.W.smul_mem _ S.one_mem), by simp⟩
    have hb' : b - b p • (1 : Γ → L) ∈ V :=
      mem_van.2 ⟨S.W.sub_mem hb (S.W.smul_mem _ S.one_mem), by simp⟩
    have heq : a * b = ((a p • (b - b p • (1 : Γ → L)) + b p • (a - a p • (1 : Γ → L)))
        + (a - a p • (1 : Γ → L)) * (b - b p • (1 : Γ → L))) + (a p * b p) • (1 : Γ → L) := by
      funext q; simp; ring
    rw [heq]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))) (Submodule.mem_sup_right ?_)
    · exact V.add_mem (V.smul_mem _ hb') (V.smul_mem _ ha')
    · rw [sq]; exact Submodule.mul_mem_mul ha' hb'
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hlow : S.h ≤ finrank L ↥(V ⊔ V ^ 2) + 1 := by
    have h1 := Submodule.finrank_mono hW2
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V ⊔ V ^ 2)
      (Submodule.span L {(1 : Γ → L)})
    have h3 : finrank L (Submodule.span L {(1 : Γ → L)}) ≤ 1 :=
      le_trans (finrank_span_le_card {(1 : Γ → L)}) (by simp)
    rw [S.finrank_W2_h] at h1
    omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (V ^ 2)
  have hr := hS.three_le_r
  have hh : S.h = 2 * S.r + 1 + S.γ := rfl
  omega

end Castelnuovo.Q
