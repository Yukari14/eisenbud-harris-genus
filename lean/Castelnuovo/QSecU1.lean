import Castelnuovo.QSecFrame
import Castelnuovo.QSecDelta
import Castelnuovo.QSecRed

/-!
# Theorem Q, §8.2: the spaces `𝒰_P`, `𝒱_P` and the maps `C̃_i`

Helper file for `QSecU.lean`. Since `Sec8Input` lives in `QSecU.lean`, the inputs are copied
here into the structure `U8.Inp` (same fields, with copies `U8.Dh`, `U8.YI` of `Frame.Dh`,
`Frame.YI`, which are definitionally equal to the originals).

* abstract dimension lemmas (rank–nullity on subspaces, annihilator counting);
* normalized tangent functionals `xi q` (extended to `L^Γ`, `xi q a = 1` for `q ∈ H`),
  the functions `ϑ_q` (`th`) of Lemma `s8-t` and `Θ_q f = ∑_Γ ϑ_q f`;
* `UU P` (`𝒰_P`, in the integrated form (s8-int)), `Ct i x u` (the pairing `(x, C̃_i u)`),
  `VV P` (`𝒱_P`);
* Lemma `s8-welldef` (b), (c), (d).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-! ### Abstract dimension lemmas -/

section Abstract

variable {M N : Type*} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
  [AddCommGroup N] [Module L N] [FiniteDimensional L N]

theorem finrank_map_add_inf_ker (f : M →ₗ[L] N) (U : Submodule L M) :
    finrank L (U.map f) + finrank L ↥(U ⊓ LinearMap.ker f) = finrank L U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : finrank L ↥((LinearMap.ker f).comap U.subtype) = finrank L ↥(U ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  omega

/-- Codimension of a preimage. -/
theorem finrank_comap_codim (f : M →ₗ[L] N) (U : Submodule L M) (B : Submodule L N) :
    finrank L U + finrank L B ≤
      finrank L ↥(U ⊓ B.comap f) + finrank L ↥(U.map f ⊔ B) := by
  have h1 := finrank_map_add_inf_ker f U
  have h2 := finrank_map_add_inf_ker f (U ⊓ B.comap f)
  have e1 : (U ⊓ B.comap f).map f = U.map f ⊓ B := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact ⟨Submodule.mem_map_of_mem hx.1, hx.2⟩
    · rintro y ⟨hy1, hy2⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy1
      exact Submodule.mem_map_of_mem ⟨hx, hy2⟩
  have e2 : U ⊓ B.comap f ⊓ LinearMap.ker f = U ⊓ LinearMap.ker f := by
    apply le_antisymm
    · exact inf_le_inf_right _ inf_le_left
    · intro x hx
      refine ⟨⟨hx.1, ?_⟩, hx.2⟩
      show f x ∈ B
      rw [LinearMap.mem_ker.1 hx.2]; exact B.zero_mem
  rw [e1, e2] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (U.map f) B
  omega

/-- Conditions indexed by a subspace `B`, of which those from `A ≤ B` hold already. -/
theorem finrank_le_ann {B A : Submodule L N} (hAB : A ≤ B) (Φ : M →ₗ[L] Module.Dual L ↥B)
    (R : Submodule L M) (h : ∀ u ∈ R, ∀ x (hx : x ∈ A), Φ u ⟨x, hAB hx⟩ = 0) :
    finrank L R + finrank L A ≤ finrank L ↥(R ⊓ LinearMap.ker Φ) + finrank L B := by
  have h1 := finrank_map_add_inf_ker Φ R
  have h2 : R.map Φ ≤ (A.comap B.subtype).dualAnnihilator := by
    rw [Submodule.map_le_iff_le_comap]
    intro u hu
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    intro x hx
    exact h u hu x hx
  have h3 := Submodule.finrank_mono h2
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A.comap B.subtype)
  have h5 := (Submodule.comapSubtypeEquivOfLe hAB).finrank_eq
  omega

/-- Functions supported in `X` have dimension at least `|X|`. -/
theorem card_le_finrank_supp (X : Finset Γ) (U : Submodule L (Γ → L))
    (hU : ∀ f : Γ → L, (∀ q, q ∉ X → f q = 0) → f ∈ U) : X.card ≤ finrank L U := by
  have h := finrank_le_vanF_add_card (fun q => (LinearMap.proj q : (Γ → L) →ₗ[L] L)) ⊤ Xᶜ
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Finset.card_compl] at h
  have h2 : vanF (fun q => (LinearMap.proj q : (Γ → L) →ₗ[L] L)) ⊤ Xᶜ ≤ U := by
    intro f hf
    rw [mem_vanF] at hf
    exact hU f fun q hq => hf.2 q (Finset.mem_compl.2 hq)
  have h3 := Submodule.finrank_mono h2
  have h4 := X.card_le_univ
  omega

end Abstract

namespace U8

variable {S : Setting L Γ} {H : Finset Γ}

/-- Copy of `Frame.Dh`. -/
def Dh (F : Frame S H) (V : Submodule L (Γ → L)) (P : Finset Γ) : Submodule L (Γ → L) :=
  F.aW ⊔ Submodule.span L {f | ∃ l ∈ P, ∃ v ∈ V, v l = 0 ∧ f = F.b l * v}

/-- Copy of `Frame.YI`. -/
def YI (F : Frame S H) (V : Submodule L (Γ → L)) (I K : Finset Γ) : Submodule L (Γ → L) where
  carrier := {y | y ∈ van S.Z (I ∪ K) ∧ ∀ i ∈ I, ∀ x ∈ Dh F V H, F.pr x (F.b i * y) = 0}
  add_mem' {y y'} hy hy' := ⟨(van S.Z (I ∪ K)).add_mem hy.1 hy'.1, fun i hi x hx => by
    rw [mul_add, map_add, hy.2 i hi x hx, hy'.2 i hi x hx, add_zero]⟩
  zero_mem' := ⟨(van S.Z (I ∪ K)).zero_mem, fun i _ x _ => by simp⟩
  smul_mem' c y hy := ⟨(van S.Z (I ∪ K)).smul_mem c hy.1, fun i hi x hx => by
    rw [mul_smul_comm, map_smul, hy.2 i hi x hx, smul_zero]⟩

/-- Copy of `Sec8Input`. -/
structure Inp (S : Setting L Γ) (H : Finset Γ) where
  hs : S.Standing
  hT : S.TangentMain
  F : Frame S H
  ξ : Γ → Module.Dual L S.W
  hξ : ∀ p, ξ p ∈ tangent S.W p ∧ ξ p ∉ L ∙ ev S.W p
  hξa : ∀ q ∈ H, ξ q ⟨F.a, F.a_mem⟩ ≠ 0
  Sf : Submodule L (Γ → L)
  Sf_le : Sf ≤ S.W
  a_mem : F.a ∈ Sf
  inv : ∀ g : Symm L Γ, g.mapS S.W = S.W → (∀ x, g.π x ∈ H ↔ x ∈ H) → g.mapS Sf = Sf
  K_nz : ∀ l ∈ H, ∀ m ∈ H, l ≠ m → ∃ x ∈ Sf, x l = 0 ∧ x m = 1 ∧ F.b l * x ∈ F.aW
  sep : ∀ Q ⊆ H, Q.card + S.r ≤ finrank L (Dh F Sf H) → ∀ q ∈ Q,
    ∃ v ∈ Sf, v q = 1 ∧ ∀ q' ∈ Q, q' ≠ q → v q' = 0
  lemma12 : ∀ i ∈ H, ∀ V : Submodule L (Γ → L), V ≤ Sf → (∀ v ∈ V, v i = 0) →
    (∀ x ∈ Sf, x i = 0 → F.b i * x ∈ F.aW → x ∈ V) →
    finrank L V + finrank L (Dh F Sf H) + 1 ≤ finrank L (Dh F V H) + finrank L Sf
  s : ℕ
  one_le_s : 1 ≤ s
  hs29 : s * (s + 1) ≤ 2 * S.γ + 2
  restricted : ∀ P ⊆ H, P.card < s → ∀ i ∈ H, i ∉ P →
    finrank L (Dh F Sf H) + P.card + 1 + finrank L (YI F Sf P {i}) ≤
      2 * S.r + finrank L (van S.Z (insert i P))

/-! ### Facts about `Dh` -/

section DhFacts

variable (F : Frame S H)

theorem Dh_le_E0 {V : Submodule L (Γ → L)} (hV : V ≤ S.W) {P : Finset Γ} (hP : P ⊆ H) :
    Dh F V P ≤ F.E0 := by
  refine sup_le F.aW_le_E0 (Submodule.span_le.2 ?_)
  rintro f ⟨l, hl, v, hv, hvl, rfl⟩
  exact F.b_mul_mem_E0 (hP hl) (hV hv) hvl

theorem mem_W2_of_Dh {V : Submodule L (Γ → L)} (hV : V ≤ S.W) {P : Finset Γ} (hP : P ⊆ H)
    {x : Γ → L} (hx : x ∈ Dh F V P) : x ∈ S.W ^ 2 :=
  (mem_van.1 (Dh_le_E0 F hV hP hx)).1

theorem van_of_Dh {V : Submodule L (Γ → L)} (hV : V ≤ S.W) {P : Finset Γ} (hP : P ⊆ H)
    {x : Γ → L} (hx : x ∈ Dh F V P) {q : Γ} (hq : q ∈ H) : x q = 0 :=
  (mem_van.1 (Dh_le_E0 F hV hP hx)).2 q hq

theorem Dh_mono {V V' : Submodule L (Γ → L)} (hV : V ≤ V') {P P' : Finset Γ} (hP : P ⊆ P') :
    Dh F V P ≤ Dh F V' P' := by
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro f ⟨l, hl, v, hv, hvl, rfl⟩
  exact ⟨l, hP hl, v, hV hv, hvl, rfl⟩

theorem aW_le_Dh (V : Submodule L (Γ → L)) (P : Finset Γ) : F.aW ≤ Dh F V P := le_sup_left

theorem gen_mem_Dh {V : Submodule L (Γ → L)} {P : Finset Γ} {l : Γ} (hl : l ∈ P) {v : Γ → L}
    (hv : v ∈ V) (hvl : v l = 0) : F.b l * v ∈ Dh F V P :=
  le_sup_right (a := F.aW) (Submodule.subset_span ⟨l, hl, v, hv, hvl, rfl⟩)

/-- To show `Dh V P ≤ K`, check `aW` and the generators. -/
theorem Dh_le_of {V : Submodule L (Γ → L)} {P : Finset Γ} {K : Submodule L (Γ → L)}
    (h1 : ∀ w ∈ S.W, F.a * w ∈ K) (h2 : ∀ l ∈ P, ∀ v ∈ V, v l = 0 → F.b l * v ∈ K) :
    Dh F V P ≤ K := by
  refine sup_le ?_ (Submodule.span_le.2 ?_)
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := F.mem_aW.1 hx
    exact h1 w hw
  · rintro f ⟨l, hl, v, hv, hvl, rfl⟩
    exact h2 l hl v hv hvl

theorem finrank_aW_le_Dh (hs : S.Standing) (V : Submodule L (Γ → L)) (P : Finset Γ) :
    S.r + 1 ≤ finrank L (Dh F V P) := by
  rw [← F.finrank_aW hs]; exact Submodule.finrank_mono (aW_le_Dh F V P)

theorem Dh_empty (V : Submodule L (Γ → L)) : Dh F V ∅ = F.aW := by
  apply le_antisymm
  · exact Dh_le_of F (fun w hw => F.mem_aW.2 ⟨w, hw, rfl⟩) (fun l hl => by simp at hl)
  · exact aW_le_Dh F V ∅

end DhFacts

namespace Inp

variable (X : Inp S H)

/-! ### Normalized tangent functionals and `ϑ_q` -/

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

/-- Eq. (34). -/
theorem Θ_mul (q : Γ) {x y : Γ → L} (hx : x ∈ S.W) (hy : y ∈ S.W) :
    X.Θ q (x * y) = X.xi q x * y q + x q * X.xi q y := by
  have h := (X.th_exists q).choose_spec ⟨x, hx⟩ ⟨y, hy⟩
  rw [Θ_apply, X.xi_spec q hx, X.xi_spec q hy]
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun p _ => by simp [th, mul_assoc]

/-! ### The spaces `𝒰_P` -/

/-- `𝒰_P`, in the integrated form (s8-int): `λ` is supported in `H - P`, `g|_P = 0`, and
`∑_Γ g f = ∑_q λ_q Θ_q f` for `f ∈ W²` (equivalently `g - ∑ λ_q ϑ_q ∈ Z`). -/
def UU (P : Finset Γ) : Submodule L ((Γ → L) × (Γ → L)) where
  carrier := {u | (∀ q, q ∉ H \ P → u.2 q = 0) ∧ (∀ q ∈ P, u.1 q = 0) ∧
    ∀ f ∈ S.W ^ 2, ∑ p, u.1 p * f p = ∑ q, u.2 q * X.Θ q f}
  add_mem' {u u'} hu hu' := ⟨fun q hq => by simp [hu.1 q hq, hu'.1 q hq],
    fun q hq => by simp [hu.2.1 q hq, hu'.2.1 q hq],
    fun f hf => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        hu.2.2 f hf, hu'.2.2 f hf]⟩
  zero_mem' := ⟨fun q _ => rfl, fun q _ => rfl, fun f _ => by simp⟩
  smul_mem' c u hu := ⟨fun q hq => by simp [hu.1 q hq], fun q hq => by simp [hu.2.1 q hq],
    fun f hf => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, hu.2.2 f hf]⟩

theorem mem_UU {P : Finset Γ} {u : (Γ → L) × (Γ → L)} :
    u ∈ X.UU P ↔ (∀ q, q ∉ H \ P → u.2 q = 0) ∧ (∀ q ∈ P, u.1 q = 0) ∧
      ∀ f ∈ S.W ^ 2, ∑ p, u.1 p * f p = ∑ q, u.2 q * X.Θ q f := Iff.rfl

theorem UU_anti {P P' : Finset Γ} (h : P ⊆ P') : X.UU P' ≤ X.UU P := by
  intro u hu
  refine ⟨fun q hq => hu.1 q fun h' => hq ?_, fun q hq => hu.2.1 q (h hq), hu.2.2⟩
  rw [Finset.mem_sdiff] at h' ⊢
  exact ⟨h'.1, fun h'' => h'.2 (h h'')⟩

/-! ### The pairing `(x, C̃_i(g, λ))` -/

/-- `(x, C̃_i(g, λ)) = ∑_{q ∉ H} x b_i g / a - ∑_q λ_q ξ_q(b_i) Θ_q(x)` (eq. (35)). -/
noncomputable def Ct (i : Γ) : (Γ → L) →ₗ[L] ((Γ → L) × (Γ → L)) →ₗ[L] L :=
  LinearMap.mk₂ L (fun x u => ∑ q ∈ Hᶜ, x q * (X.F.b i q * u.1 q) / X.F.a q -
      ∑ q, u.2 q * (X.xi q (X.F.b i) * X.Θ q x))
    (fun x x' u => by
      simp only [Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib, map_add, mul_add]
      ring)
    (fun c x u => by
      simp only [Pi.smul_apply, smul_eq_mul, map_smul, Finset.mul_sum, mul_sub]
      congr 1
      · exact Finset.sum_congr rfl fun q _ => by ring
      · exact Finset.sum_congr rfl fun q _ => by ring)
    (fun x u u' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, add_div,
        Finset.sum_add_distrib]
      ring)
    (fun c x u => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_sub]
      congr 1
      · exact Finset.sum_congr rfl fun q _ => by ring
      · exact Finset.sum_congr rfl fun q _ => by ring)

theorem Ct_apply (i : Γ) (x : Γ → L) (u : (Γ → L) × (Γ → L)) :
    X.Ct i x u = ∑ q ∈ Hᶜ, x q * (X.F.b i q * u.1 q) / X.F.a q -
      ∑ q, u.2 q * (X.xi q (X.F.b i) * X.Θ q x) := rfl

/-- The conditions `C̃_i ⊥ D`, as a map to the dual of `D`. -/
noncomputable def PhiC (i : Γ) : ((Γ → L) × (Γ → L)) →ₗ[L] Module.Dual L ↥(Dh X.F X.Sf H) :=
  (Dh X.F X.Sf H).subtype.dualMap ∘ₗ (X.Ct i).flip

theorem mem_ker_PhiC {i : Γ} {u : (Γ → L) × (Γ → L)} :
    u ∈ LinearMap.ker (X.PhiC i) ↔ ∀ x ∈ Dh X.F X.Sf H, X.Ct i x u = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    have := congrArg (fun φ => φ ⟨x, hx⟩) h
    simpa [PhiC] using this
  · intro h
    ext ⟨x, hx⟩
    simpa [PhiC] using h x hx

/-- `𝒱_P`. -/
noncomputable def VV (P : Finset Γ) : Submodule L ((Γ → L) × (Γ → L)) :=
  X.UU P ⊓ ⨅ i ∈ P, LinearMap.ker (X.PhiC i)

theorem mem_VV {P : Finset Γ} {u : (Γ → L) × (Γ → L)} :
    u ∈ X.VV P ↔ u ∈ X.UU P ∧ ∀ i ∈ P, ∀ x ∈ Dh X.F X.Sf H, X.Ct i x u = 0 := by
  simp only [VV, Submodule.mem_inf, Submodule.mem_iInf, mem_ker_PhiC]

theorem VV_le_UU (P : Finset Γ) : X.VV P ≤ X.UU P := inf_le_left

/-! ### Lemma `s8-welldef` -/

variable {X}

theorem lam_zero {P : Finset Γ} {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.UU P) {q : Γ}
    (hq : q ∉ H \ P) : u.2 q = 0 := hu.1 q hq

theorem g_zero {P : Finset Γ} {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.UU P) {q : Γ}
    (hq : q ∈ P) : u.1 q = 0 := hu.2.1 q hq

/-- Sums against `λ` only see `H - P`. -/
theorem sum_lam_congr {P : Finset Γ} {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.UU P)
    {φ ψ : Γ → L} (h : ∀ q ∈ H, q ∉ P → φ q = ψ q) :
    ∑ q, u.2 q * φ q = ∑ q, u.2 q * ψ q := by
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ H \ P
  · rw [Finset.mem_sdiff] at hq; rw [h q hq.1 hq.2]
  · rw [lam_zero hu hq, zero_mul, zero_mul]

/-- (s8-int) for products. -/
theorem int_mul {P : Finset Γ} {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.UU P) {x y : Γ → L}
    (hx : x ∈ S.W) (hy : y ∈ S.W) :
    ∑ p, u.1 p * (x * y) p = ∑ q, u.2 q * (X.xi q x * y q + x q * X.xi q y) := by
  rw [hu.2.2 _ (by rw [pow_two]; exact Submodule.mul_mem_mul hx hy)]
  exact Finset.sum_congr rfl fun q _ => by rw [X.Θ_mul q hx hy]

theorem b_eq_ite {l q : Γ} (hl : l ∈ H) (hq : q ∈ H) : X.F.b l q = if q = l then 1 else 0 :=
  X.F.b_eval l hl q hq

/-- A sum over `Hᶜ` of a function vanishing on `H` is the sum over `Γ`. -/
theorem sum_compl_of_van {f : Γ → L} (hf : ∀ q ∈ H, f q = 0) : ∑ q ∈ Hᶜ, f q = ∑ q, f q :=
  Frame.sum_compl_eq f hf

/-- Lemma `s8-welldef` (b): `C̃_i` kills `aW` for `i ∈ P`. -/
theorem Ct_aW {P : Finset Γ} (hP : P ⊆ H) {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.UU P) {i : Γ}
    (hi : i ∈ P) {w : Γ → L} (hw : w ∈ S.W) : X.Ct i (X.F.a * w) u = 0 := by
  rw [Ct_apply]
  have h1 : ∑ q ∈ Hᶜ, (X.F.a * w) q * (X.F.b i q * u.1 q) / X.F.a q =
      ∑ p, u.1 p * (X.F.b i * w) p := by
    rw [Finset.sum_congr rfl fun q hq => by
      rw [Pi.mul_apply, mul_assoc, mul_div_cancel_left₀ _
        (X.F.a_ne q (Finset.mem_compl.1 hq))]]
    rw [sum_compl_of_van (f := fun q => w q * (X.F.b i q * u.1 q)) fun q hq => by
      by_cases hqi : q = i
      · subst hqi; simp [g_zero hu hi]
      · simp [X.F.b_other (hP hi) hq hqi]]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  rw [h1, int_mul hu (X.F.b_mem i) hw, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q ∈ H \ P
  · rw [Finset.mem_sdiff] at hq
    have hqi : q ≠ i := fun h => hq.2 (h ▸ hi)
    rw [X.Θ_mul q X.F.a_mem hw, X.xi_a hq.1, X.F.a_van q hq.1, X.F.b_other (hP hi) hq.1 hqi]
    ring
  · rw [lam_zero hu hq]; ring

/-- Lemma `s8-welldef` (c), symmetrized: for `i, l ∈ P` and `v ∈ W(-i,-l)`,
`(B_l v, C̃_i) = (B_i v, C̃_l)`. -/
theorem Ct_symm {P : Finset Γ} (hP : P ⊆ H) {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.UU P)
    {i l : Γ} (hi : i ∈ P) (hl : l ∈ P) {v : Γ → L} (hv : v ∈ S.W) (hvi : v i = 0)
    (hvl : v l = 0) : X.Ct i (X.F.b l * v) u = X.Ct l (X.F.b i * v) u := by
  rw [Ct_apply, Ct_apply]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
  · have key : ∀ j m : Γ, j ∈ P → m ∈ P → v m = 0 →
        ∑ q, u.2 q * (X.xi q (X.F.b j) * X.Θ q (X.F.b m * v)) =
        ∑ q, u.2 q * (X.xi q (X.F.b j) * X.xi q (X.F.b m) * v q) := by
      intro j m hj hm _
      refine sum_lam_congr hu fun q hq hqP => ?_
      have hqm : q ≠ m := fun h => hqP (h ▸ hm)
      rw [X.Θ_mul q (X.F.b_mem m) hv, X.F.b_other (hP hm) hq hqm]
      ring
    rw [key i l hi hl hvl, key l i hl hi hvi]
    exact Finset.sum_congr rfl fun q _ => by ring

/-- For `λ = 0` the pairing is `(x, C_i y)`. -/
theorem Ct_zero_snd (i : Γ) (x y : Γ → L) : X.Ct i x (y, 0) = X.F.pr x (X.F.b i * y) := by
  rw [Ct_apply, Frame.pr_apply]
  simp

theorem mem_UU_zero {P : Finset Γ} {y : Γ → L} :
    (y, 0) ∈ X.UU P ↔ y ∈ van S.Z P := by
  rw [mem_UU, mem_van]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, implies_true, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf => h2 f hf, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun f hf => h1 f hf⟩

end Inp

end U8

end Castelnuovo.Q.Sec
