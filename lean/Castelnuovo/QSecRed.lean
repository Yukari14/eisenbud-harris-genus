import Castelnuovo.QSecBasic

/-!
# Theorem Q, §8.1: reduction to an inner projection (Lemma `s8-reduction`), in dual form

Source: `sec8.tex` §8.1 (Lemma `s8-reduction`), which applies the computations of `sec4.tex` §4.2
(eq. (18), (19), Corollary `s4-20`) to the inner projection from `p`.

Everything is phrased with bilinear forms on `P = W(-p)` (the dual of `P ⊗ P`):
* `intForms P` — the forms `(x, y) ↦ ∑_Γ t x y`; these are the annihilator of `I₂(Γ')`;
* `polS P e` for a two-element set `e = {l, m}` — the polarization `x(l) y(m) + x(m) y(l)`;
* `EA P A = intForms P ⊔ span {polS P e : e ⊆ A, |e| = 2}`, the annihilator of `𝒬'_A`.

"`G(η) = 0` for all `G ∈ 𝒬'_A`" is "`η ⊗ η ∈ EA P A`".
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- `(x, y) ↦ ∑_Γ t x y` on `P`. -/
noncomputable def intBil (P : Submodule L (Γ → L)) (t : Γ → L) : ↥P →ₗ[L] ↥P →ₗ[L] L :=
  LinearMap.mk₂ L (fun x y => ∑ q, t q * (x : Γ → L) q * (y : Γ → L) q)
    (fun x x' y => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring)
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring)

/-- The forms `(x, y) ↦ ∑_Γ t x y` on `P`. -/
noncomputable def intForms (P : Submodule L (Γ → L)) : Submodule L (↥P →ₗ[L] ↥P →ₗ[L] L) :=
  Submodule.span L (Set.range (intBil P))

/-- For `e = {l, m}` with `l ≠ m`: `(x, y) ↦ x(l) y(m) + x(m) y(l)`. -/
noncomputable def polS (P : Submodule L (Γ → L)) (e : Finset Γ) : ↥P →ₗ[L] ↥P →ₗ[L] L :=
  LinearMap.mk₂ L
    (fun x y => ∑ l ∈ e, ∑ m ∈ e, if l = m then 0 else (x : Γ → L) l * (y : Γ → L) m)
    (fun x x' y => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> simp)
    (fun c x y => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
        split_ifs <;> simp [mul_assoc])
    (fun x y y' => by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> simp)
    (fun c x y => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
        split_ifs <;> simp [mul_left_comm])

/-- The annihilator of `𝒬'_A`. -/
noncomputable def EA (P : Submodule L (Γ → L)) (A : Finset Γ) :
    Submodule L (↥P →ₗ[L] ↥P →ₗ[L] L) :=
  intForms P ⊔ Submodule.span L (polS P '' ↑(A.powersetCard 2))

/-- `η ⊗ η` restricted to `W(-p)`. -/
noncomputable def sqForm (W : Submodule L (Γ → L)) (η : Module.Dual L W) (p : Γ) :
    ↥(van W {p}) →ₗ[L] ↥(van W {p}) →ₗ[L] L :=
  (LinearMap.mul L L).compl₁₂ (η.comp (vanIncl W p)) (η.comp (vanIncl W p))

/-! ### Basic facts about `intBil`, `polS`, `EA` -/

section Basics

variable (P : Submodule L (Γ → L))

theorem intBil_apply (t : Γ → L) (x y : ↥P) :
    intBil P t x y = ∑ q, t q * (x : Γ → L) q * (y : Γ → L) q := rfl

theorem polS_apply (e : Finset Γ) (x y : ↥P) :
    polS P e x y = ∑ l ∈ e, ∑ m ∈ e, if l = m then 0 else (x : Γ → L) l * (y : Γ → L) m := rfl

theorem intBil_symm (t : Γ → L) (x y : ↥P) : intBil P t x y = intBil P t y x := by
  simp only [intBil_apply]; exact Finset.sum_congr rfl fun q _ => by ring

/-- `t ↦ intBil P t` as a linear map. -/
noncomputable def intBilₗ : (Γ → L) →ₗ[L] (↥P →ₗ[L] ↥P →ₗ[L] L) where
  toFun := intBil P
  map_add' t t' := by
    ext x y; simp only [intBil_apply, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c t := by
    ext x y; simp only [intBil_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem intBilₗ_apply (t : Γ → L) : intBilₗ P t = intBil P t := rfl

theorem intForms_eq_range : intForms P = LinearMap.range (intBilₗ P) := by
  show Submodule.span L (Set.range ⇑(intBilₗ P)) = _
  rw [← LinearMap.coe_range, Submodule.span_eq]

theorem mem_intForms {B : ↥P →ₗ[L] ↥P →ₗ[L] L} : B ∈ intForms P ↔ ∃ t, intBil P t = B := by
  rw [intForms_eq_range]; rfl

theorem intBil_mem (t : Γ → L) : intBil P t ∈ intForms P := (mem_intForms P).2 ⟨t, rfl⟩

/-- The span of `T` and the polarizations of a family of pairs. -/
noncomputable def EX (X : Finset (Finset Γ)) : Submodule L (↥P →ₗ[L] ↥P →ₗ[L] L) :=
  intForms P ⊔ Submodule.span L (polS P '' ↑X)

theorem EA_eq (A : Finset Γ) : EA P A = EX P (A.powersetCard 2) := rfl

theorem intForms_le_EX (X : Finset (Finset Γ)) : intForms P ≤ EX P X := le_sup_left

theorem polS_mem_EX {X : Finset (Finset Γ)} {e : Finset Γ} (he : e ∈ X) : polS P e ∈ EX P X :=
  le_sup_right (a := intForms P) (Submodule.subset_span ⟨e, he, rfl⟩)

theorem EX_empty : EX P ∅ = intForms P := by simp [EX]

theorem EX_insert (X : Finset (Finset Γ)) (e : Finset Γ) :
    EX P (insert e X) = EX P X ⊔ Submodule.span L {polS P e} := by
  simp only [EX, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
  rw [sup_comm (Submodule.span L {polS P e}), sup_assoc]

theorem EX_union (X Y : Finset (Finset Γ)) : EX P (X ∪ Y) = EX P X ⊔ EX P Y := by
  simp only [EX, Finset.coe_union, Set.image_union, Submodule.span_union]
  exact sup_sup_distrib_left _ _ _

theorem EX_mono {X Y : Finset (Finset Γ)} (h : X ⊆ Y) : EX P X ≤ EX P Y :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))) _

end Basics

/-- The polarization at two points of `A` (possibly equal) lies in `EA P A`. -/
theorem pol_mem_EA' (P : Submodule L (Γ → L)) {A : Finset Γ} {l m : Γ} (hl : l ∈ A)
    (hm : m ∈ A) (B : ↥P →ₗ[L] ↥P →ₗ[L] L)
    (hB : ∀ x y, B x y = (x : Γ → L) l * (y : Γ → L) m + (x : Γ → L) m * (y : Γ → L) l) :
    B ∈ EA P A := by
  by_cases hlm : l = m
  · subst hlm
    have : B = intBil P (Pi.single l 2) := by
      ext x y
      rw [hB, intBil_apply]
      simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [this]; exact intForms_le_EX P _ (intBil_mem P _)
  · have hmem : ({l, m} : Finset Γ) ∈ A.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨by simp [Finset.insert_subset_iff, hl, hm], Finset.card_pair hlm⟩
    have : B = polS P {l, m} := by
      ext x y
      rw [hB, polS_apply, Finset.sum_pair hlm, Finset.sum_pair hlm, Finset.sum_pair hlm]
      simp [hlm, Ne.symm hlm]
    rw [this]; exact polS_mem_EX P hmem

/-! ### From the dual form back to quadrics -/

section Value

open TensorProduct

theorem lift_intBil (W : Submodule L (Γ → L)) (p : Γ) (t : Γ → L)
    (G : ↥(van W {p}) ⊗[L] ↥(van W {p})) :
    TensorProduct.lift (intBil (van W {p}) t) G =
      ∑ q, t q * mulMap W (TensorProduct.map (vanIncl W p) (vanIncl W p) G) q := by
  induction G using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mulMap, vanIncl, intBil_apply, mul_assoc]; rfl
  | add x y hx hy => simp [map_add, hx, hy, mul_add, Finset.sum_add_distrib]

theorem value2_map (W : Submodule L (Γ → L)) (η : Module.Dual L W) (p : Γ)
    (G : ↥(van W {p}) ⊗[L] ↥(van W {p})) :
    value2 W η (TensorProduct.map (vanIncl W p) (vanIncl W p) G) =
      TensorProduct.lift (sqForm W η p) G := by
  induction G using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [value2, sqForm]
  | add x y hx hy => simp [map_add, hx, hy]

theorem lift_add' {M N : Type*} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    (B B' : M →ₗ[L] N →ₗ[L] L) (G : M ⊗[L] N) :
    TensorProduct.lift (B + B') G = TensorProduct.lift B G + TensorProduct.lift B' G := by
  induction G using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem lift_smul' {M N : Type*} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    (c : L) (B : M →ₗ[L] N →ₗ[L] L) (G : M ⊗[L] N) :
    TensorProduct.lift (c • B) G = c * TensorProduct.lift B G := by
  induction G using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem lift_zero' {M N : Type*} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    (G : M ⊗[L] N) : TensorProduct.lift (0 : M →ₗ[L] N →ₗ[L] L) G = 0 := by
  induction G using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring

end Value

/-! ### Dimension counts for `EX` -/

section Dim

variable (P : Submodule L (Γ → L))

instance : Module.Finite L (↥P →ₗ[L] ↥P →ₗ[L] L) := inferInstance

theorem finrank_sup_singleton_le {V : Type*} [AddCommGroup V] [Module L V] [Module.Finite L V]
    (U : Submodule L V) (v : V) : finrank L ↥(U ⊔ Submodule.span L {v}) ≤ finrank L U + 1 := by
  by_cases hv : v ∈ U
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem v U).2 hv)]; omega
  · rw [finrank_sup_span_singleton hv]

theorem finrank_add_one_le_of_lt {V : Type*} [AddCommGroup V] [Module L V] [Module.Finite L V]
    {U U' : Submodule L V} (h : U ≤ U') (hne : U' ≠ U) : finrank L U + 1 ≤ finrank L U' :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h (Ne.symm hne))

/-- `|X| + dim T - dim EX(X)`. -/
noncomputable def gX (X : Finset (Finset Γ)) : ℤ :=
  (X.card : ℤ) + finrank L (intForms P) - finrank L (EX P X)

theorem finrank_EX_union_le (X Z : Finset (Finset Γ)) :
    finrank L (EX P (Z ∪ X)) ≤ finrank L (EX P X) + Z.card := by
  induction Z using Finset.induction_on with
  | empty => rw [Finset.empty_union]; simp
  | insert e Z he ih =>
    rw [Finset.insert_union, EX_insert, Finset.card_insert_of_notMem he]
    have := finrank_sup_singleton_le (EX P (Z ∪ X)) (polS P e)
    omega

theorem gX_mono {X Y : Finset (Finset Γ)} (h : X ⊆ Y) : gX P X ≤ gX P Y := by
  have h1 := finrank_EX_union_le P X (Y \ X)
  rw [Finset.sdiff_union_of_subset h] at h1
  have h2 := Finset.card_sdiff_add_card_eq_card h
  unfold gX
  omega

theorem gX_empty : gX P ∅ = 0 := by rw [gX, EX_empty]; simp

theorem gX_nonneg (X : Finset (Finset Γ)) : 0 ≤ gX P X := by
  have := gX_mono P (Finset.empty_subset X); rwa [gX_empty] at this

open Classical in
/-- Second differences: the general identity. -/
theorem gX_D2 (X1 X2 : Finset (Finset Γ)) (e : Finset Γ) (he : e ∉ X1 ∪ X2) :
    (finrank L ↥(EX P X1 ⊓ EX P X2) : ℤ) - finrank L (EX P (X1 ∩ X2)) +
        (if polS P e ∈ EX P (X1 ∪ X2) then 1 else 0) =
      gX P (insert e (X1 ∪ X2)) - gX P X1 - gX P X2 + gX P (X1 ∩ X2) := by
  have hc := Finset.card_union_add_card_inter X1 X2
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (K := L) (V := ↥P →ₗ[L] ↥P →ₗ[L] L) (EX P X1) (EX P X2)
  rw [← EX_union] at hs
  unfold gX
  rw [Finset.card_insert_of_notMem he, EX_insert]
  split_ifs with hp
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hp)]
    push_cast; omega
  · rw [finrank_sup_span_singleton (K := L) (V := ↥P →ₗ[L] ↥P →ₗ[L] L) hp]
    push_cast; omega

end Dim

/-! ### Transport of bilinear forms along a symmetry -/

section Transport

open Castelnuovo.Q

variable (P : Submodule L (Γ → L)) (g : Symm L Γ)

theorem inv_act_apply (f : Γ → L) (q : Γ) : (inv g).act f q = g.σ.symm (f (g.π q)) := rfl

/-- `g⁻¹` acting on `P`. -/
def invP (hg' : ∀ x ∈ P, (inv g).act x ∈ P) (x : ↥P) : ↥P := ⟨(inv g).act x, hg' x x.2⟩

variable (hg' : ∀ x ∈ P, (inv g).act x ∈ P)

theorem invP_coe (x : ↥P) : (invP P g hg' x : Γ → L) = (inv g).act x := rfl

theorem invP_add (x y : ↥P) : invP P g hg' (x + y) = invP P g hg' x + invP P g hg' y :=
  Subtype.ext (act_add (inv g) _ _)

theorem invP_smul (c : L) (x : ↥P) : invP P g hg' (c • x) = g.σ.symm c • invP P g hg' x :=
  Subtype.ext (act_smul (inv g) c _)

/-- `B ↦ B^g`, `B^g(x, y) = σ (B (g⁻¹ x) (g⁻¹ y))`. -/
noncomputable def trB (B : ↥P →ₗ[L] ↥P →ₗ[L] L) : ↥P →ₗ[L] ↥P →ₗ[L] L :=
  LinearMap.mk₂ L (fun x y => g.σ (B (invP P g hg' x) (invP P g hg' y)))
    (fun x x' y => by simp only [invP_add, map_add, LinearMap.add_apply])
    (fun c x y => by
      simp only [invP_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
        RingEquiv.apply_symm_apply])
    (fun x y y' => by simp only [invP_add, map_add])
    (fun c x y => by
      simp only [invP_smul, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply])

theorem trB_apply (B : ↥P →ₗ[L] ↥P →ₗ[L] L) (x y : ↥P) :
    trB P g hg' B x y = g.σ (B (invP P g hg' x) (invP P g hg' y)) := rfl

/-- `B ↦ B^g` as a semilinear map. -/
noncomputable def trL :
    (↥P →ₗ[L] ↥P →ₗ[L] L) →ₛₗ[(g.σ : L →+* L)] (↥P →ₗ[L] ↥P →ₗ[L] L) where
  toFun := trB P g hg'
  map_add' B B' := by ext x y; simp [trB_apply]
  map_smul' c B := by ext x y; simp [trB_apply]

theorem trL_apply (B : ↥P →ₗ[L] ↥P →ₗ[L] L) : trL P g hg' B = trB P g hg' B := rfl

theorem trB_intBil (t : Γ → L) : trB P g hg' (intBil P t) = intBil P (g.act t) := by
  ext x y
  rw [trB_apply, intBil_apply, intBil_apply, map_sum]
  conv_rhs => rw [← Equiv.sum_comp g.π]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [invP_coe, inv_act_apply, map_mul, RingEquiv.apply_symm_apply, act_apply_π]

theorem trB_polS (e : Finset Γ) :
    trB P g hg' (polS P e) = polS P (e.map g.π.toEmbedding) := by
  ext x y
  rw [trB_apply, polS_apply, polS_apply, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs
  · simp
  · simp only [invP_coe, inv_act_apply, map_mul, RingEquiv.apply_symm_apply]

theorem trB_injective (hg : ∀ x ∈ P, g.act x ∈ P) : Function.Injective (trB P g hg') := by
  intro B B' hB
  ext x y
  have h := congrArg (fun C => C ⟨g.act x, hg x x.2⟩ ⟨g.act y, hg y y.2⟩) hB
  simp only [trB_apply] at h
  have hx : invP P g hg' ⟨g.act x, hg x x.2⟩ = x := Subtype.ext (inv_act_act g x)
  have hy : invP P g hg' ⟨g.act y, hg y y.2⟩ = y := Subtype.ext (inv_act_act g y)
  rw [hx, hy] at h
  exact g.σ.injective h

theorem map_trL_EX (X : Finset (Finset Γ)) :
    (EX P X).map (trL P g hg') = EX P (X.map (Finset.mapEmbedding g.π.toEmbedding).toEmbedding) := by
  unfold EX intForms
  rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span]
  congr 2
  · ext B
    simp only [Set.mem_image, Set.mem_range, trL_apply]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨g.act t, (trB_intBil P g hg' t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨intBil P ((inv g).act t), ⟨_, rfl⟩, by rw [trB_intBil, act_inv_act]⟩
  · rw [Finset.coe_map, Set.image_image, Set.image_image]
    refine Set.image_congr fun e _ => ?_
    rw [trL_apply, trB_polS]; rfl

theorem finrank_EX_map (hg' : ∀ x ∈ P, (inv g).act x ∈ P) (hg : ∀ x ∈ P, g.act x ∈ P) (X : Finset (Finset Γ)) :
    finrank L (EX P (X.map (Finset.mapEmbedding g.π.toEmbedding).toEmbedding)) =
      finrank L (EX P X) := by
  rw [← map_trL_EX P g hg']
  symm
  let f : (↥P →ₗ[L] ↥P →ₗ[L] L) →+ (↥P →ₗ[L] ↥P →ₗ[L] L) :=
    { toFun := trB P g hg'
      map_zero' := (trL P g hg').map_zero
      map_add' := (trL P g hg').map_add }
  have hs : ∀ (c : L) B, f (c • B) = g.σ c • f B := fun c B => (trL P g hg').map_smulₛₗ c B
  have h1 : ∀ B ∈ EX P X, f B ∈ (EX P X).map (trL P g hg') :=
    fun B hB => Submodule.mem_map_of_mem hB
  have h2 : ∀ B ∈ (EX P X).map (trL P g hg'), ∃ C ∈ EX P X, f C = B := fun B hB => by
    obtain ⟨C, hC, rfl⟩ := Submodule.mem_map.1 hB; exact ⟨C, hC, rfl⟩
  exact finrank_eq_of_semilinear (M := ↥P →ₗ[L] ↥P →ₗ[L] L) (M' := ↥P →ₗ[L] ↥P →ₗ[L] L) g.σ f
    (trB_injective P g hg' hg) hs _ _ h1 h2

end Transport

/-! ### Symmetry of the counts, and the vanishing lemma -/

section SymCount

open Castelnuovo.Q

variable (S : Setting L Γ) (p : Γ)

theorem mapS_P {g : Symm L Γ} (hgW : g.mapS S.W = S.W) (hgp : g.π p = p) :
    g.mapS (van S.W {p}) = van S.W {p} := by
  rw [mapS_van, hgW, Finset.map_singleton, Equiv.toEmbedding_apply, hgp]

theorem act_mem_P {g : Symm L Γ} (hgW : g.mapS S.W = S.W) (hgp : g.π p = p) :
    ∀ x ∈ van S.W {p}, g.act x ∈ van S.W {p} := fun x hx => by
  rw [← mapS_P S p hgW hgp]; exact act_mem_mapS g hx

theorem inv_act_mem_P {g : Symm L Γ} (hgW : g.mapS S.W = S.W) (hgp : g.π p = p) :
    ∀ x ∈ van S.W {p}, (inv g).act x ∈ van S.W {p} := fun x hx => by
  rw [← mapS_P S p hgW hgp] at hx
  obtain ⟨u, hu, rfl⟩ := (mem_mapS g).1 hx
  rwa [inv_act_act]

theorem finrank_EX_perm (π : Equiv.Perm Γ) (hπA : π ∈ alternatingGroup Γ) (hπ : π p = p)
    (X : Finset (Finset Γ)) :
    finrank L (EX (van S.W {p}) (X.map (Finset.mapEmbedding π.toEmbedding).toEmbedding)) =
      finrank L (EX (van S.W {p}) X) := by
  obtain ⟨g, rfl, hgW⟩ := S.full' π hπA
  exact finrank_EX_map _ g (inv_act_mem_P S p hgW hπ) (act_mem_P S p hgW hπ) X

theorem gX_perm (π : Equiv.Perm Γ) (hπA : π ∈ alternatingGroup Γ) (hπ : π p = p)
    (X : Finset (Finset Γ)) :
    gX (van S.W {p}) (X.map (Finset.mapEmbedding π.toEmbedding).toEmbedding) =
      gX (van S.W {p}) X := by
  unfold gX; rw [finrank_EX_perm S p π hπA hπ, Finset.card_map]

theorem map_eq_self_of_fix (A : Finset Γ) (π : Equiv.Perm Γ) (h : ∀ x, x ∉ A → π x = x) :
    A.map π.toEmbedding = A := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    by_contra hc
    have := h _ hc
    rw [Equiv.toEmbedding_apply, π.injective.eq_iff] at this
    rw [Equiv.toEmbedding_apply, this] at hc
    exact hc hx
  · rw [Finset.card_map]

/-- `g` depends only on `|A|` for `A ∌ p`. -/
theorem gA_congr {A A' : Finset Γ} (hA : p ∉ A) (hA' : p ∉ A') (hc : A.card = A'.card) :
    gX (van S.W {p}) (A.powersetCard 2) = gX (van S.W {p}) (A'.powersetCard 2) := by
  obtain ⟨π, hπA, hπ, hfix⟩ := exists_even_perm_map (Finset.univ.erase p) A A'
    (fun x hx => Finset.mem_erase.2 ⟨fun h => hA (h ▸ hx), Finset.mem_univ x⟩)
    (fun x hx => Finset.mem_erase.2 ⟨fun h => hA' (h ▸ hx), Finset.mem_univ x⟩) hc
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
        have := S.five_le_card; omega)
  have hp : π p = p := hfix p (by simp)
  rw [← hπ, Finset.powersetCard_map, gX_perm S p π hπA hp]

/-- **(f)**: if the polarization at one pair of `A'` is independent of the others modulo `T`,
then all of them are, i.e. `g(A') = 0`. -/
theorem gX_eq_zero_of_notMem (A' : Finset Γ) (hA' : p ∉ A') {e0 : Finset Γ}
    (he0 : e0 ∈ A'.powersetCard 2)
    (hn : polS (van S.W {p}) e0 ∉ EX (van S.W {p}) ((A'.powersetCard 2).erase e0)) :
    gX (van S.W {p}) (A'.powersetCard 2) = 0 := by
  set P := van S.W {p} with hP
  set Y := A'.powersetCard 2
  have hF : finrank L (EX P Y) = finrank L (EX P (Y.erase e0)) + 1 := by
    conv_lhs => rw [← Finset.insert_erase he0]
    rw [EX_insert, finrank_sup_span_singleton (K := L) (V := ↥P →ₗ[L] ↥P →ₗ[L] L) hn]
  have hall : ∀ e ∈ Y, polS P e ∉ EX P (Y.erase e) := by
    intro e he hmem
    have he' := Finset.mem_powersetCard.1 he
    have he0' := Finset.mem_powersetCard.1 he0
    obtain ⟨π, hπA, hπ, hfix⟩ : ∃ π : Equiv.Perm Γ, π ∈ alternatingGroup Γ ∧
        e.map π.toEmbedding = e0 ∧ ∀ x, x ∉ A' → π x = x := by
      by_cases h3 : 3 ≤ A'.card
      · exact exists_even_perm_map A' e e0 he'.1 he0'.1 (by rw [he'.2, he0'.2]) h3
      · -- `|A'| = 2`: `e = e0 = A'`
        have hcA : A'.card ≤ 2 := by omega
        have h1 : e = A' := Finset.eq_of_subset_of_card_le he'.1 (by rw [he'.2]; exact hcA)
        have h2 : e0 = A' := Finset.eq_of_subset_of_card_le he0'.1 (by rw [he0'.2]; exact hcA)
        refine ⟨1, one_mem _, ?_, fun _ _ => rfl⟩
        rw [h1, h2]; ext x; simp; rfl
    have hp : π p = p := hfix p hA'
    have hY : Y.map (Finset.mapEmbedding π.toEmbedding).toEmbedding = Y := by
      simp only [Y]; rw [← Finset.powersetCard_map, map_eq_self_of_fix A' π hfix]
    have hYe : (Y.erase e).map (Finset.mapEmbedding π.toEmbedding).toEmbedding = Y.erase e0 := by
      rw [Finset.map_erase, hY]; congr 1
    have h1 := finrank_EX_perm S p π hπA hp (Y.erase e)
    rw [← hP, hYe] at h1
    have h2 : EX P Y = EX P (Y.erase e) := by
      conv_lhs => rw [← Finset.insert_erase he]
      rw [EX_insert, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)]
    have h3 : finrank L (EX P Y) = finrank L (EX P (Y.erase e)) := by rw [h2]
    omega
  have key : ∀ Z ⊆ Y, finrank L (EX P Z) = finrank L (intForms P) + Z.card := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => intro _; rw [EX_empty]; simp
    | insert e Z heZ ih =>
      intro hsub
      have heY : e ∈ Y := hsub (Finset.mem_insert_self e Z)
      have hZ : Z ⊆ Y.erase e := fun z hz =>
        Finset.mem_erase.2 ⟨fun h => heZ (h ▸ hz), hsub (Finset.mem_insert_of_mem hz)⟩
      have hnot : polS P e ∉ EX P Z := fun h => hall e heY (EX_mono P hZ h)
      rw [EX_insert, finrank_sup_span_singleton (K := L) (V := ↥P →ₗ[L] ↥P →ₗ[L] L) hnot,
        ih ((Finset.subset_insert e Z).trans hsub), Finset.card_insert_of_notMem heZ]
      ring
  unfold gX
  rw [key Y le_rfl]
  push_cast; ring

/-- **(e)**: second differences at `A ⊂ A + j, A + l ⊂ A + j + l`. -/
theorem D2_concrete {A : Finset Γ} {j l : Γ} (hjl : j ≠ l) (hj : j ∉ A) (hl : l ∉ A)
    (hpA : p ∉ A) (hjp : j ≠ p) (hlp : l ≠ p) :
    (finrank L ↥(EA (van S.W {p}) (insert j A) ⊓ EA (van S.W {p}) (insert l A)) : ℤ) -
        finrank L (EA (van S.W {p}) A) +
        (if gX (van S.W {p}) ((insert l (insert j A)).powersetCard 2) = 0 then 0 else 1) ≤
      gX (van S.W {p}) ((insert l (insert j A)).powersetCard 2) -
        gX (van S.W {p}) ((insert j A).powersetCard 2) -
        gX (van S.W {p}) ((insert l A).powersetCard 2) + gX (van S.W {p}) (A.powersetCard 2) := by
  rw [EA_eq, EA_eq, EA_eq]
  set P := van S.W {p} with hP
  set X1 := (insert j A).powersetCard 2
  set X2 := (insert l A).powersetCard 2
  have he : ({j, l} : Finset Γ) ∉ X1 ∪ X2 := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · have hs := (Finset.mem_powersetCard.1 h).1
      have : l ∈ insert j A := hs (by simp)
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hjl h'.symm
      · exact hl h'
    · have hs := (Finset.mem_powersetCard.1 h).1
      have : j ∈ insert l A := hs (by simp)
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hjl h'
      · exact hj h'
  have h12 : insert {j, l} (X1 ∪ X2) = (insert l (insert j A)).powersetCard 2 := by
    ext e
    simp only [X1, X2, Finset.mem_insert, Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro (rfl | ⟨h, hc⟩ | ⟨h, hc⟩)
      · refine ⟨?_, Finset.card_pair hjl⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · exact ⟨h.trans (Finset.subset_insert _ _), hc⟩
      · refine ⟨h.trans ?_, hc⟩
        intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto
    · rintro ⟨h, hc⟩
      by_cases hje : j ∈ e
      · by_cases hle : l ∈ e
        · left
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc, Finset.card_pair hjl])).symm
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · right; left
          refine ⟨fun x hx => ?_, hc⟩
          have := h hx; simp only [Finset.mem_insert] at this ⊢
          rcases this with rfl | h' 
          · exact absurd hx hle
          · exact h'
      · right; right
        refine ⟨fun x hx => ?_, hc⟩
        have := h hx; simp only [Finset.mem_insert] at this ⊢
        rcases this with rfl | rfl | h'
        · left; rfl
        · exact absurd hx hje
        · right; exact h'
  have h0 : X1 ∩ X2 = A.powersetCard 2 := by
    ext e
    simp only [X1, X2, Finset.mem_inter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, hc⟩, h2, -⟩
      refine ⟨fun x hx => ?_, hc⟩
      have a1 := h1 hx; have a2 := h2 hx
      simp only [Finset.mem_insert] at a1 a2
      rcases a1 with rfl | a1
      · rcases a2 with a2 | a2
        · exact absurd a2 hjl
        · exact absurd a2 hj
      · exact a1
    · rintro ⟨h, hc⟩
      exact ⟨⟨h.trans (Finset.subset_insert _ _), hc⟩, h.trans (Finset.subset_insert _ _), hc⟩
  have hD := gX_D2 P X1 X2 {j, l} he
  rw [h12, h0] at hD
  have hpA' : p ∉ insert l (insert j A) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hlp.symm, hjp.symm, hpA⟩
  have hY : ((insert l (insert j A)).powersetCard 2).erase {j, l} = X1 ∪ X2 := by
    rw [← h12, Finset.erase_insert he]
  rw [← hD]
  split_ifs with hg hm hm
  · simp
  · simp
  · simp
  · exact absurd (gX_eq_zero_of_notMem S p _ hpA'
      (by rw [← h12]; exact Finset.mem_insert_self _ _) (by rw [hY]; exact hm)) hg
end SymCount

/-! ### The top level `|A| = r - 1` -/

section TopAlg

variable (P : Submodule L (Γ → L)) (A : Finset Γ) (a : ↥P) (x : Γ → ↥P)

/-- `(y, d) ↦ a y + ∑ d_l x_l²`. -/
noncomputable def Mmap : ↥P × (↥A → L) →ₗ[L] (Γ → L) where
  toFun yd := (a : Γ → L) * (yd.1 : Γ → L) +
    ∑ l : ↥A, yd.2 l • ((x (l : Γ) : Γ → L) * (x (l : Γ) : Γ → L))
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul, mul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul, mul_smul_comm]

theorem Mmap_apply (yd : ↥P × (↥A → L)) : Mmap P A a x yd = (a : Γ → L) * (yd.1 : Γ → L) +
    ∑ l : ↥A, yd.2 l • ((x (l : Γ) : Γ → L) * (x (l : Γ) : Γ → L)) := rfl

/-- `B ↦ ((y, d) ↦ B(a, y) + ∑ d_l B(x_l, x_l))`. -/
noncomputable def Emap : (↥P →ₗ[L] ↥P →ₗ[L] L) →ₗ[L] Module.Dual L (↥P × (↥A → L)) :=
  LinearMap.mk₂ L (fun B yd => B a yd.1 + ∑ l : ↥A, yd.2 l * B (x (l : Γ)) (x (l : Γ)))
    (fun B B' yd => by
      simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib]; abel)
    (fun c B yd => by
      simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
      congr 1; exact Finset.sum_congr rfl fun l _ => by ring)
    (fun B u v => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_mul,
        Finset.sum_add_distrib]; abel)
    (fun c B u => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_add, mul_assoc])

theorem Emap_apply (B : ↥P →ₗ[L] ↥P →ₗ[L] L) (yd : ↥P × (↥A → L)) :
    Emap P A a x B yd = B a yd.1 + ∑ l : ↥A, yd.2 l * B (x (l : Γ)) (x (l : Γ)) := rfl

theorem Emap_intBil (t : Γ → L) :
    Emap P A a x (intBil P t) = (Mmap P A a x).dualMap (dotMap t) := by
  refine LinearMap.ext fun yd => ?_
  rw [Emap_apply, LinearMap.dualMap_apply, dotMap_apply, Mmap_apply, intBil_apply]
  simp only [intBil_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => by ring

theorem dotMap_surjective : Function.Surjective (dotMap : (Γ → L) →ₗ[L] _) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 dotMap_injective

theorem Emap_surj (hM : Function.Injective (Mmap P A a x)) (φ : Module.Dual L (↥P × (↥A → L))) :
    ∃ t, Emap P A a x (intBil P t) = φ := by
  obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective hM φ
  obtain ⟨t, ht⟩ := dotMap_surjective ψ
  exact ⟨t, by rw [Emap_intBil, ht, hψ]⟩

variable {P A a x}
variable (hx : ∀ l ∈ A, ∀ m ∈ A, (x l : Γ → L) m = if l = m then 1 else 0)
  (ha : ∀ l ∈ A, (a : Γ → L) l = 0)

include hx in
theorem polS_x_x {e : Finset Γ} (he : e ⊆ A) {l m : Γ} (hl : l ∈ A) (hm : m ∈ A) (hlm : l ≠ m) :
    polS P e (x l) (x m) = if l ∈ e ∧ m ∈ e then 1 else 0 := by
  rw [polS_apply]
  have : ∀ u ∈ e, ∀ v ∈ e, (if u = v then 0 else (x l : Γ → L) u * (x m : Γ → L) v) =
      (if l = u then 1 else 0) * (if m = v then 1 else 0) := by
    intro u hu v hv
    rw [hx l hl u (he hu), hx m hm v (he hv)]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      by_cases h1 : l = u
      · subst h1; simp [Ne.symm hlm]
      · simp [h1]
    · rw [if_neg huv]
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => this u hu v hv,
    ← Finset.sum_mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases h1 : l ∈ e <;> by_cases h2 : m ∈ e <;> simp [h1, h2]

include hx in
theorem polS_x_diag {e : Finset Γ} (he : e ⊆ A) {l : Γ} (hl : l ∈ A) :
    polS P e (x l) (x l) = 0 := by
  rw [polS_apply]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  rw [hx l hl u (he hu), hx l hl v (he hv)]
  by_cases huv : u = v
  · rw [if_pos huv]
  · rw [if_neg huv]
    by_cases h1 : l = u
    · subst h1; rw [if_neg huv]; simp
    · simp [h1]

include ha in
theorem polS_a {e : Finset Γ} (he : e ⊆ A) (y : ↥P) : polS P e a y = 0 := by
  rw [polS_apply]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_
  rw [ha u (he hu)]; simp

include hx ha in
theorem Emap_polS {e : Finset Γ} (he : e ⊆ A) : Emap P A a x (polS P e) = 0 := by
  refine LinearMap.ext fun yd => ?_
  rw [Emap_apply, polS_a ha he, zero_add, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun l _ => by rw [polS_x_diag hx he l.2, mul_zero]

include hx ha in
theorem span_le_ker :
    Submodule.span L (polS P '' ↑(A.powersetCard 2)) ≤ LinearMap.ker (Emap P A a x) := by
  rw [Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  exact Emap_polS hx ha (Finset.mem_powersetCard.1 he).1

include hx in
theorem polS_linIndep :
    LinearIndependent L (fun e : ↥(↑(A.powersetCard 2) : Set (Finset Γ)) => polS P (e : Finset Γ)) := by
  refine (Fintype.linearIndependent_iff (M := ↥P →ₗ[L] ↥P →ₗ[L] L)).2 fun c hc e0 => ?_
  obtain ⟨he0s, he0c⟩ := Finset.mem_powersetCard.1 (Finset.mem_coe.1 e0.2)
  obtain ⟨l, m, hlm, he⟩ := Finset.card_eq_two.1 he0c
  have hl : l ∈ A := he0s (by rw [he]; simp)
  have hm : m ∈ A := he0s (by rw [he]; simp)
  have h := congrArg (fun B => B (x l) (x m)) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single e0] at h
  · rw [polS_x_x hx he0s hl hm hlm, if_pos (by rw [he]; simp)] at h
    simpa using h
  · intro e _ hne
    have hes := Finset.mem_powersetCard.1 (Finset.mem_coe.1 e.2)
    rw [polS_x_x hx hes.1 hl hm hlm, if_neg, mul_zero]
    rintro ⟨hle, hme⟩
    apply hne
    apply Subtype.ext
    rw [he]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hes.2, Finset.card_pair hlm])).symm
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · intro h; exact absurd (Finset.mem_univ _) h

include hx in
theorem finrank_Pi :
    finrank L (Submodule.span L (polS P '' ↑(A.powersetCard 2))) = (A.powersetCard 2).card := by
  rw [Set.image_eq_range, finrank_span_eq_card (polS_linIndep hx)]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]

theorem finrank_map_add_le {V V₂ : Type*} [AddCommGroup V] [Module L V] [Module.Finite L V]
    [AddCommGroup V₂] [Module L V₂] (f : V →ₗ[L] V₂) (U K : Submodule L V)
    (hK : K ≤ U ⊓ LinearMap.ker f) : finrank L ↥(U.map f) + finrank L K ≤ finrank L U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h4 : finrank L ↥((LinearMap.ker f).comap U.subtype) =
      finrank L ↥(U ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  have h6 := Submodule.finrank_mono hK
  omega

include hx ha in
theorem finrank_EA_ge (hM : Function.Injective (Mmap P A a x)) :
    finrank L P + A.card + (A.powersetCard 2).card ≤ finrank L (EA P A) := by
  have h2 : (EA P A).map (Emap P A a x) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨t, ht⟩ := Emap_surj P A a x hM φ
    exact ⟨intBil P t, intForms_le_EX P _ (intBil_mem P t), ht⟩
  have h3 : finrank L ↥((EA P A).map (Emap P A a x)) = finrank L P + A.card := by
    rw [h2, finrank_top, Subspace.dual_finrank_eq, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h5 : Submodule.span L (polS P '' ↑(A.powersetCard 2)) ≤
      EA P A ⊓ LinearMap.ker (Emap P A a x) :=
    le_inf le_sup_right (span_le_ker hx ha)
  have h6 := finrank_map_add_le (V := ↥P →ₗ[L] ↥P →ₗ[L] L) (Emap P A a x) _ _ h5
  rw [finrank_Pi hx, h3] at h6
  exact h6

/-- The forms `(y, z) ↦ y(l) z(m) + y(m) z(l)`. -/
noncomputable def ppForm (P : Submodule L (Γ → L)) (l m : Γ) : ↥P →ₗ[L] ↥P →ₗ[L] L :=
  LinearMap.mk₂ L (fun y z => (y : Γ → L) l * (z : Γ → L) m + (y : Γ → L) m * (z : Γ → L) l)
    (fun y y' z => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
    (fun c y z => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun y z z' => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
    (fun c y z => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

theorem ppForm_apply (l m : Γ) (y z : ↥P) :
    ppForm P l m y z = (y : Γ → L) l * (z : Γ → L) m + (y : Γ → L) m * (z : Γ → L) l := rfl

theorem bil_eq_zero (hdec : ∀ y : ↥P, ∃ c : L, y = c • a + ∑ l ∈ A, (y : Γ → L) l • x l)
    (R : ↥P →ₗ[L] ↥P →ₗ[L] L) (h1 : ∀ w, R a w = 0) (h2 : ∀ w, R w a = 0)
    (h3 : ∀ l ∈ A, ∀ m ∈ A, R (x l) (x m) = 0) : R = 0 := by
  have h4 : ∀ l ∈ A, ∀ w, R (x l) w = 0 := by
    intro l hl w
    obtain ⟨c, hc⟩ := hdec w
    rw [hc, map_add, map_smul, map_sum, h2, smul_zero, zero_add]
    exact Finset.sum_eq_zero fun m hm => by rw [map_smul, h3 l hl m hm, smul_zero]
  ext y w
  obtain ⟨c, hc⟩ := hdec y
  rw [hc, map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, h1,
    LinearMap.sum_apply, LinearMap.zero_apply, smul_zero, zero_add]
  exact Finset.sum_eq_zero fun l hl => by rw [map_smul, LinearMap.smul_apply, h4 l hl, smul_zero]

include hx ha in
/-- **(h)**: at the top level every symmetric form lies in `EA P A`. -/
theorem mem_EA_top [CharZero L] (hM : Function.Injective (Mmap P A a x))
    (hdec : ∀ y : ↥P, ∃ c : L, y = c • a + ∑ l ∈ A, (y : Γ → L) l • x l)
    (B : ↥P →ₗ[L] ↥P →ₗ[L] L) (hB : ∀ y z, B y z = B z y) : B ∈ EA P A := by
  obtain ⟨t, ht⟩ := Emap_surj P A a x hM (Emap P A a x B)
  have hta : ∀ y, intBil P t a y = B a y := by
    intro y
    have := congrArg (fun φ => φ (y, 0)) ht
    simpa [Emap_apply] using this
  set B' := B - intBil P t with hB'
  have hB'a : ∀ y, B' a y = 0 := by intro y; simp [hB', hta]
  have hB's : ∀ y z, B' y z = B' z y := by
    intro y z; simp only [hB', LinearMap.sub_apply]; rw [hB y z, intBil_symm]
  set Q := ∑ l ∈ A, ∑ m ∈ A, ((2 : L)⁻¹ * B' (x l) (x m)) • ppForm P l m with hQ
  have hQmem : Q ∈ EA P A :=
    Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun m hm =>
      Submodule.smul_mem _ _ (pol_mem_EA' P hl hm _ (fun y z => rfl))
  have hQa : ∀ w, Q a w = 0 := by
    intro w
    simp only [hQ, LinearMap.sum_apply, LinearMap.smul_apply, ppForm_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun m hm => by
      rw [ha l hl, ha m hm]; ring
  have hQa' : ∀ w, Q w a = 0 := by
    intro w
    simp only [hQ, LinearMap.sum_apply, LinearMap.smul_apply, ppForm_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun m hm => by
      rw [ha l hl, ha m hm]; ring
  have hQx : ∀ i ∈ A, ∀ j ∈ A, Q (x i) (x j) = (2 : L)⁻¹ * B' (x i) (x j) +
      (2 : L)⁻¹ * B' (x j) (x i) := by
    intro i hi j hj
    simp only [hQ, LinearMap.sum_apply, LinearMap.smul_apply, ppForm_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun m hm => by
      rw [hx i hi l hl, hx j hj m hm, hx i hi m hm, hx j hj l hl]]
    simp only [mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
      mul_zero]
    simp [Finset.sum_ite_eq, hi, hj]
  have hR : B' - Q = 0 := by
    refine bil_eq_zero hdec _ (fun w => ?_) (fun w => ?_) (fun i hi j hj => ?_)
    · simp [hB'a, hQa]
    · simp only [LinearMap.sub_apply]; rw [hB's, hB'a, hQa']; simp
    · simp only [LinearMap.sub_apply]; rw [hQx i hi j hj, hB's (x j) (x i)]
      have h2 : (2 : L) ≠ 0 := two_ne_zero
      field_simp; ring
  have : B = intBil P t + Q := by
    ext y z
    have h := congrArg (fun C => C y z) hR
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, hB'] at h
    simp only [LinearMap.add_apply]
    linear_combination h
  rw [this]
  exact Submodule.add_mem _ (intForms_le_EX P _ (intBil_mem P t)) hQmem

end TopAlg

/-! ### The setting: top-level data, convexity, and the descending induction -/

section Main

theorem finrank_intForms_le (P : Submodule L (Γ → L)) :
    finrank L (intForms P) ≤ finrank L ↥(P ^ 2) := by
  rw [intForms_eq_range]
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := L) (V := Γ → L)
    (V₂ := ↥P →ₗ[L] ↥P →ₗ[L] L) (intBilₗ P)
  have h2 : perp (P ^ 2) ≤ LinearMap.ker (intBilₗ P) := by
    intro t ht
    rw [LinearMap.mem_ker]
    ext y z
    rw [intBilₗ_apply, intBil_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    have := ht ((y : Γ → L) * (z : Γ → L))
      (by rw [pow_two]; exact Submodule.mul_mem_mul y.2 z.2)
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => by simp [mul_assoc]
  have h3 := Submodule.finrank_mono h2
  have h4 := finrank_perp_add (P ^ 2)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

theorem exists_notMem_of_card_lt (Q : Finset Γ) (h : Q.card < Fintype.card Γ) : ∃ q, q ∉ Q := by
  by_contra hc
  push_neg at hc
  have := Finset.card_le_card (fun q _ => hc q : (Finset.univ : Finset Γ) ⊆ Q)
  rw [Finset.card_univ] at this; omega

variable (S : Setting L Γ) (p : Γ)

theorem finrank_P : finrank L (van S.W {p}) = S.r := by
  have := Setting.uniform_W S {p}
  rw [Finset.card_singleton, min_eq_left (by omega)] at this; omega

theorem top_data (hs : S.Standing) {A : Finset Γ} (hpA : p ∉ A) (hA : A.card + 1 = S.r) :
    ∃ (a : ↥(van S.W {p})) (x : Γ → ↥(van S.W {p})),
      (∀ l ∈ A, ∀ m ∈ A, (x l : Γ → L) m = if l = m then 1 else 0) ∧
      (∀ l ∈ A, (a : Γ → L) l = 0) ∧ Function.Injective (Mmap _ A a x) ∧
      (∀ y : ↥(van S.W {p}), ∃ c : L, y = c • a + ∑ l ∈ A, (y : Γ → L) l • x l) := by
  have hΓ := hs.card
  have hcardpA : (insert p A).card = S.r := by rw [Finset.card_insert_of_notMem hpA]; omega
  obtain ⟨q0, hq0⟩ := exists_notMem_of_card_lt (insert p A) (by rw [hcardpA]; omega)
  obtain ⟨a0, ha0, ha0q⟩ := Setting.exists_W_ne S (le_of_eq hcardpA) hq0
  have ha0nz : ∀ q ∉ insert p A, a0 q ≠ 0 := by
    intro q hq h0
    have hz := Setting.W_eq_zero S (mem_van.1 ha0).1 (Q := insert q (insert p A))
      (by rw [Finset.card_insert_of_notMem hq]; omega)
      (fun u hu => by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact h0
        · exact (mem_van.1 ha0).2 u hu)
    exact ha0q (by rw [hz]; rfl)
  have ha0P : a0 ∈ van S.W {p} := van_anti S.W (by simp) ha0
  have hdual : ∀ l, ∃ y ∈ van S.W {p}, l ∈ A → ∀ m ∈ A, y m = if l = m then 1 else 0 := by
    intro l
    by_cases hl : l ∈ A
    · have hlp : l ≠ p := fun h => hpA (h ▸ hl)
      have hQ : (insert p (A.erase l)).card ≤ S.r := by
        have := Finset.card_insert_le p (A.erase l)
        have := Finset.card_erase_of_mem hl
        omega
      have hlQ : l ∉ insert p (A.erase l) := by simp [hlp]
      obtain ⟨f, hf, hfl⟩ := Setting.exists_W_ne S hQ hlQ
      refine ⟨(f l)⁻¹ • f, ?_, fun _ m hm => ?_⟩
      · exact Submodule.smul_mem _ _ (van_anti S.W (by simp) hf)
      · rw [Pi.smul_apply, smul_eq_mul]
        by_cases hlm : l = m
        · subst hlm; rw [if_pos rfl, inv_mul_cancel₀ hfl]
        · rw [if_neg hlm, (mem_van.1 hf).2 m (by simp [Ne.symm hlm, hm]), mul_zero]
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hl⟩
  choose xf hxf hxδ using hdual
  let a : ↥(van S.W {p}) := ⟨a0, ha0P⟩
  let x : Γ → ↥(van S.W {p}) := fun l => ⟨xf l, hxf l⟩
  have hx : ∀ l ∈ A, ∀ m ∈ A, (x l : Γ → L) m = if l = m then 1 else 0 :=
    fun l hl => hxδ l hl
  have ha : ∀ l ∈ A, (a : Γ → L) l = 0 :=
    fun l hl => (mem_van.1 ha0).2 l (Finset.mem_insert_of_mem hl)
  refine ⟨a, x, hx, ha, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, d⟩ h
    have hd : d = 0 := by
      funext ⟨m, hm⟩
      have := congrFun h m
      rw [Mmap_apply] at this
      simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, ha m hm, zero_mul, zero_add] at this
      rw [Fintype.sum_eq_single ⟨m, hm⟩] at this
      · rw [hx m hm m hm, if_pos rfl] at this; simpa using this
      · intro l hl
        rw [hx l l.2 m hm, if_neg (fun h => hl (Subtype.ext h))]; ring
    subst hd
    have hy : y = 0 := by
      apply Subtype.ext
      refine Setting.W_eq_zero S (mem_van.1 y.2).1 (Q := Aᶜ) ?_ ?_
      · rw [Finset.card_compl]; omega
      · intro q hq
        rw [Finset.mem_compl] at hq
        by_cases hqp : q = p
        · subst hqp; exact (mem_van.1 y.2).2 q (Finset.mem_singleton_self q)
        · have := congrFun h q
          rw [Mmap_apply] at this
          simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
            zero_smul, Finset.sum_const_zero, add_zero] at this
          rcases mul_eq_zero.1 this with h1 | h1
          · exact absurd h1 (ha0nz q (by simp [hqp, hq]))
          · exact h1
    subst hy; rfl
  · have h1 : finrank L (van S.W (insert p A)) = 1 := by
      have := Setting.uniform_W S (insert p A)
      rw [hcardpA, min_eq_left (by omega)] at this; omega
    have hne : (⟨a0, ha0⟩ : ↥(van S.W (insert p A))) ≠ 0 := by
      intro h; apply ha0q
      have := congrArg Subtype.val h
      simp only [ZeroMemClass.coe_zero] at this
      rw [this]; rfl
    intro y
    have hzmem : (y : Γ → L) - ∑ l ∈ A, (y : Γ → L) l • xf l ∈ van S.W (insert p A) := by
      rw [mem_van]
      refine ⟨Submodule.sub_mem _ (mem_van.1 y.2).1 (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (mem_van.1 (hxf l)).1), fun q hq => ?_⟩
      rw [Pi.sub_apply, Finset.sum_apply]
      rcases Finset.mem_insert.1 hq with rfl | hq
      · rw [(mem_van.1 y.2).2 q (by simp)]
        simp [(mem_van.1 (hxf _)).2 q (by simp)]
      · rw [Finset.sum_congr rfl fun l hl => by rw [Pi.smul_apply, hxδ l hl q hq]]
        simp [hq]
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 h1 ⟨_, hzmem⟩
    refine ⟨c, Subtype.ext ?_⟩
    have hc' : c • a0 = (y : Γ → L) - ∑ l ∈ A, (y : Γ → L) l • xf l := congrArg Subtype.val hc
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
    show (y : Γ → L) = c • a0 + ∑ l ∈ A, (y : Γ → L) l • xf l
    rw [hc']; abel

theorem gX_top_le (hs : S.Standing) (hP2 : finrank L ↥((van S.W {p}) ^ 2) = S.h - 2)
    {A : Finset Γ} (hpA : p ∉ A) (hA : A.card + 1 = S.r) :
    gX (van S.W {p}) (A.powersetCard 2) ≤ S.γ := by
  obtain ⟨a, x, hx, ha, hM, -⟩ := top_data S p hs hpA hA
  have h1 := finrank_EA_ge hx ha hM
  have h2 := finrank_intForms_le (van S.W {p})
  rw [hP2] at h2
  rw [finrank_P] at h1
  have h3 : S.h = 2 * S.r + 1 + S.γ := rfl
  unfold gX
  rw [← EA_eq]
  omega

theorem convex_arith (G : ℕ → ℤ) (k s γ : ℕ) (hs : 2 ≤ s)
    (hnn : ∀ m, 0 ≤ G m)
    (hmono : ∀ m, m + 1 ≤ k + s → G m ≤ G (m + 1))
    (htop : G (k + s) ≤ γ)
    (hD : ∀ m, k ≤ m → m + 2 ≤ k + s →
      (if G (m + 2) = 0 then 0 else 1) ≤ G (m + 2) - 2 * G (m + 1) + G m)
    (hk : 1 + (if G (k + 2) = 0 then 0 else 1) ≤ G (k + 2) - 2 * G (k + 1) + G k) :
    s * (s + 1) ≤ 2 * γ + 2 := by
  have hmono' : ∀ a b, a ≤ b → b ≤ k + s → G a ≤ G b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b hab ih => intro hb; exact (ih (by omega)).trans (hmono b hb)
  have hk1 := hmono k (by omega)
  have hk2 := hmono (k + 1) (by omega)
  have hpos : G (k + 2) ≠ 0 := by
    intro h0
    rw [h0, if_pos rfl] at hk
    have := hnn k
    have e : k + 1 + 1 = k + 2 := rfl
    rw [e] at hk2
    omega
  rw [if_neg hpos] at hk
  have key : ∀ i, 1 ≤ i → i + 1 ≤ s →
      (i : ℤ) + 1 ≤ G (k + i + 1) - G (k + i) ∧
        ((i : ℤ) + 1) * (i + 2) - 2 ≤ 2 * G (k + i + 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have e : k + 1 + 1 = k + 2 := rfl
      rw [e]
      have := hnn (k + 1)
      push_cast
      constructor <;> linarith
    | succ i hi ih =>
      intro hi2
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hDm := hD (k + i) (by omega) (by omega)
      have hgt : G (k + i + 2) ≠ 0 := by
        have := hmono' (k + 2) (k + i + 2) (by omega) (by omega)
        have := hnn (k + 2)
        omega
      rw [if_neg hgt] at hDm
      have e1 : k + (i + 1) + 1 = k + i + 2 := by ring
      have e2 : k + (i + 1) = k + i + 1 := by ring
      have e3 : k + i + 1 + 1 = k + i + 2 := by ring
      rw [e1, e2]
      rw [e3] at hDm
      push_cast
      constructor <;> nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  obtain ⟨-, h2⟩ := key (t + 1) (by omega) (by omega)
  have e : k + (t + 1) + 1 = k + (t + 2) := by ring
  rw [e] at h2
  have : ((t + 2) * (t + 2 + 1) : ℤ) ≤ 2 * γ + 2 := by push_cast at h2 ⊢; nlinarith
  exact_mod_cast this

/-- The level function and its second differences. -/
theorem levels (hs : S.Standing) (p : Γ) :
    ∃ G : ℕ → ℤ, (∀ m, 0 ≤ G m) ∧ (∀ A : Finset Γ, p ∉ A → A.card ≤ S.r + 1 →
      gX (van S.W {p}) (A.powersetCard 2) = G A.card) ∧
      (∀ m, m + 2 ≤ S.r + 1 → ∃ A : Finset Γ, ∃ j l : Γ, A.card = m ∧ p ∉ A ∧ j ≠ l ∧ j ∉ A ∧
        l ∉ A ∧ j ≠ p ∧ l ≠ p) := by
  have hΓ := hs.card
  obtain ⟨C0, hC0, hC0c⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase p)
    (n := S.r + 1) (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega)
  have hpC0 : p ∉ C0 := fun h => by simpa using hC0 h
  have hex : ∀ m, ∃ A ⊆ C0, A.card = min m (S.r + 1) :=
    fun m => Finset.exists_subset_card_eq (by rw [hC0c]; exact min_le_right _ _)
  choose Am hAmC hAmc using hex
  refine ⟨fun m => gX (van S.W {p}) ((Am m).powersetCard 2), fun m => gX_nonneg _ _,
    fun A hpA hc => ?_, fun m hm => ?_⟩
  · exact gA_congr S p hpA (fun h => hpC0 (hAmC _ h)) (by rw [hAmc, min_eq_left hc])
  · have hc : (Am m).card = m := by rw [hAmc, min_eq_left (by omega)]
    have h2 : 1 < (C0 \ Am m).card := by
      rw [Finset.card_sdiff_of_subset (hAmC m)]; omega
    obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_sdiff] at hj hl
    exact ⟨Am m, j, l, hc, fun h => hpC0 (hAmC _ h), hjl, hj.2, hl.2,
      fun h => hpC0 (h ▸ hj.1), fun h => hpC0 (h ▸ hl.1)⟩

end Main
/-- The polarization at two points of `A` (possibly equal) lies in `EA P A`. -/
theorem pol_mem_EA [CharZero L] (P : Submodule L (Γ → L)) {A : Finset Γ} {l m : Γ} (hl : l ∈ A)
    (hm : m ∈ A) (B : ↥P →ₗ[L] ↥P →ₗ[L] L)
    (hB : ∀ x y, B x y = (x : Γ → L) l * (y : Γ → L) m + (x : Γ → L) m * (y : Γ → L) l) :
    B ∈ EA P A := by
  exact pol_mem_EA' P hl hm B hB

/-- **Lemma `s8-reduction`**, dual form: a symmetric form on `W(-p)` lying in `EA P A` for every
`A ∌ p` with `|A| = k' ≥ 1`, `s = r - 1 - k' ≥ 1` and `γ ≥ s(s+1)/2 - 1` is a `Γ`-integral form. -/
theorem reduction [CharZero L] (S : Setting L Γ) (hs : S.Standing) (p : Γ)
    (hP2 : finrank L ↥((van S.W {p}) ^ 2) = S.h - 2)
    (B : ↥(van S.W {p}) →ₗ[L] ↥(van S.W {p}) →ₗ[L] L) (hB : ∀ x y, B x y = B y x)
    (hdir : ∀ A : Finset Γ, p ∉ A → 1 ≤ A.card → A.card + 2 ≤ S.r →
      (S.r - 1 - A.card) * (S.r - A.card) ≤ 2 * S.γ + 2 → B ∈ EA (van S.W {p}) A) :
    B ∈ intForms (van S.W {p}) := by
  have hr3 := hs.three_le_r
  have hΓ := hs.card
  obtain ⟨G, hnn, hG, hlev⟩ := levels S hs p
  have hD2 : ∀ (A : Finset Γ) (j l : Γ), p ∉ A → j ≠ l → j ∉ A → l ∉ A → j ≠ p → l ≠ p →
      A.card + 2 ≤ S.r + 1 →
      (finrank L ↥(EA (van S.W {p}) (insert j A) ⊓ EA (van S.W {p}) (insert l A)) : ℤ) -
        finrank L (EA (van S.W {p}) A) + (if G (A.card + 2) = 0 then 0 else 1) ≤
        G (A.card + 2) - 2 * G (A.card + 1) + G A.card := by
    intro A j l hpA hjl hj hl hjp hlp hc
    have h := D2_concrete S p hjl hj hl hpA hjp hlp
    have hjA : p ∉ insert j A := by simp [Ne.symm hjp, hpA]
    have hlA : p ∉ insert l A := by simp [Ne.symm hlp, hpA]
    have hjlA : p ∉ insert l (insert j A) := by simp [Ne.symm hjp, Ne.symm hlp, hpA]
    have c1 : (insert j A).card = A.card + 1 := Finset.card_insert_of_notMem hj
    have c2 : (insert l A).card = A.card + 1 := Finset.card_insert_of_notMem hl
    have c3 : (insert l (insert j A)).card = A.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hjl, hl]), c1]
    rw [hG _ hjlA (by omega), hG _ hjA (by omega), hG _ hlA (by omega), hG _ hpA (by omega),
      c1, c2, c3] at h
    linarith
  have hInf : ∀ (A : Finset Γ) (j l : Γ), EA (van S.W {p}) A ≤
      EA (van S.W {p}) (insert j A) ⊓ EA (van S.W {p}) (insert l A) := fun A j l =>
    le_inf (EX_mono _ (Finset.powersetCard_mono (Finset.subset_insert _ _)))
      (EX_mono _ (Finset.powersetCard_mono (Finset.subset_insert _ _)))
  have main : ∀ n : ℕ, ∀ A : Finset Γ, p ∉ A → 1 ≤ A.card → A.card + 1 + n = S.r →
      B ∈ EA (van S.W {p}) A := by
    intro n
    induction n with
    | zero =>
      intro A hpA _ hA
      obtain ⟨a, x, hx, ha, hM, hdec⟩ := top_data S p hs hpA (by omega)
      exact mem_EA_top hx ha hM hdec B hB
    | succ n ih =>
      intro A hpA hA1 hA
      by_cases h33 : (S.r - 1 - A.card) * (S.r - A.card) ≤ 2 * S.γ + 2
      · exact hdir A hpA hA1 (by omega) h33
      have e1 : S.r - 1 - A.card = n + 1 := by omega
      have e2 : S.r - A.card = n + 2 := by omega
      rw [e1, e2] at h33
      have hn : 1 ≤ n := by
        by_contra h
        have : n = 0 := by omega
        subst this
        exact h33 (by omega)
      have hcard : 1 < (insert p A)ᶜ.card := by
        rw [Finset.card_compl, Finset.card_insert_of_notMem hpA]; omega
      obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.1 hcard
      simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hj hl
      have hBj := ih (insert j A) (by simp [Ne.symm hj.1, hpA])
        (by rw [Finset.card_insert_of_notMem hj.2]; omega)
        (by rw [Finset.card_insert_of_notMem hj.2]; omega)
      have hBl := ih (insert l A) (by simp [Ne.symm hl.1, hpA])
        (by rw [Finset.card_insert_of_notMem hl.2]; omega)
        (by rw [Finset.card_insert_of_notMem hl.2]; omega)
      have heq : EA (van S.W {p}) (insert j A) ⊓ EA (van S.W {p}) (insert l A) =
          EA (van S.W {p}) A := by
        by_contra hne
        have hlt : finrank L (EA (van S.W {p}) A) + 1 ≤
            finrank L ↥(EA (van S.W {p}) (insert j A) ⊓ EA (van S.W {p}) (insert l A)) :=
          finrank_add_one_le_of_lt (V := ↥(van S.W {p}) →ₗ[L] ↥(van S.W {p}) →ₗ[L] L)
            (hInf A j l) hne
        have hk := hD2 A j l hpA hjl hj.2 hl.2 hj.1 hl.1 (by omega)
        apply h33
        refine convex_arith G A.card (n + 1) S.γ (by omega) hnn (fun m hm => ?_) ?_
          (fun m hm1 hm2 => ?_) (by push_cast at hlt; linarith)
        · obtain ⟨A', j', l', hc', hpA', -, hj', -, hjp', -⟩ := hlev m (by omega)
          have h1 := hG A' hpA' (by omega)
          have h2 := hG (insert j' A') (by simp [Ne.symm hjp', hpA'])
            (by rw [Finset.card_insert_of_notMem hj']; omega)
          rw [Finset.card_insert_of_notMem hj', hc'] at h2
          rw [hc'] at h1
          rw [← h1, ← h2]
          exact gX_mono _ (Finset.powersetCard_mono (Finset.subset_insert _ _))
        · obtain ⟨A', -, -, hc', hpA', -⟩ := hlev (S.r - 1) (by omega)
          have h1 := hG A' hpA' (by omega)
          have e : A.card + (n + 1) = S.r - 1 := by omega
          rw [e, ← hc', ← h1]
          exact gX_top_le S p hs hP2 hpA' (by omega)
        · obtain ⟨A', j', l', hc', hpA', hjl', hj', hl', hjp', hlp'⟩ := hlev m (by omega)
          have h1 := hD2 A' j' l' hpA' hjl' hj' hl' hjp' hlp' (by omega)
          have h2 := Submodule.finrank_mono (hInf A' j' l')
          rw [hc'] at h1
          have h3 : (finrank L (EA (van S.W {p}) A') : ℤ) ≤ finrank L ↥(EA (van S.W {p})
              (insert j' A') ⊓ EA (van S.W {p}) (insert l' A')) := by exact_mod_cast h2
          linarith
      rw [← heq]
      exact Submodule.mem_inf.2 ⟨hBj, hBl⟩
  obtain ⟨q, hq⟩ := exists_notMem_of_card_lt {p} (by rw [Finset.card_singleton]; omega)
  have hqp : q ≠ p := by simpa using hq
  have h := main (S.r - 2) {q} (by simp [Ne.symm hqp]) (by simp)
    (by rw [Finset.card_singleton]; omega)
  rwa [EA_eq, Finset.powersetCard_eq_empty.2 (by simp), EX_empty] at h


/-- From the dual form back to quadrics: if `η ⊗ η` is `Γ`-integral on `W(-p)`, then every quadric
through `Γ` singular at `p` vanishes at `η`. -/
theorem value2_eq_zero_of_mem (W : Submodule L (Γ → L)) (η : Module.Dual L W) (p : Γ)
    (h : sqForm W η p ∈ intForms (van W {p})) :
    ∀ G ∈ I2 W ⊓ singAt W p, value2 W η G = 0 := by
  intro G hG
  obtain ⟨hI, hS⟩ := Submodule.mem_inf.1 hG
  obtain ⟨G', rfl⟩ := LinearMap.mem_range.1 hS
  have hm : mulMap W (TensorProduct.map (vanIncl W p) (vanIncl W p) G') = 0 := hI
  rw [value2_map]
  refine Submodule.span_induction (p := fun B _ => TensorProduct.lift B G' = 0) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨t, rfl⟩; rw [lift_intBil, hm]; simp
  · exact lift_zero' G'
  · intro B B' _ _ hB hB'; rw [lift_add', hB, hB', add_zero]
  · intro c B _ hB; rw [lift_smul', hB, mul_zero]


end Castelnuovo.Q.Sec
