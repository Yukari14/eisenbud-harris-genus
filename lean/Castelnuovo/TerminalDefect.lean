import Castelnuovo.TerminalCommon

/-!
# Lemma `terminal`, third step: the defect space

Source: `linear_ranges.tex`, Section 7, Lemma `terminal`, paragraph "The shortest support in the
defect space". With `J = (V^j + U_j(−Γ))^⊥` and a common support `Z` (`TerminalCommon`), the
paper identifies `J` with functionals on `H⁰(𝒪_Z)`, uses the subalgebra-like `A = V^a|_Z`, a
functional `φ₀ ∈ J` of shortest support `Z₀`, the nondegenerate pairing `φ₀(xy)` on `H⁰(𝒪_{Z₀})`
in which `A` is isotropic, and the line of members of `J` supported on `Z₀`.

Here everything stays inside `F`: the pairing is `(x, y) ↦ φ₀(x y u)` on `L(D_a)` with `u` of
exact order on `Z₀` (in the application `u = v^{b−a}`), its radical is `L(D_a − Z₀)`
(`exists_mul_ne_zero`), and `A` is replaced by `V_a · w` (`w = v^b`). Places are assumed of degree
one, as over an algebraically closed field.
-/

namespace Castelnuovo

open Module TauCeti WithZero AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Exact orders at a point -/

theorem ofPoint_nonneg (P : Place k F) : (0 : Divisor k F) ≤ WeilDivisor.ofPoint P := by
  rw [WeilDivisor.le_iff]
  intro Q
  rw [WeilDivisor.coeff_zero]
  by_cases hQ : Q = P
  · rw [hQ, WeilDivisor.coeff_ofPoint_self]; omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQ]

theorem sub_point_nonneg {Z : Divisor k F} {P : Place k F} (hZ : 0 ≤ Z) (hP : 1 ≤ Z.coeff P) :
    0 ≤ Z - WeilDivisor.ofPoint P := by
  rw [WeilDivisor.le_iff]
  intro Q
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub]
  by_cases hQ : Q = P
  · rw [hQ, WeilDivisor.coeff_ofPoint_self]; omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQ]
    simpa using WeilDivisor.coeff_le_coeff hZ Q

/-- A function in `L(E)` outside `L(E − P)` has valuation exactly `exp E_P` at `P`. -/
theorem valuation_eq_of_mem_not_mem {E : Divisor k F} {P : Place k F} {x : F}
    (hx : x ∈ riemannRochSpace E)
    (hx' : x ∉ riemannRochSpace (E - WeilDivisor.ofPoint P)) :
    P.valuation x = exp (E.coeff P) := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx' (Submodule.zero_mem _)
  rw [mem_riemannRochSpace_iff] at hx hx'
  push Not at hx'
  obtain ⟨Q, hQ⟩ := hx'
  rw [WeilDivisor.coeff_sub] at hQ
  by_cases hQP : Q = P
  · rw [hQP] at hQ
    have h1 := hx P
    rw [WeilDivisor.coeff_ofPoint_self] at hQ
    rw [P.valuation_eq_exp_neg_ord hx0, exp_le_exp] at h1
    rw [P.valuation_eq_exp_neg_ord hx0, exp_lt_exp] at hQ
    rw [P.valuation_eq_exp_neg_ord hx0]
    congr 1
    omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, sub_zero] at hQ
    exact absurd (hx Q) (not_le.mpr hQ)

theorem val_le_of_mul {P : Place k F} {x w : F} {a b : ℤ} (hw : P.valuation w = exp a)
    (h : P.valuation (x * w) ≤ exp b) : P.valuation x ≤ exp (b - a) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [map_mul, hw, P.valuation_eq_exp_neg_ord hx, ← exp_add, exp_le_exp] at h
  rw [P.valuation_eq_exp_neg_ord hx, exp_le_exp]
  omega

/-! ### One point more: one dimension more -/

theorem finrank_add_point (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : Place k F} (hP : P.degree = 1) {E : Divisor k F}
    (h : 2 * (genus k F : ℤ) - 2 < Divisor.degree E) :
    (finrank k ↥(riemannRochSpace (E + WeilDivisor.ofPoint P)) : ℤ) =
      finrank k ↥(riemannRochSpace E) + 1 := by
  have hd : Divisor.degree (E + WeilDivisor.ofPoint P) = Divisor.degree E + 1 := by
    rw [map_add, Divisor.degree_ofPoint, hP]; norm_num
  have e1 := dim_eq_of_two_genus_lt hF hex E h
  have e2 := dim_eq_of_two_genus_lt hF hex (E + WeilDivisor.ofPoint P) (by omega)
  rw [Divisor.dim_def] at e1 e2
  omega

theorem exists_mem_not_mem_point (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : Place k F} (hP : P.degree = 1) {E : Divisor k F}
    (h : 2 * (genus k F : ℤ) - 2 < Divisor.degree E) :
    ∃ y ∈ riemannRochSpace (E + WeilDivisor.ofPoint P), y ∉ riemannRochSpace E := by
  have hd := finrank_add_point hF hex hP h
  by_contra hcon
  push Not at hcon
  haveI := finiteDimensional_riemannRochSpace hF E
  have := Submodule.finrank_mono
    (show riemannRochSpace (E + WeilDivisor.ofPoint P) ≤ riemannRochSpace E from
      fun y hy => hcon y hy)
  omega

theorem sup_span_eq_of_point (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : Place k F} (hP : P.degree = 1) {E : Divisor k F}
    (h : 2 * (genus k F : ℤ) - 2 < Divisor.degree E) {y : F}
    (hy : y ∈ riemannRochSpace (E + WeilDivisor.ofPoint P)) (hy' : y ∉ riemannRochSpace E) :
    riemannRochSpace E ⊔ k ∙ y = riemannRochSpace (E + WeilDivisor.ofPoint P) := by
  haveI := finiteDimensional_riemannRochSpace hF E
  haveI := finiteDimensional_riemannRochSpace hF (E + WeilDivisor.ofPoint P)
  have hle : riemannRochSpace E ⊔ k ∙ y ≤ riemannRochSpace (E + WeilDivisor.ofPoint P) :=
    sup_le (riemannRochSpace_mono (le_add_of_nonneg_right (ofPoint_nonneg P)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hy0 : y ≠ 0 := by rintro rfl; exact hy' (Submodule.zero_mem _)
  have hinf : riemannRochSpace E ⊓ k ∙ y = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz2
    by_cases ht : t = 0
    · simp [ht]
    · exact (hy' (by simpa [smul_smul, inv_mul_cancel₀ ht] using
        Submodule.smul_mem _ t⁻¹ hz1)).elim
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (riemannRochSpace E) (k ∙ y)
  rw [hinf, finrank_bot, finrank_span_singleton hy0] at hsi
  have hd := finrank_add_point hF hex hP h
  omega

/-! ### Functionals vanishing on a subspace -/

/-- Functionals on `L(D)` vanishing on `S`. -/
noncomputable def missing (D : Divisor k F) (S : Submodule k F) :
    Submodule k (Module.Dual k ↥(riemannRochSpace D)) :=
  (S.comap (riemannRochSpace D).subtype).dualAnnihilator

theorem mem_missing {D : Divisor k F} {S : Submodule k F}
    {φ : Module.Dual k ↥(riemannRochSpace D)} :
    φ ∈ missing D S ↔ ∀ x (hx : x ∈ riemannRochSpace D), x ∈ S → φ ⟨x, hx⟩ = 0 := by
  unfold missing
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx hxS; exact h ⟨x, hx⟩ hxS
  · intro h w hw; exact h w.1 w.2 hw

theorem finrank_missing (hF : IsFunctionField k F) (D : Divisor k F) (S : Submodule k F) :
    finrank k ↥(missing D S) + finrank k ↥(riemannRochSpace D ⊓ S) =
      finrank k ↥(riemannRochSpace D) := by
  haveI := finiteDimensional_riemannRochSpace hF D
  unfold missing
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (S.comap (riemannRochSpace D).subtype)
  have h2 := Submodule.finrank_map_subtype_eq (riemannRochSpace D)
    (S.comap (riemannRochSpace D).subtype)
  rw [Submodule.map_comap_subtype] at h2
  omega

theorem eq_zero_of_kills_zero {D : Divisor k F} {φ : Module.Dual k ↥(riemannRochSpace D)}
    (h : Kills D 0 φ) : φ = 0 :=
  LinearMap.ext fun x => by simpa using h x.1 x.2 (by simpa using x.2)

/-! ### The members of `J` on a shortest support form a line -/

theorem finrank_kills_le_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : ∀ P : Place k F, P.degree = 1) {D Z₀ : Divisor k F}
    (J : Submodule k (Module.Dual k ↥(riemannRochSpace D))) (hZ₀ : 0 ≤ Z₀)
    (hmin : ∀ φ ∈ J, φ ≠ 0 → ∀ Z', 0 ≤ Z' → Kills D Z' φ →
      Divisor.degree Z₀ ≤ Divisor.degree Z')
    (hns : 2 * (genus k F : ℤ) - 2 < Divisor.degree (D - Z₀)) :
    finrank k ↥(J ⊓ missing D (riemannRochSpace (D - Z₀))) ≤ 1 := by
  classical
  by_cases hex1 : ∃ φ₁ ∈ J ⊓ missing D (riemannRochSpace (D - Z₀)), φ₁ ≠ 0
  swap
  · push Not at hex1
    have : J ⊓ missing D (riemannRochSpace (D - Z₀)) = ⊥ :=
      eq_bot_iff.mpr fun φ hφ => (Submodule.mem_bot k).mpr (hex1 φ hφ)
    rw [this, finrank_bot]; exact zero_le_one
  obtain ⟨φ₁, hφ₁, hφ₁0⟩ := hex1
  have hφ₁J : φ₁ ∈ J := (Submodule.mem_inf.mp hφ₁).1
  have hφ₁K : Kills D Z₀ φ₁ := mem_missing.mp (Submodule.mem_inf.mp hφ₁).2
  have hZne : Z₀ ≠ 0 := by
    rintro rfl; exact hφ₁0 (eq_zero_of_kills_zero hφ₁K)
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hZne
  have hP1 : 1 ≤ Z₀.coeff P := by
    have h1 : Z₀.coeff P ≠ 0 := WeilDivisor.mem_support_iff.mp hP
    have h2 : 0 ≤ Z₀.coeff P := by simpa using WeilDivisor.coeff_le_coeff hZ₀ P
    omega
  have hZ'0 : 0 ≤ Z₀ - WeilDivisor.ofPoint P := sub_point_nonneg hZ₀ hP1
  have hdegZ' : Divisor.degree (Z₀ - WeilDivisor.ofPoint P) = Divisor.degree Z₀ - 1 := by
    rw [map_sub, Divisor.degree_ofPoint, hdeg P]; norm_num
  have hEq : D - (Z₀ - WeilDivisor.ofPoint P) = D - Z₀ + WeilDivisor.ofPoint P := by abel
  have hnk : ¬ Kills D (Z₀ - WeilDivisor.ofPoint P) φ₁ := by
    intro hk; have := hmin φ₁ hφ₁J hφ₁0 _ hZ'0 hk; omega
  simp only [Kills, not_forall] at hnk
  obtain ⟨g, hg, hg', hφg⟩ := hnk
  rw [hEq] at hg'
  have hgZ : g ∉ riemannRochSpace (D - Z₀) := fun h => hφg (hφ₁K g hg h)
  have hspan := sup_span_eq_of_point hF hex (hdeg P) hns hg' hgZ
  apply finrank_le_one ⟨φ₁, hφ₁⟩
  rintro ⟨φ, hφ⟩
  have hφJ : φ ∈ J := (Submodule.mem_inf.mp hφ).1
  have hφK : Kills D Z₀ φ := mem_missing.mp (Submodule.mem_inf.mp hφ).2
  obtain ⟨c, hc⟩ : ∃ c, c = φ ⟨g, hg⟩ / φ₁ ⟨g, hg⟩ := ⟨_, rfl⟩
  have hcg : c * φ₁ ⟨g, hg⟩ = φ ⟨g, hg⟩ := by rw [hc]; exact div_mul_cancel₀ _ hφg
  refine ⟨c, ?_⟩
  by_contra hne
  have hψ0 : φ - c • φ₁ ≠ 0 := by
    intro h; apply hne; apply Subtype.ext
    exact (sub_eq_zero.mp h).symm
  have hψJ : φ - c • φ₁ ∈ J := J.sub_mem hφJ (J.smul_mem c hφ₁J)
  have hψk : Kills D (Z₀ - WeilDivisor.ofPoint P) (φ - c • φ₁) := by
    intro f hf hf'
    rw [hEq, ← hspan] at hf'
    obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.mp hf'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hhD : h ∈ riemannRochSpace D := riemannRochSpace_mono (sub_le_self D hZ₀) hh
    have hsplit : (⟨h + t • g, hf⟩ : ↥(riemannRochSpace D)) = ⟨h, hhD⟩ + t • ⟨g, hg⟩ := rfl
    rw [hsplit]
    simp only [map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hφK h hhD hh,
      hφ₁K h hhD hh, smul_eq_mul, hcg]
    ring
  have := hmin _ hψJ hψ0 _ hZ'0 hψk
  omega

/-! ### The pairing `φ₀(x y u)` has radical `L(D_a − Z₀)` -/

theorem exists_mul_ne_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : ∀ P : Place k F, P.degree = 1) {D Da Du Z₀ : Divisor k F} (hD : D = Da + Da + Du)
    {φ : Module.Dual k ↥(riemannRochSpace D)} (hmin : IsMinSupp D Z₀ φ)
    {u : F} (hu : u ∈ riemannRochSpace Du)
    (huZ : ∀ P ∈ Z₀.support, u ∉ riemannRochSpace (Du - WeilDivisor.ofPoint P))
    (hnsa : 2 * (genus k F : ℤ) - 2 < Divisor.degree Da - Divisor.degree Z₀)
    (hnsD : 2 * (genus k F : ℤ) - 2 < Divisor.degree D - Divisor.degree Z₀)
    {x : F} (hx : x ∈ riemannRochSpace Da) (hxZ : x ∉ riemannRochSpace (Da - Z₀)) :
    ∃ y ∈ riemannRochSpace Da, ∃ h : x * y * u ∈ riemannRochSpace D, φ ⟨x * y * u, h⟩ ≠ 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hxZ (Submodule.zero_mem _)
  have hxv := mem_riemannRochSpace_iff.mp hx
  obtain ⟨P, hP⟩ : ∃ P : Place k F, exp ((Da - Z₀).coeff P) < P.valuation x := by
    by_contra h
    push Not at h
    exact hxZ (mem_riemannRochSpace_iff.mpr h)
  have hxP := hxv P
  rw [P.valuation_eq_exp_neg_ord hx0, exp_le_exp] at hxP
  rw [P.valuation_eq_exp_neg_ord hx0, exp_lt_exp, WeilDivisor.coeff_sub] at hP
  obtain ⟨s, hs⟩ : ∃ s, s = P.ord x + Da.coeff P := ⟨_, rfl⟩
  have hZP0 : 0 ≤ Z₀.coeff P := by simpa using WeilDivisor.coeff_le_coeff hmin.1 P
  have hPsupp : P ∈ Z₀.support := by
    rw [WeilDivisor.mem_support_iff]; omega
  obtain ⟨Y, hY⟩ : ∃ Y : Divisor k F, Y = Z₀ - (s + 1) • WeilDivisor.ofPoint P := ⟨_, rfl⟩
  have hYc : ∀ Q, Y.coeff Q = Z₀.coeff Q - (s + 1) * (WeilDivisor.ofPoint P).coeff Q := by
    intro Q; rw [hY, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
  have hdegY : Divisor.degree Y = Divisor.degree Z₀ - (s + 1) := by
    rw [hY, map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg P]; push_cast; ring
  have hY0 : 0 ≤ Y := by
    rw [WeilDivisor.le_iff]; intro Q
    rw [WeilDivisor.coeff_zero, hYc]
    by_cases hQ : Q = P
    · rw [hQ, WeilDivisor.coeff_ofPoint_self]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ]
      simpa using WeilDivisor.coeff_le_coeff hmin.1 Q
  -- a function with exact order `Z₀(P) − s − 1` at `P`
  obtain ⟨y, hyE, hyE'⟩ := exists_mem_not_mem_point hF hex (hdeg P)
    (E := Da - Y - WeilDivisor.ofPoint P) (by
      rw [map_sub, map_sub, hdegY, Divisor.degree_ofPoint, hdeg P]; push_cast; omega)
  rw [sub_add_cancel] at hyE
  have hyDa : y ∈ riemannRochSpace Da := riemannRochSpace_mono (sub_le_self Da hY0) hyE
  have hvy := valuation_eq_of_mem_not_mem hyE hyE'
  have hvu := valuation_eq_of_mem_not_mem hu (huZ P hPsupp)
  have hvx : P.valuation x = exp (Da.coeff P - s) := by
    rw [P.valuation_eq_exp_neg_ord hx0]; congr 1; omega
  have hf : x * y * u ∈ riemannRochSpace D := by
    rw [hD]; exact mul_mem_riemannRochSpace_add (mul_mem_riemannRochSpace_add hx hyDa) hu
  refine ⟨y, hyDa, hf, ?_⟩
  have hfP : x * y * u ∈ riemannRochSpace (D - Z₀ + WeilDivisor.ofPoint P) := by
    rw [mem_riemannRochSpace_iff]; intro Q
    rw [map_mul, map_mul]
    by_cases hQ : Q = P
    · rw [hQ, hvx, hvy, hvu, ← exp_add, ← exp_add, exp_le_exp]
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hYc,
        WeilDivisor.coeff_ofPoint_self, hD]
      omega
    · have h1 := (mem_riemannRochSpace_iff.mp hx) Q
      have h2 := (mem_riemannRochSpace_iff.mp hyE) Q
      have h3 := (mem_riemannRochSpace_iff.mp hu) Q
      calc Q.valuation x * Q.valuation y * Q.valuation u
          ≤ exp (Da.coeff Q) * exp ((Da - Y).coeff Q) * exp (Du.coeff Q) :=
            mul_le_mul' (mul_le_mul' h1 h2) h3
        _ = exp (Da.coeff Q + (Da - Y).coeff Q + Du.coeff Q) := by rw [exp_add, exp_add]
        _ ≤ exp ((D - Z₀ + WeilDivisor.ofPoint P).coeff Q) := by
            rw [exp_le_exp]
            simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hYc,
              WeilDivisor.coeff_ofPoint_of_ne hQ, hD]
            omega
  have hfZ : x * y * u ∉ riemannRochSpace (D - Z₀) := by
    intro h
    have h' := (mem_riemannRochSpace_iff.mp h) P
    rw [map_mul, map_mul, hvx, hvy, hvu, ← exp_add, ← exp_add, exp_le_exp] at h'
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hYc,
      WeilDivisor.coeff_ofPoint_self, hD] at h'
    omega
  have hP1 : 1 ≤ Z₀.coeff P := by omega
  have hZ'0 : 0 ≤ Z₀ - WeilDivisor.ofPoint P := sub_point_nonneg hmin.1 hP1
  have hnk : ¬ Kills D (Z₀ - WeilDivisor.ofPoint P) φ := by
    intro hk
    have := hmin.2.2 _ hZ'0 hk
    rw [map_sub, Divisor.degree_ofPoint, hdeg P] at this
    push_cast at this; omega
  simp only [Kills, not_forall] at hnk
  obtain ⟨g, hg, hg', hφg⟩ := hnk
  have hEq : D - (Z₀ - WeilDivisor.ofPoint P) = D - Z₀ + WeilDivisor.ofPoint P := by abel
  rw [hEq] at hg'
  have hspan := sup_span_eq_of_point hF hex (hdeg P) (by rw [map_sub]; omega) hfP hfZ
  rw [← hspan] at hg'
  obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.mp hg'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
  intro hφf
  apply hφg
  have hhD : h ∈ riemannRochSpace D := riemannRochSpace_mono (sub_le_self D hmin.1) hh
  have hsplit : (⟨h + t • (x * y * u), hg⟩ : ↥(riemannRochSpace D)) =
      ⟨h, hhD⟩ + t • ⟨x * y * u, hf⟩ := rfl
  rw [hsplit, map_add, map_smul, hφf, smul_zero, add_zero]
  exact hmin.2.1 h hhD hh

/-! ### The isotropic bound -/

/-- The bilinear form `(x, y) ↦ Φ (x y u)`. -/
noncomputable def mulForm (Φ : F →ₗ[k] k) (u : F) : F →ₗ[k] F →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => Φ (x * y * u))
    (fun x₁ x₂ y => by simp only [add_mul, map_add])
    (fun c x y => by simp only [smul_mul_assoc, map_smul])
    (fun x y₁ y₂ => by simp only [mul_add, add_mul, map_add])
    (fun c x y => by simp only [mul_smul_comm, smul_mul_assoc, map_smul])

/-- `V_a` is isotropic for `φ₀(x y u)`, whose radical on `L(D_a)` is `L(D_a − Z₀)`; hence `V_a`
meets `L(D_a − Z₀)` in codimension at most `deg Z₀ / 2`. -/
theorem isotropic_bound (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : ∀ P : Place k F, P.degree = 1) {D Da Du Z₀ : Divisor k F} (hD : D = Da + Da + Du)
    {φ : Module.Dual k ↥(riemannRochSpace D)} (hmin : IsMinSupp D Z₀ φ)
    {u : F} (hu : u ∈ riemannRochSpace Du)
    (huZ : ∀ P ∈ Z₀.support, u ∉ riemannRochSpace (Du - WeilDivisor.ofPoint P))
    (hnsa : 2 * (genus k F : ℤ) - 2 < Divisor.degree Da - Divisor.degree Z₀)
    (hnsD : 2 * (genus k F : ℤ) - 2 < Divisor.degree D - Divisor.degree Z₀)
    (Va Vj : Submodule k F) (hVa : Va ≤ riemannRochSpace Da) (hVj : Vj ≤ riemannRochSpace D)
    (hφV : ∀ x (hx : x ∈ riemannRochSpace D), x ∈ Vj → φ ⟨x, hx⟩ = 0)
    (huV : ∀ x ∈ Va, ∀ y ∈ Va, x * y * u ∈ Vj) :
    2 * ((finrank k ↥Va : ℤ) - finrank k ↥(Va ⊓ riemannRochSpace (Da - Z₀))) ≤
      Divisor.degree Z₀ := by
  classical
  haveI := finiteDimensional_riemannRochSpace hF Da
  haveI := finiteDimensional_riemannRochSpace hF (Da - Z₀)
  haveI : FiniteDimensional k ↥Va := Submodule.finiteDimensional_of_le hVa
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend φ
  have hΦφ : ∀ f (hf : f ∈ riemannRochSpace D), Φ f = φ ⟨f, hf⟩ := fun f hf =>
    LinearMap.congr_fun hΦ ⟨f, hf⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ↥Va →ₗ[k] Module.Dual k ↥(riemannRochSpace Da),
      ∀ w e, Θ w e = Φ ((w : F) * e * u) :=
    ⟨(mulForm Φ u).domRestrict₁₂ Va (riemannRochSpace Da), fun _ _ => rfl⟩
  have hker : (LinearMap.ker Θ).map Va.subtype ≤ Va ⊓ riemannRochSpace (Da - Z₀) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w.2, ?_⟩
    by_contra hwZ
    obtain ⟨y, hy, hf, hne⟩ :=
      exists_mul_ne_zero hF hex hdeg hD hmin hu huZ hnsa hnsD (hVa w.2) hwZ
    apply hne
    rw [← hΦφ _ hf]
    have := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) ⟨y, hy⟩
    rw [hΘ] at this
    simpa using this
  have hrk := LinearMap.finrank_range_add_finrank_ker Θ
  have hkerle : finrank k ↥(LinearMap.ker Θ) ≤
      finrank k ↥(Va ⊓ riemannRochSpace (Da - Z₀)) := by
    rw [← Submodule.finrank_map_subtype_eq Va (LinearMap.ker Θ)]
    exact Submodule.finrank_mono hker
  have hrange : LinearMap.range Θ ≤ missing Da (Va ⊔ riemannRochSpace (Da - Z₀)) := by
    rintro _ ⟨w, rfl⟩
    rw [mem_missing]
    intro e he heS
    rw [hΘ]
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Submodule.mem_sup.mp heS
    rw [mul_add, add_mul, map_add]
    have h1 : (w : F) * e₁ * u ∈ Vj := huV _ w.2 _ he₁
    have h2 : (w : F) * e₂ * u ∈ riemannRochSpace (D - Z₀) := by
      have := mul_mem_riemannRochSpace_add (mul_mem_riemannRochSpace_add (hVa w.2) he₂) hu
      have heq : Da + (Da - Z₀) + Du = D - Z₀ := by rw [hD]; abel
      rwa [heq] at this
    have h2D : (w : F) * e₂ * u ∈ riemannRochSpace D :=
      riemannRochSpace_mono (sub_le_self D hmin.1) h2
    rw [hΦφ _ (hVj h1), hΦφ _ h2D, hφV _ _ h1, hmin.2.1 _ h2D h2, add_zero]
  have hrangele := Submodule.finrank_mono hrange
  have hS := finrank_missing hF Da (Va ⊔ riemannRochSpace (Da - Z₀))
  have hinf : riemannRochSpace Da ⊓ (Va ⊔ riemannRochSpace (Da - Z₀)) =
      Va ⊔ riemannRochSpace (Da - Z₀) :=
    inf_eq_right.mpr (sup_le hVa (riemannRochSpace_mono (sub_le_self Da hmin.1)))
  rw [hinf] at hS
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq Va (riemannRochSpace (Da - Z₀))
  have hm0 := Divisor.degree_nonneg hmin.1
  have e1 := dim_eq_of_two_genus_lt hF hex Da (by omega)
  have e2 := dim_eq_of_two_genus_lt hF hex (Da - Z₀) (by rw [map_sub]; omega)
  rw [Divisor.dim_def] at e1 e2
  rw [map_sub] at e2
  omega

/-! ### The defect bound -/

/-- **Lemma `terminal`, the defect space.** Let `L(D − Z) ⊆ V_j` for an effective `Z` missing
`Γ`, with `w ∈ L(D_b)` and `u ∈ L(D_u)` of exact order on `Z`, `V_a w ⊆ V_j`,
`V_a V_a u ⊆ V_j`, and `dim V_a ≥ deg D_a + 1 − g − c`. Then the space `J` of functionals on
`L(D)` vanishing on `V_j + L(D − Γ)` is zero or satisfies `2 dim J + t ≤ 2 (c + g)`, where
`t = deg D − deg Γ`; that is, `dim J ≤ B − ⌈t/2⌉` with `B = c + g`. -/
theorem defect_bound (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hdeg : ∀ P : Place k F, P.degree = 1)
    {D Da Db Du : Divisor k F} (hDb : D = Da + Db) (hDu : D = Da + Da + Du)
    (Va Vj : Submodule k F) (hVa : Va ≤ riemannRochSpace Da) (hVj : Vj ≤ riemannRochSpace D)
    {w u : F} (hw : w ∈ riemannRochSpace Db) (hw0 : w ≠ 0) (hu : u ∈ riemannRochSpace Du)
    (hwV : ∀ x ∈ Va, x * w ∈ Vj) (huV : ∀ x ∈ Va, ∀ y ∈ Va, x * y * u ∈ Vj)
    {Z : Divisor k F} (hZ0 : 0 ≤ Z) (hZV : riemannRochSpace (D - Z) ≤ Vj)
    (hwZ : ∀ P ∈ Z.support, w ∉ riemannRochSpace (Db - WeilDivisor.ofPoint P))
    (huZ : ∀ P ∈ Z.support, u ∉ riemannRochSpace (Du - WeilDivisor.ofPoint P))
    {Γ : Divisor k F} (hΓ0 : 0 ≤ Γ) (hZΓ : Z ⊓ Γ = 0) (c : ℤ)
    (hVa_dim : Divisor.degree Da + 1 - genus k F - c ≤ finrank k ↥Va)
    (hnsa : 2 * (genus k F : ℤ) - 2 < Divisor.degree Da - Divisor.degree Z)
    (hnsD : 2 * (genus k F : ℤ) - 2 < Divisor.degree D - 2 * Divisor.degree Z) :
    finrank k ↥(missing D (Vj ⊔ riemannRochSpace (D - Γ))) = 0 ∨
      2 * (finrank k ↥(missing D (Vj ⊔ riemannRochSpace (D - Γ))) : ℤ) +
        (Divisor.degree D - Divisor.degree Γ) ≤ 2 * (c + genus k F) := by
  classical
  haveI := finiteDimensional_riemannRochSpace hF D
  obtain ⟨J, hJ⟩ : ∃ J, J = missing D (Vj ⊔ riemannRochSpace (D - Γ)) := ⟨_, rfl⟩
  rw [← hJ]
  have hmemJ : ∀ φ, φ ∈ J ↔ ∀ x (hx : x ∈ riemannRochSpace D),
      x ∈ Vj ⊔ riemannRochSpace (D - Γ) → φ ⟨x, hx⟩ = 0 := by
    intro φ; rw [hJ]; exact mem_missing
  by_cases hf0 : finrank k ↥J = 0
  · left; exact hf0
  right
  have hJne : J ≠ ⊥ := by rintro rfl; exact hf0 (finrank_bot k _)
  have hJZ : ∀ φ ∈ J, Kills D Z φ := fun φ hφ f hf hfZ =>
    (hmemJ φ).mp hφ f hf (Submodule.mem_sup_left (hZV hfZ))
  have hJΓ : ∀ φ ∈ J, Kills D Γ φ := fun φ hφ f hf hfΓ =>
    (hmemJ φ).mp hφ f hf (Submodule.mem_sup_right hfΓ)
  have hJV : ∀ φ ∈ J, ∀ x (hx : x ∈ riemannRochSpace D), x ∈ Vj → φ ⟨x, hx⟩ = 0 :=
    fun φ hφ x hx hxV => (hmemJ φ).mp hφ x hx (Submodule.mem_sup_left hxV)
  -- a nonzero member of shortest support
  have hexn : ∃ n : ℕ, ∃ φ ∈ J, φ ≠ 0 ∧ ∃ Z', 0 ≤ Z' ∧ Kills D Z' φ ∧
      Divisor.degree Z' = n := by
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJne
    exact ⟨(Divisor.degree Z).toNat, φ, hφ, hφ0, Z, hZ0, hJZ φ hφ,
      (Int.toNat_of_nonneg (Divisor.degree_nonneg hZ0)).symm⟩
  obtain ⟨φ₀, hφ₀J, hφ₀0, Z₀, hZ₀0, hZ₀k, hZ₀n⟩ := Nat.find_spec hexn
  have hmin : ∀ φ ∈ J, φ ≠ 0 → ∀ Z', 0 ≤ Z' → Kills D Z' φ →
      Divisor.degree Z₀ ≤ Divisor.degree Z' := by
    intro φ hφ hφ0 Z' h0' hk'
    have := Nat.find_min' hexn ⟨φ, hφ, hφ0, Z', h0', hk',
      (Int.toNat_of_nonneg (Divisor.degree_nonneg h0')).symm⟩
    have := Divisor.degree_nonneg h0'
    omega
  have hmin₀ : IsMinSupp D Z₀ φ₀ := ⟨hZ₀0, hZ₀k, hmin φ₀ hφ₀J hφ₀0⟩
  have hm₀Z : Divisor.degree Z₀ ≤ Divisor.degree Z := hmin φ₀ hφ₀J hφ₀0 Z hZ0 (hJZ φ₀ hφ₀J)
  have hm₀0 := Divisor.degree_nonneg hZ₀0
  have hZ₀Z : Z₀ ≤ Z := hmin₀.le hF hex hZ0 (hJZ φ₀ hφ₀J) (by
    have h1 := degree_sup_add_degree_inf Z₀ Z
    have h2 := Divisor.degree_nonneg (le_inf hZ₀0 hZ0)
    rw [map_sub]; omega)
  have hsupp : ∀ P ∈ Z₀.support, P ∈ Z.support := by
    intro P hP
    rw [WeilDivisor.mem_support_iff] at hP ⊢
    have h1 := WeilDivisor.coeff_le_coeff hZ₀Z P
    have h2 : 0 ≤ Z₀.coeff P := by simpa using WeilDivisor.coeff_le_coeff hZ₀0 P
    omega
  -- the shortest support is long: `m₀ ≥ t − 2g + 2`
  have hm₀t : Divisor.degree D - Divisor.degree Γ - 2 * (genus k F : ℤ) + 2 ≤
      Divisor.degree Z₀ := by
    by_contra hlt
    push Not at hlt
    have hinf0 : Z₀ ⊓ Γ = 0 :=
      le_antisymm ((inf_le_inf_right Γ hZ₀Z).trans hZΓ.le) (le_inf hZ₀0 hΓ0)
    have hk := Kills.inf hF hex hZ₀0 hΓ0 hZ₀k (hJΓ φ₀ hφ₀J) (by
      have h1 := degree_sup_add_degree_inf Z₀ Γ
      rw [hinf0, map_zero] at h1
      rw [map_sub]; omega)
    rw [hinf0] at hk
    exact hφ₀0 (eq_zero_of_kills_zero hk)
  -- the isotropic bound
  have hiso := isotropic_bound hF hex hdeg hDu hmin₀ hu (fun P hP => huZ P (hsupp P hP))
    (by omega) (by omega) Va Vj hVa hVj (hJV φ₀ hφ₀J) huV
  -- the members of `J` on `Z₀` form a line
  have hline := finrank_kills_le_one hF hex hdeg J hZ₀0 hmin (by rw [map_sub]; omega)
  -- restriction to `L(D − Z₀)`
  have hle₀ : riemannRochSpace (D - Z₀) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self D hZ₀0)
  haveI := finiteDimensional_riemannRochSpace hF (D - Z₀)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Module.Dual k ↥(riemannRochSpace D) →ₗ[k]
      Module.Dual k ↥(riemannRochSpace (D - Z₀)),
      ∀ φ x, ρ φ x = φ (Submodule.inclusion hle₀ x) :=
    ⟨(Submodule.inclusion hle₀).dualMap, fun _ _ => rfl⟩
  have hrk := finrank_map_add_inf_ker_aux ρ J
  have hker : J ⊓ LinearMap.ker ρ ≤ J ⊓ missing D (riemannRochSpace (D - Z₀)) := by
    rintro φ ⟨hφJ, hφ⟩
    refine ⟨hφJ, mem_missing.mpr ?_⟩
    intro f hf hfZ
    have := LinearMap.congr_fun (LinearMap.mem_ker.mp hφ) ⟨f, hfZ⟩
    rw [hρ] at this
    exact this
  have hkerle : finrank k ↥(J ⊓ LinearMap.ker ρ) ≤ 1 :=
    (Submodule.finrank_mono hker).trans hline
  have hrange : J.map ρ ≤ missing (D - Z₀) Vj := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [mem_missing]
    intro x hx hxV
    rw [hρ]
    exact hJV φ hφ x (hle₀ hx) hxV
  have hrangele := Submodule.finrank_mono hrange
  have hmis := finrank_missing hF (D - Z₀) Vj
  -- a lower bound for `V_j ∩ L(D − Z₀)`
  obtain ⟨T, hT⟩ : ∃ T : Submodule k F,
      T = (Va ⊓ riemannRochSpace (Da - Z₀)).map (LinearMap.mulRight k w) := ⟨_, rfl⟩
  haveI := finiteDimensional_riemannRochSpace hF (Da - Z₀)
  haveI : FiniteDimensional k ↥T := by rw [hT]; infer_instance
  have hTS : T ⊔ riemannRochSpace (D - Z) ≤ riemannRochSpace (D - Z₀) ⊓ Vj := by
    rw [hT]
    apply sup_le
    · rintro _ ⟨x, ⟨hxV, hxZ⟩, rfl⟩
      refine ⟨?_, hwV x hxV⟩
      have := mul_mem_riemannRochSpace_add hxZ hw
      have heq : Da - Z₀ + Db = D - Z₀ := by rw [hDb]; abel
      rw [heq] at this
      exact this
    · exact le_inf (riemannRochSpace_mono (sub_le_sub_left hZ₀Z D)) hZV
  have hTinj : finrank k ↥T = finrank k ↥(Va ⊓ riemannRochSpace (Da - Z₀)) := by
    rw [hT]
    have hinj : Function.Injective (LinearMap.mulRight k w) := fun x y h =>
      mul_right_cancel₀ hw0 h
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have hTZ : T ⊓ riemannRochSpace (D - Z) ≤
      (riemannRochSpace (Da - Z)).map (LinearMap.mulRight k w) := by
    rw [hT]
    rintro _ ⟨⟨x, ⟨hxV, hxZ⟩, rfl⟩, hxwZ⟩
    refine ⟨x, ?_, rfl⟩
    rw [SetLike.mem_coe]
    simp only [LinearMap.mulRight_apply, SetLike.mem_coe] at hxwZ
    rw [mem_riemannRochSpace_iff] at hxwZ ⊢
    intro P
    by_cases hP : P ∈ Z.support
    · have hvw := valuation_eq_of_mem_not_mem hw (hwZ P hP)
      have := val_le_of_mul hvw (hxwZ P)
      convert this using 2
      simp only [WeilDivisor.coeff_sub, hDb, WeilDivisor.coeff_add]
      ring
    · have hZP : Z.coeff P = 0 := by
        rwa [WeilDivisor.mem_support_iff, not_not] at hP
      have := (mem_riemannRochSpace_iff.mp
        (riemannRochSpace_mono (sub_le_self Da hZ₀0) hxZ)) P
      rwa [WeilDivisor.coeff_sub, hZP, sub_zero]
  have hTZle : finrank k ↥(T ⊓ riemannRochSpace (D - Z)) ≤
      finrank k ↥(riemannRochSpace (Da - Z)) := by
    haveI := finiteDimensional_riemannRochSpace hF (Da - Z)
    exact (Submodule.finrank_mono hTZ).trans (Submodule.finrank_map_le _ _)
  haveI := finiteDimensional_riemannRochSpace hF (D - Z)
  have hsupT := Submodule.finrank_sup_add_finrank_inf_eq T (riemannRochSpace (D - Z))
  have hTSle := Submodule.finrank_mono hTS
  -- Riemann–Roch in the nonspecial range
  have eD₀ := dim_eq_of_two_genus_lt hF hex (D - Z₀) (by rw [map_sub]; omega)
  have eDZ := dim_eq_of_two_genus_lt hF hex (D - Z) (by rw [map_sub]; omega)
  have eaZ := dim_eq_of_two_genus_lt hF hex (Da - Z) (by rw [map_sub]; omega)
  rw [Divisor.dim_def, map_sub] at eD₀ eDZ eaZ
  omega

end Castelnuovo
