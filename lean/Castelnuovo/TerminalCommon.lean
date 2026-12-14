import Castelnuovo.TerminalAdele

/-!
# Lemma `terminal`, second step: one divisor for all missing functionals

Source: `linear_ranges.tex`, Section 7, Lemma `terminal`, end of the paragraph "A common divisor
for the missing functionals": divisors of length at most `6c` impose independent conditions on
`U_j`, so the shortest support of a functional is unique; a general combination of two
functionals has as support the union of their supports; a functional of longest shortest
support then supports them all, giving `Z` of length `≤ 2c` with `U_j(−Z) ⊆ V^j`.

A support of `φ ∈ L(D)^∨` is an effective `Z` with `φ ⊥ L(D − Z)` (`Kills`). The uniqueness
is the identity `L(D − Z₁ ⊓ Z₂) = L(D − Z₁) + L(D − Z₂)`, a dimension count with Riemann–Roch
in the nonspecial range (`Kills.inf`).
-/

namespace Castelnuovo

open Module TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- `ℓ(E) = deg E + 1 − g` once `deg E > 2g − 2`. -/
theorem dim_eq_of_two_genus_lt (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (E : Divisor k F) (h : 2 * (genus k F : ℤ) - 2 < Divisor.degree E) :
    (Divisor.dim E : ℤ) = Divisor.degree E + 1 - genus k F := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hRR := hW E
  have hdegW := hW.degree_eq hF hex
  have hWE : Divisor.degree (W - E) < 0 := by rw [map_sub, hdegW]; omega
  rw [Divisor.dim_eq_zero_of_degree_neg hF hWE] at hRR
  push_cast at hRR
  omega

theorem coeff_inf (A B : Divisor k F) (P : Place k F) :
    (A ⊓ B).coeff P = min (A.coeff P) (B.coeff P) := Finsupp.inf_apply _ _ _

theorem coeff_sup (A B : Divisor k F) (P : Place k F) :
    (A ⊔ B).coeff P = max (A.coeff P) (B.coeff P) := Finsupp.sup_apply _ _ _

theorem riemannRochSpace_inf (A B : Divisor k F) :
    riemannRochSpace (A ⊓ B) = riemannRochSpace A ⊓ riemannRochSpace B := by
  ext f
  simp only [Submodule.mem_inf, mem_riemannRochSpace_iff]
  constructor
  · intro h
    exact ⟨fun P => (h P).trans (WithZero.exp_le_exp.mpr
        (AlgebraicGeometry.WeilDivisor.coeff_le_coeff inf_le_left P)),
      fun P => (h P).trans (WithZero.exp_le_exp.mpr
        (AlgebraicGeometry.WeilDivisor.coeff_le_coeff inf_le_right P))⟩
  · rintro ⟨h1, h2⟩ P
    rw [coeff_inf]
    rcases min_choice (A.coeff P) (B.coeff P) with h | h <;> rw [h]
    exacts [h1 P, h2 P]

theorem degree_sup_add_degree_inf (A B : Divisor k F) :
    Divisor.degree (A ⊔ B) + Divisor.degree (A ⊓ B) = Divisor.degree A + Divisor.degree B := by
  rw [← map_add, ← map_add]
  congr 1
  apply AlgebraicGeometry.WeilDivisor.ext
  intro P
  rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_add,
    coeff_sup, coeff_inf]
  omega

/-- `φ` vanishes on `L(D − Z)`. -/
def Kills (D Z : Divisor k F) (φ : Module.Dual k ↥(riemannRochSpace D)) : Prop :=
  ∀ f (hf : f ∈ riemannRochSpace D), f ∈ riemannRochSpace (D - Z) → φ ⟨f, hf⟩ = 0

theorem Kills.mono {D Z Z' : Divisor k F} {φ : Module.Dual k ↥(riemannRochSpace D)}
    (h : Kills D Z φ) (hZ : Z ≤ Z') : Kills D Z' φ :=
  fun f hf hf' => h f hf (riemannRochSpace_mono (sub_le_sub_left hZ D) hf')

theorem Kills.lin {D Z : Divisor k F} {φ ψ : Module.Dual k ↥(riemannRochSpace D)}
    (hφ : Kills D Z φ) (hψ : Kills D Z ψ) (a b : k) : Kills D Z (a • φ + b • ψ) := by
  intro f hf hf'
  simp [hφ f hf hf', hψ f hf hf']

theorem kills_zero (D Z : Divisor k F) : Kills D Z (0 : Module.Dual k ↥(riemannRochSpace D)) :=
  fun _ _ _ => rfl

/-- **Uniqueness of short supports**: in the nonspecial range, two supports meet in a support. -/
theorem Kills.inf (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D Z₁ Z₂ : Divisor k F} {φ : Module.Dual k ↥(riemannRochSpace D)} (h0₁ : 0 ≤ Z₁)
    (h0₂ : 0 ≤ Z₂) (h₁ : Kills D Z₁ φ) (h₂ : Kills D Z₂ φ)
    (hns : 2 * (genus k F : ℤ) - 2 < Divisor.degree (D - (Z₁ ⊔ Z₂))) :
    Kills D (Z₁ ⊓ Z₂) φ := by
  haveI := finiteDimensional_riemannRochSpace hF (D - Z₁)
  haveI := finiteDimensional_riemannRochSpace hF (D - Z₂)
  haveI := finiteDimensional_riemannRochSpace hF (D - Z₁ ⊓ Z₂)
  have hle : riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂) ≤
      riemannRochSpace (D - Z₁ ⊓ Z₂) :=
    sup_le (riemannRochSpace_mono (sub_le_sub_left inf_le_left D))
      (riemannRochSpace_mono (sub_le_sub_left inf_le_right D))
  have hinf : riemannRochSpace (D - Z₁) ⊓ riemannRochSpace (D - Z₂) =
      riemannRochSpace (D - Z₁ ⊔ Z₂) := by
    rw [← riemannRochSpace_inf]
    congr 1
    apply AlgebraicGeometry.WeilDivisor.ext
    intro P
    rw [coeff_inf, AlgebraicGeometry.WeilDivisor.coeff_sub, AlgebraicGeometry.WeilDivisor.coeff_sub,
      AlgebraicGeometry.WeilDivisor.coeff_sub, coeff_sup]
    omega
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (riemannRochSpace (D - Z₁))
    (riemannRochSpace (D - Z₂))
  rw [hinf] at hsi
  have hdeg := degree_sup_add_degree_inf Z₁ Z₂
  have hs1 : Divisor.degree (D - (Z₁ ⊔ Z₂)) ≤ Divisor.degree (D - Z₁) :=
    Divisor.degree_le_of_le (sub_le_sub_left le_sup_left D)
  have hs2 : Divisor.degree (D - (Z₁ ⊔ Z₂)) ≤ Divisor.degree (D - Z₂) :=
    Divisor.degree_le_of_le (sub_le_sub_left le_sup_right D)
  have hs3 : Divisor.degree (D - (Z₁ ⊔ Z₂)) ≤ Divisor.degree (D - Z₁ ⊓ Z₂) :=
    Divisor.degree_le_of_le (sub_le_sub_left (inf_le_left.trans le_sup_left) D)
  have e1 := dim_eq_of_two_genus_lt hF hex (D - Z₁) (by omega)
  have e2 := dim_eq_of_two_genus_lt hF hex (D - Z₂) (by omega)
  have e3 := dim_eq_of_two_genus_lt hF hex (D - Z₁ ⊓ Z₂) (by omega)
  have e4 := dim_eq_of_two_genus_lt hF hex (D - (Z₁ ⊔ Z₂)) hns
  rw [Divisor.dim_def] at e1 e2 e3 e4
  simp only [map_sub] at e1 e2 e3 e4
  have heq : riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂) =
      riemannRochSpace (D - Z₁ ⊓ Z₂) := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have : (finrank k ↥(riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂)) : ℤ) =
        finrank k ↥(riemannRochSpace (D - Z₁ ⊓ Z₂)) := by
      have hsi' : (finrank k ↥(riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂)) : ℤ) +
          finrank k ↥(riemannRochSpace (D - Z₁ ⊔ Z₂)) =
          finrank k ↥(riemannRochSpace (D - Z₁)) + finrank k ↥(riemannRochSpace (D - Z₂)) := by
        exact_mod_cast hsi
      omega
    exact_mod_cast this
  intro f hf hf'
  rw [← heq] at hf'
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hf'
  have hf₁D : f₁ ∈ riemannRochSpace D := riemannRochSpace_mono (sub_le_self D h0₁) hf₁
  have hf₂D : f₂ ∈ riemannRochSpace D := riemannRochSpace_mono (sub_le_self D h0₂) hf₂
  have hsplit : (⟨f₁ + f₂, hf⟩ : ↥(riemannRochSpace D)) = ⟨f₁, hf₁D⟩ + ⟨f₂, hf₂D⟩ := rfl
  rw [hsplit, map_add, h₁ f₁ hf₁D hf₁, h₂ f₂ hf₂D hf₂, add_zero]

/-- A support of least degree. -/
def IsMinSupp (D Z : Divisor k F) (φ : Module.Dual k ↥(riemannRochSpace D)) : Prop :=
  0 ≤ Z ∧ Kills D Z φ ∧ ∀ Z', 0 ≤ Z' → Kills D Z' φ → Divisor.degree Z ≤ Divisor.degree Z'

theorem exists_minSupp {D Z₀ : Divisor k F} {φ : Module.Dual k ↥(riemannRochSpace D)}
    (h0 : 0 ≤ Z₀) (hk : Kills D Z₀ φ) :
    ∃ Z, IsMinSupp D Z φ ∧ Divisor.degree Z ≤ Divisor.degree Z₀ := by
  classical
  have hex : ∃ n : ℕ, ∃ Z, 0 ≤ Z ∧ Kills D Z φ ∧ Divisor.degree Z = n :=
    ⟨(Divisor.degree Z₀).toNat, Z₀, h0, hk, by
      rw [Int.toNat_of_nonneg (Divisor.degree_nonneg h0)]⟩
  obtain ⟨Z, hZ0, hZk, hZn⟩ := Nat.find_spec hex
  refine ⟨Z, ⟨hZ0, hZk, fun Z' h0' hk' => ?_⟩, ?_⟩
  · have hmin := Nat.find_min' hex ⟨Z', h0', hk', (Int.toNat_of_nonneg (Divisor.degree_nonneg h0')).symm⟩
    have := Divisor.degree_nonneg h0'
    omega
  · have hmin := Nat.find_min' hex ⟨Z₀, h0, hk, (Int.toNat_of_nonneg (Divisor.degree_nonneg h0)).symm⟩
    have := Divisor.degree_nonneg h0
    omega

/-- A least support lies below every support it can be compared with. -/
theorem IsMinSupp.le (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D Z Z' : Divisor k F} {φ : Module.Dual k ↥(riemannRochSpace D)} (hm : IsMinSupp D Z φ)
    (h0' : 0 ≤ Z') (hk' : Kills D Z' φ)
    (hns : 2 * (genus k F : ℤ) - 2 < Divisor.degree (D - (Z ⊔ Z'))) : Z ≤ Z' := by
  have hk := Kills.inf hF hex hm.1 h0' hm.2.1 hk' hns
  have hd := hm.2.2 (Z ⊓ Z') (le_inf hm.1 h0') hk
  have hd' := Divisor.degree_le_of_le (inf_le_left : Z ⊓ Z' ≤ Z)
  have heq := Divisor.eq_of_le_of_degree_eq hF (inf_le_left : Z ⊓ Z' ≤ Z) (le_antisymm hd' hd)
  exact inf_eq_left.mp heq

/-- **Lemma `terminal`, a common divisor.** Let `V_j ⊆ L(D)` and suppose every functional on
`L(D)` vanishing on `V_j` has a support of degree at most `2c`, with `deg D − 6c > 2g − 2` and
`k` infinite. Then one effective `Z` of degree at most `2c` has `L(D − Z) ⊆ V_j`. -/
theorem exists_common_support (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Infinite k] (D : Divisor k F) (Vj : Submodule k F) (hVj : Vj ≤ riemannRochSpace D)
    (c : ℕ) (h6 : 2 * (genus k F : ℤ) - 2 < Divisor.degree D - 6 * c)
    (hsupp : ∀ φ : Module.Dual k ↥(riemannRochSpace D),
      (∀ x (hx : x ∈ Vj), φ ⟨x, hVj hx⟩ = 0) →
      ∃ Z, 0 ≤ Z ∧ Divisor.degree Z ≤ 2 * c ∧ Kills D Z φ) :
    ∃ Z : Divisor k F, 0 ≤ Z ∧ Divisor.degree Z ≤ 2 * c ∧ riemannRochSpace (D - Z) ≤ Vj := by
  classical
  set J : Module.Dual k ↥(riemannRochSpace D) → Prop :=
    fun φ => ∀ x (hx : x ∈ Vj), φ ⟨x, hVj hx⟩ = 0 with hJ
  have hns : ∀ Y : Divisor k F, Divisor.degree Y ≤ 6 * c →
      2 * (genus k F : ℤ) - 2 < Divisor.degree (D - Y) := by
    intro Y hY; rw [map_sub]; omega
  -- least supports of members of `J` have degree at most `2c`
  have hmin2c : ∀ φ, J φ → ∀ Z, IsMinSupp D Z φ → Divisor.degree Z ≤ 2 * c := by
    intro φ hφ Z hZ
    obtain ⟨Z₀, h0, hd, hk⟩ := hsupp φ hφ
    exact (hZ.2.2 Z₀ h0 hk).trans hd
  have hminex : ∀ φ, J φ → ∃ Z, IsMinSupp D Z φ := by
    intro φ hφ
    obtain ⟨Z₀, h0, _, hk⟩ := hsupp φ hφ
    obtain ⟨Z, hZ, _⟩ := exists_minSupp h0 hk
    exact ⟨Z, hZ⟩
  -- a member of `J` whose least support has the largest degree
  let S : Finset ℕ := (Finset.range (2 * c + 1)).filter
    (fun n => ∃ φ, J φ ∧ ∃ Z, IsMinSupp D Z φ ∧ Divisor.degree Z = n)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, 0, fun x hx => rfl, 0, ⟨le_rfl, kills_zero D 0, fun Z' h0' _ => ?_⟩, ?_⟩
    · rw [map_zero]; exact Divisor.degree_nonneg h0'
    · simp
  set n := S.max' ⟨0, h0S⟩ with hn
  have hnS : n ∈ S := S.max'_mem _
  simp only [S, Finset.mem_filter, Finset.mem_range] at hnS
  obtain ⟨hn2c, φs, hφs, Zs, hZs, hZsn⟩ := hnS
  have hmax : ∀ ψ, J ψ → ∀ Z, IsMinSupp D Z ψ → Divisor.degree Z ≤ Divisor.degree Zs := by
    intro ψ hψ Z hZ
    have h2c := hmin2c ψ hψ Z hZ
    have h0 := Divisor.degree_nonneg hZ.1
    have hmem : (Divisor.degree Z).toNat ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ψ, hψ, Z, hZ, (Int.toNat_of_nonneg h0).symm⟩
    have := S.le_max' _ hmem
    rw [← hn] at this
    omega
  -- every member of `J` is killed by `Zs`
  have hall : ∀ ψ, J ψ → Kills D Zs ψ := by
    intro ψ hψ
    by_contra hnk
    obtain ⟨Zψ, hZψ⟩ := hminex ψ hψ
    obtain ⟨Y, hY⟩ : ∃ Y, Y = Zs ⊔ Zψ := ⟨_, rfl⟩
    have hZsY : Zs ≤ Y := hY ▸ le_sup_left
    have hZψY : Zψ ≤ Y := hY ▸ le_sup_right
    have hYcoeff : ∀ P, Y.coeff P = max (Zs.coeff P) (Zψ.coeff P) := fun P => by
      rw [hY]; exact coeff_sup _ _ _
    have hYdeg : Divisor.degree Y + Divisor.degree (Zs ⊓ Zψ) =
        Divisor.degree Zs + Divisor.degree Zψ := by
      rw [hY]; exact degree_sup_add_degree_inf _ _
    have hY0 : 0 ≤ Y := hZs.1.trans hZsY
    have hdY : Divisor.degree Y ≤ 4 * c := by
      have := Divisor.degree_nonneg (le_inf hZs.1 hZψ.1)
      have := hmin2c φs hφs Zs hZs
      have := hmin2c ψ hψ Zψ hZψ
      omega
    have hYne : Y ≠ Zs := by
      intro h
      apply hnk
      exact hZψ.2.1.mono (h ▸ hZψY)
    have hφY : Kills D Y φs := hZs.2.1.mono hZsY
    have hψY : Kills D Y ψ := hZψ.2.1.mono hZψY
    -- the bad parameters at a place of `Y`
    have hbad : ∀ P ∈ Y.support, Set.Subsingleton
        {t : k | Kills D (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) (φs + t • ψ)} := by
      intro P hP t₁ ht₁ t₂ ht₂
      by_contra hne
      have hYP : 0 < Y.coeff P := by
        have h1 : Y.coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
        have h2 : 0 ≤ Y.coeff P := by
          simpa using AlgebraicGeometry.WeilDivisor.coeff_le_coeff hY0 P
        omega
      have hYP0 : 0 ≤ Y - AlgebraicGeometry.WeilDivisor.ofPoint P := by
        rw [AlgebraicGeometry.WeilDivisor.le_iff]
        intro Q
        rw [AlgebraicGeometry.WeilDivisor.coeff_sub, AlgebraicGeometry.WeilDivisor.coeff_zero]
        by_cases hQ : Q = P
        · subst hQ
          rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]; omega
        · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ]
          simpa using AlgebraicGeometry.WeilDivisor.coeff_le_coeff hY0 Q
      have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
      have hψk : Kills D (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) ψ := by
        have := Kills.lin ht₁ ht₂ ((t₁ - t₂)⁻¹) (-(t₁ - t₂)⁻¹)
        have e : (t₁ - t₂)⁻¹ • (φs + t₁ • ψ) + (-(t₁ - t₂)⁻¹) • (φs + t₂ • ψ) = ψ := by
          ext f
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          field_simp
          ring
        rwa [e] at this
      have hφk : Kills D (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) φs := by
        have := Kills.lin ht₁ hψk 1 (-t₁)
        have e : (1 : k) • (φs + t₁ • ψ) + (-t₁) • ψ = φs := by
          ext f
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          ring
        rwa [e] at this
      have hle : Divisor.degree (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) ≤ 4 * c :=
        (Divisor.degree_le_of_le (sub_le_self Y
          (AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q => by
            rw [AlgebraicGeometry.WeilDivisor.coeff_zero]
            by_cases hQ : Q = P
            · subst hQ; rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]; omega
            · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ]))).trans hdY
      have hYmax : Y.coeff P = max (Zs.coeff P) (Zψ.coeff P) := hYcoeff P
      -- the place `P` carries the top coefficient of `Zs` or of `Zψ`
      have hcmp : ∀ (Z : Divisor k F) (χ : Module.Dual k ↥(riemannRochSpace D)),
          IsMinSupp D Z χ → Z ≤ Y → Z.coeff P = Y.coeff P →
          Kills D (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) χ → False := by
        intro Z χ hZ hZY hZP hk
        have hsupY : Z ⊔ (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) ≤ Y :=
          sup_le hZY (sub_le_self Y (AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q => by
            rw [AlgebraicGeometry.WeilDivisor.coeff_zero]
            by_cases hQ : Q = P
            · subst hQ; rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]; omega
            · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ]))
        have hle' := hZ.le hF hex hYP0 hk
          (hns _ ((Divisor.degree_le_of_le hsupY).trans (by omega)))
        have := AlgebraicGeometry.WeilDivisor.coeff_le_coeff hle' P
        rw [AlgebraicGeometry.WeilDivisor.coeff_sub,
          AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self] at this
        omega
      rcases le_total (Zψ.coeff P) (Zs.coeff P) with h | h
      · exact hcmp Zs φs hZs hZsY (by rw [hYmax]; omega) hφk
      · exact hcmp Zψ ψ hZψ hZψY (by rw [hYmax]; omega) hψk
    -- a good parameter
    have hfin : (⋃ P ∈ Y.support,
        {t : k | Kills D (Y - AlgebraicGeometry.WeilDivisor.ofPoint P) (φs + t • ψ)}).Finite :=
      Set.Finite.biUnion Y.support.finite_toSet fun P hP => (hbad P hP).finite
    obtain ⟨t, -, ht⟩ := (Set.infinite_univ.diff hfin).nonempty
    simp only [Set.mem_iUnion, not_exists] at ht
    set χ := φs + t • ψ with hχ
    have hχJ : J χ := by
      intro x hx
      simp [hχ, hφs x hx, hψ x hx]
    have hχY : Kills D Y χ := by
      have := Kills.lin hφY hψY 1 t
      simpa [hχ] using this
    obtain ⟨Sχ, hSχ⟩ := hminex χ hχJ
    have hdS := hmin2c χ hχJ Sχ hSχ
    have hkSY := Kills.inf hF hex hSχ.1 hY0 hSχ.2.1 hχY (hns _ (by
      have h1 := degree_sup_add_degree_inf Sχ Y
      have h2 := Divisor.degree_nonneg (le_inf hSχ.1 hY0)
      omega))
    have hYS : Y ≤ Sχ := by
      rw [AlgebraicGeometry.WeilDivisor.le_iff]
      intro P
      by_contra hlt
      push Not at hlt
      have hP : P ∈ Y.support := by
        rw [Finsupp.mem_support_iff]
        have := AlgebraicGeometry.WeilDivisor.coeff_le_coeff hSχ.1 P
        rw [AlgebraicGeometry.WeilDivisor.coeff_zero] at this
        exact fun h => by
          have h' : Y.coeff P = 0 := h
          omega
      apply ht P hP
      apply hkSY.mono
      rw [AlgebraicGeometry.WeilDivisor.le_iff]
      intro Q
      rw [coeff_inf, AlgebraicGeometry.WeilDivisor.coeff_sub]
      by_cases hQ : Q = P
      · subst hQ
        rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]
        omega
      · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ]
        omega
    have h1 := Divisor.degree_le_of_le hYS
    have h2 := hmax χ hχJ Sχ hSχ
    have h3 := Divisor.degree_le_of_le hZsY
    exact hYne (Divisor.eq_of_le_of_degree_eq hF hZsY (by omega)).symm
  -- conclusion
  refine ⟨Zs, hZs.1, hmin2c φs hφs Zs hZs, ?_⟩
  intro x hx
  by_contra hxV
  have hxD : x ∈ riemannRochSpace D := riemannRochSpace_mono (sub_le_self D hZs.1) hx
  have hnot : (⟨x, hxD⟩ : ↥(riemannRochSpace D)) ∉ Vj.comap (riemannRochSpace D).subtype :=
    fun h => hxV h
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hfJ : J f := by
    intro y hy
    have : f ⟨y, hVj hy⟩ ∈ (Vj.comap (riemannRochSpace D).subtype).map f :=
      Submodule.mem_map_of_mem (p := Vj.comap (riemannRochSpace D).subtype) hy
    rw [hmap] at this
    exact (Submodule.mem_bot k).mp this
  exact hf (hall f hfJ x hxD hx)

end Castelnuovo
