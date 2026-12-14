import Castelnuovo.TerminalDefect
import Castelnuovo.Numerics

/-!
# Lemma `terminal`

Source: `linear_ranges.tex`, Section 7, Lemma `terminal`:
for `j = a + b ≥ 2` with `a = ⌊j/2⌋`, `B = g + c`,
`h_D(i) ≥ ie + 1 − B` (`i = a, b, j`), `ae > 2B`, `je − 6c > 2g − 2`, `d > 2c`,
one has `d − h_Γ(j) ≤ w(B, je − d)`.

The curve is given by its function field `F`, the hyperplane class by an effective divisor `H`
of degree `e`, the coordinate series by a base-point-free `V ⊆ L(H)`, and `V^i` is the `i`-th
power of `V` as a subspace of `F`. The marked orbit is a reduced effective divisor `Γ` of degree
`d`, and `h_Γ(j) = dim V^j − dim (V^j ∩ L(jH − Γ))`. Places have degree one (the paper works over
the algebraic closure).

The paper's sentence "the intrinsic divisor is Galois invariant" is the hypothesis `hsym`: the
least common support (it exists and is unique, `exists_least_commonSupport`) has the same
coefficient at all points of `Γ`. Over the field of definition of `Γ` this is exactly Galois
invariance plus transitivity on `Γ`.
-/

namespace Castelnuovo

open Module TauCeti WithZero AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Powers of the coordinate series -/

theorem one_mem_riemannRochSpace_zero : (1 : F) ∈ riemannRochSpace (0 : Divisor k F) := by
  rw [mem_riemannRochSpace_iff]; intro P
  rw [map_one, WeilDivisor.coeff_zero, exp_zero]

theorem pow_mem_riemannRochSpace {H : Divisor k F} {v : F} (hv : v ∈ riemannRochSpace H)
    (n : ℕ) : v ^ n ∈ riemannRochSpace (n • H) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; exact one_mem_riemannRochSpace_zero
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_riemannRochSpace_add ih hv

theorem pow_not_mem {H : Divisor k F} {v : F} {P : Place k F} (hv : v ∈ riemannRochSpace H)
    (hvP : v ∉ riemannRochSpace (H - WeilDivisor.ofPoint P)) (n : ℕ) :
    v ^ n ∉ riemannRochSpace (n • H - WeilDivisor.ofPoint P) := by
  intro h
  have hval := valuation_eq_of_mem_not_mem hv hvP
  have := (mem_riemannRochSpace_iff.mp h) P
  rw [map_pow, hval, ← exp_nsmul, exp_le_exp, WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul,
    WeilDivisor.coeff_ofPoint_self, nsmul_eq_mul] at this
  omega

theorem pow_le_riemannRochSpace {H : Divisor k F} {V : Submodule k F}
    (hV : V ≤ riemannRochSpace H) {n : ℕ} (hn : 1 ≤ n) : V ^ n ≤ riemannRochSpace (n • H) := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, one_nsmul]; exact hV
  | succ n hn ih =>
    rw [pow_succ, succ_nsmul]
    exact Submodule.mul_le.mpr fun x hx y hy => mul_mem_riemannRochSpace_add (ih hx) (hV hy)

theorem mul_mem_pow {V : Submodule k F} {x y : F} {m n : ℕ} (hx : x ∈ V ^ m) (hy : y ∈ V ^ n) :
    x * y ∈ V ^ (m + n) := by
  rw [pow_add]; exact Submodule.mul_mem_mul hx hy

/-- A nonzero vector of `V` outside finitely many subspaces not containing `V`. -/
theorem exists_avoid [Infinite k] {V : Submodule k F} (hV : V ≠ ⊥) {ι : Type*} (s : Finset ι)
    (p : ι → Submodule k F) (h : ∀ i ∈ s, ¬ V ≤ p i) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ p i := by
  classical
  haveI : Nontrivial ↥V := Submodule.nontrivial_iff_ne_bot.mpr hV
  let q : Option ι → Submodule k ↥V := fun o => match o with
    | none => ⊥
    | some i => if i ∈ s then (p i).comap V.subtype else ⊥
  have hq : ∀ o, q o ≠ ⊤ := by
    intro o
    cases o with
    | none => exact bot_ne_top
    | some i =>
      show (if i ∈ s then (p i).comap V.subtype else ⊥) ≠ ⊤
      split_ifs with hi
      · intro htop
        apply h i hi
        intro x hx
        have : (⟨x, hx⟩ : ↥V) ∈ (p i).comap V.subtype := by rw [htop]; exact Submodule.mem_top
        exact this
      · exact bot_ne_top
  have hcard : ((insert none (s.image some) : Finset (Option ι)).card : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _
  obtain ⟨v, -, hv⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ q hq hcard)
  simp only [Set.mem_iUnion, not_exists] at hv
  refine ⟨v, v.2, ?_, ?_⟩
  · intro h0
    apply hv none (Finset.mem_insert_self _ _)
    have : v = 0 := Subtype.ext h0
    rw [this]
    exact (q none).zero_mem
  · intro i hi hvi
    apply hv (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    show v ∈ (if i ∈ s then (p i).comap V.subtype else ⊥)
    rw [if_pos hi]
    exact hvi

/-! ### The least common support -/

/-- An effective divisor of degree at most `2c` with `L(D − Z) ⊆ V_j`. -/
def CommonSupport (D : Divisor k F) (Vj : Submodule k F) (c : ℕ) (Z : Divisor k F) : Prop :=
  0 ≤ Z ∧ Divisor.degree Z ≤ 2 * c ∧ riemannRochSpace (D - Z) ≤ Vj

theorem riemannRochSpace_sub_inf (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D Z₁ Z₂ : Divisor k F} (h0₁ : 0 ≤ Z₁) (h0₂ : 0 ≤ Z₂)
    (hns : 2 * (genus k F : ℤ) - 2 < Divisor.degree (D - (Z₁ ⊔ Z₂))) :
    riemannRochSpace (D - Z₁ ⊓ Z₂) = riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂) := by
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
    apply WeilDivisor.ext
    intro P
    rw [coeff_inf, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
      coeff_sup]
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
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hsi' : (finrank k ↥(riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂)) : ℤ) +
      finrank k ↥(riemannRochSpace (D - Z₁ ⊔ Z₂)) =
      finrank k ↥(riemannRochSpace (D - Z₁)) + finrank k ↥(riemannRochSpace (D - Z₂)) := by
    exact_mod_cast hsi
  have : (finrank k ↥(riemannRochSpace (D - Z₁) ⊔ riemannRochSpace (D - Z₂)) : ℤ) =
      finrank k ↥(riemannRochSpace (D - Z₁ ⊓ Z₂)) := by omega
  exact_mod_cast this

theorem CommonSupport.inf (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D : Divisor k F} {Vj : Submodule k F} {c : ℕ} {Z₁ Z₂ : Divisor k F}
    (h₁ : CommonSupport D Vj c Z₁) (h₂ : CommonSupport D Vj c Z₂)
    (h4 : 2 * (genus k F : ℤ) - 2 < Divisor.degree D - 4 * c) :
    CommonSupport D Vj c (Z₁ ⊓ Z₂) := by
  refine ⟨le_inf h₁.1 h₂.1, (Divisor.degree_le_of_le inf_le_left).trans h₁.2.1, ?_⟩
  rw [riemannRochSpace_sub_inf hF hex h₁.1 h₂.1 (by
    have := degree_sup_add_degree_inf Z₁ Z₂
    have := Divisor.degree_nonneg (le_inf h₁.1 h₂.1)
    have := h₁.2.1
    have := h₂.2.1
    rw [map_sub]; omega)]
  exact sup_le h₁.2.2 h₂.2.2

/-- The common supports have a least element: the intrinsic divisor of the paper. -/
theorem exists_least_commonSupport (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D : Divisor k F} {Vj : Submodule k F} {c : ℕ} (hne : ∃ Z, CommonSupport D Vj c Z)
    (h4 : 2 * (genus k F : ℤ) - 2 < Divisor.degree D - 4 * c) :
    ∃ Z, IsLeast {Z | CommonSupport D Vj c Z} Z := by
  classical
  have hexn : ∃ n : ℕ, ∃ Z, CommonSupport D Vj c Z ∧ Divisor.degree Z = n := by
    obtain ⟨Z, hZ⟩ := hne
    exact ⟨(Divisor.degree Z).toNat, Z, hZ,
      (Int.toNat_of_nonneg (Divisor.degree_nonneg hZ.1)).symm⟩
  obtain ⟨Z, hZ, hZn⟩ := Nat.find_spec hexn
  refine ⟨Z, hZ, ?_⟩
  intro Z' hZ'
  have hinf := CommonSupport.inf hF hex hZ hZ' h4
  have hmin := Nat.find_min' hexn ⟨Z ⊓ Z', hinf,
    (Int.toNat_of_nonneg (Divisor.degree_nonneg hinf.1)).symm⟩
  have h1 := Divisor.degree_le_of_le (inf_le_left : Z ⊓ Z' ≤ Z)
  have h2 := Divisor.degree_nonneg hinf.1
  have heq := Divisor.eq_of_le_of_degree_eq hF (inf_le_left : Z ⊓ Z' ≤ Z) (by omega)
  exact inf_eq_left.mp heq

/-! ### Short supports from the multiplication pairing -/

theorem finrank_map_add_inf_ker_sub {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (p : Submodule K M) [FiniteDimensional K p] :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K M) = finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-- **The rank bound.** If `φ ∈ L(D_a + D_b)^∨` vanishes on `V_j ⊇ V_a V_b`, and `V_b` has
codimension at most `c` in `L(D_b)`, then `φ` has a support `Z` with
`dim V_a − c ≤ deg (D_a − Z) + 1 − g`. -/
theorem support_of_missing (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Infinite k] {Da Db : Divisor k F} (hab : Da ≤ Db) (Va Vb Vj : Submodule k F)
    (hVa : Va ≤ riemannRochSpace Da) (hVb : Vb ≤ riemannRochSpace Db)
    (hmul : ∀ x ∈ Va, ∀ y ∈ Vb, x * y ∈ Vj) (c : ℤ)
    (hcb : (finrank k ↥(riemannRochSpace Db) : ℤ) ≤ finrank k ↥Vb + c)
    (hdimN : (genus k F : ℤ) + 2 + c ≤ finrank k ↥Va)
    (φ : Module.Dual k ↥(riemannRochSpace (Da + Db)))
    (hφ : ∀ x (hx : x ∈ riemannRochSpace (Da + Db)), x ∈ Vj → φ ⟨x, hx⟩ = 0) :
    ∃ Z, 0 ≤ Z ∧ (finrank k ↥Va : ℤ) - c ≤ Divisor.degree (Da - Z) + 1 - genus k F ∧
      Kills (Da + Db) Z φ := by
  classical
  haveI := finiteDimensional_riemannRochSpace hF Da
  haveI := finiteDimensional_riemannRochSpace hF Db
  haveI : FiniteDimensional k ↥Va := Submodule.finiteDimensional_of_le hVa
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend φ
  have hΦφ : ∀ f (hf : f ∈ riemannRochSpace (Da + Db)), Φ f = φ ⟨f, hf⟩ := fun f hf =>
    LinearMap.congr_fun hΦ ⟨f, hf⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : F →ₗ[k] Module.Dual k ↥(riemannRochSpace Db),
      ∀ x e, Θ x e = Φ (x * e) :=
    ⟨(mulForm Φ 1).compl₂ (riemannRochSpace Db).subtype, fun x e => by
      show Φ (x * (e : F) * 1) = Φ (x * e)
      rw [mul_one]⟩
  have hrk := finrank_map_add_inf_ker_sub Θ Va
  have hmap : Va.map Θ ≤ missing Db Vb := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_missing.mpr fun y hy hyV => ?_
    rw [hΘ]
    have hxy : x * y ∈ riemannRochSpace (Da + Db) := mul_mem_riemannRochSpace_add (hVa hx) hy
    rw [hΦφ _ hxy]
    exact hφ _ hxy (hmul x hx y hyV)
  have hmaple := Submodule.finrank_mono hmap
  have hmis := finrank_missing hF Db Vb
  rw [inf_eq_right.mpr hVb] at hmis
  obtain ⟨N, hN⟩ : ∃ N, N = Va ⊓ LinearMap.ker Θ := ⟨_, rfl⟩
  rw [← hN] at hrk
  have hNle : N ≤ riemannRochSpace Da := hN ▸ inf_le_left.trans hVa
  have hφN : ∀ u (hu : u ∈ N) v (hv : v ∈ riemannRochSpace Db),
      φ ⟨u * v, mul_mem_riemannRochSpace_add (hNle hu) hv⟩ = 0 := by
    intro u hu v hv
    rw [hN] at hu
    rw [← hΦφ]
    have := LinearMap.congr_fun (LinearMap.mem_ker.mp hu.2) ⟨v, hv⟩
    rw [hΘ] at this
    simpa using this
  obtain ⟨Z, hZ0, hZdeg, hZk⟩ := exists_short_support hF hex Da Db hab φ N hNle hφN (by omega)
  exact ⟨Z, hZ0, by omega, fun f hf hfZ => hZk f hfZ hf⟩

/-! ### The lemma -/

/-- **Lemma `terminal`** (`linear_ranges.tex`, Section 7). For `j = a + b`, `a ≤ b ≤ a + 1`,
`a ≥ 1`, `B = g + c`: if `h_D(i) ≥ ie + 1 − B` for `i = a, b, j`, `ae > 2B`, `je − 6c > 2g − 2`
and `d > 2c`, then `d − h_Γ(j) ≤ w(B, je − d)`. -/
theorem terminal (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Infinite k]
    (hdeg : ∀ P : Place k F, P.degree = 1)
    {H : Divisor k F} (hH : 0 ≤ H) {V : Submodule k F} (hV : V ≤ riemannRochSpace H)
    (hbpf : ∀ P : Place k F, ¬ V ≤ riemannRochSpace (H - WeilDivisor.ofPoint P))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) (c : ℕ)
    {Γ : Divisor k F} (hΓ0 : 0 ≤ Γ) (hΓ1 : ∀ P, Γ.coeff P ≤ 1)
    (hVa : (a : ℤ) * Divisor.degree H + 1 - (genus k F + c) ≤ finrank k ↥(V ^ a))
    (hVb : (b : ℤ) * Divisor.degree H + 1 - (genus k F + c) ≤ finrank k ↥(V ^ b))
    (hVj : ((a + b : ℕ) : ℤ) * Divisor.degree H + 1 - (genus k F + c) ≤
      finrank k ↥(V ^ (a + b)))
    (hae : 2 * ((genus k F : ℤ) + c) < a * Divisor.degree H)
    (h6 : 2 * (genus k F : ℤ) - 2 < ((a + b : ℕ) : ℤ) * Divisor.degree H - 6 * c)
    (hdc : 2 * (c : ℤ) < Divisor.degree Γ)
    (hsym : ∀ Z, IsLeast {Z | CommonSupport ((a + b) • H) (V ^ (a + b)) c Z} Z →
      ∀ P ∈ Γ.support, ∀ Q ∈ Γ.support, Z.coeff P = Z.coeff Q) :
    Divisor.degree Γ - ((finrank k ↥(V ^ (a + b)) : ℤ) -
        finrank k ↥(V ^ (a + b) ⊓ riemannRochSpace ((a + b) • H - Γ))) ≤
      wTerm (genus k F + c) (((a + b : ℕ) : ℤ) * Divisor.degree H - Divisor.degree Γ) := by
  classical
  have hj : ((a + b : ℕ) : ℤ) * Divisor.degree H =
      (a : ℤ) * Divisor.degree H + (b : ℤ) * Divisor.degree H := by push_cast; ring
  rw [hj] at hVj h6 ⊢
  rw [add_nsmul] at hsym ⊢
  have hea : Divisor.degree (a • H) = (a : ℤ) * Divisor.degree H := by
    rw [map_nsmul, nsmul_eq_mul]
  have heb : Divisor.degree (b • H) = (b : ℤ) * Divisor.degree H := by
    rw [map_nsmul, nsmul_eq_mul]
  have hdegD : Divisor.degree (a • H + b • H) =
      (a : ℤ) * Divisor.degree H + (b : ℤ) * Divisor.degree H := by rw [map_add, hea, heb]
  have hab' : a • H ≤ b • H := by
    have : b • H = a • H + (b - a) • H := by rw [← add_nsmul]; congr 1; omega
    rw [this]; exact le_add_of_nonneg_right (nsmul_nonneg hH _)
  have hbe := Divisor.degree_le_of_le hab'
  rw [hea, heb] at hbe
  have hVjL : V ^ (a + b) ≤ riemannRochSpace (a • H + b • H) := by
    rw [← add_nsmul]; exact pow_le_riemannRochSpace hV (by omega)
  have hVaL : V ^ a ≤ riemannRochSpace (a • H) := pow_le_riemannRochSpace hV ha
  have hVbL : V ^ b ≤ riemannRochSpace (b • H) := pow_le_riemannRochSpace hV (by omega)
  haveI := finiteDimensional_riemannRochSpace hF (a • H + b • H)
  haveI := finiteDimensional_riemannRochSpace hF (a • H + b • H - Γ)
  haveI := finiteDimensional_riemannRochSpace hF (b • H)
  haveI : FiniteDimensional k ↥(V ^ (a + b)) := Submodule.finiteDimensional_of_le hVjL
  have hkle : finrank k ↥(V ^ (a + b) ⊓ riemannRochSpace (a • H + b • H - Γ)) ≤
      finrank k ↥(riemannRochSpace (a • H + b • H - Γ)) := Submodule.finrank_mono inf_le_right
  have hdegDΓ : Divisor.degree (a • H + b • H - Γ) =
      (a : ℤ) * Divisor.degree H + (b : ℤ) * Divisor.degree H - Divisor.degree Γ := by
    rw [map_sub, hdegD]
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  -- `t < 0`: Bézout
  rcases lt_or_ge ((a : ℤ) * Divisor.degree H + (b : ℤ) * Divisor.degree H - Divisor.degree Γ) 0
    with htneg | ht0
  · have h0 := Divisor.dim_eq_zero_of_degree_neg hF (D := a • H + b • H - Γ) (by omega)
    rw [Divisor.dim_def] at h0
    unfold wTerm
    omega
  -- `0 ≤ t ≤ 2g − 2`: Clifford
  rcases le_or_gt ((a : ℤ) * Divisor.degree H + (b : ℤ) * Divisor.degree H - Divisor.degree Γ)
      (2 * (genus k F : ℤ) - 2) with htc | htc
  · have hcl := Divisor.two_mul_dim_le_degree_add_two hF hex
      (D := a • H + b • H - Γ) (by omega) (by omega)
    rw [Divisor.dim_def] at hcl
    unfold wTerm
    omega
  -- `t > 2g − 2`: the defect space
  have eb := dim_eq_of_two_genus_lt hF hex (b • H) (by omega)
  rw [Divisor.dim_def] at eb
  -- (a) every missing functional has a short support
  have hsupp : ∀ φ : Module.Dual k ↥(riemannRochSpace (a • H + b • H)),
      (∀ x (hx : x ∈ V ^ (a + b)), φ ⟨x, hVjL hx⟩ = 0) →
      ∃ Z, 0 ≤ Z ∧ Divisor.degree Z ≤ 2 * c ∧ Kills (a • H + b • H) Z φ := by
    intro φ hφ
    obtain ⟨Z, hZ0, hZd, hZk⟩ := support_of_missing hF hex hab' (V ^ a) (V ^ b) (V ^ (a + b))
      hVaL hVbL (fun x hx y hy => mul_mem_pow hx hy) c (by omega) (by omega) φ
      (fun x hx hxV => hφ x hxV)
    refine ⟨Z, hZ0, ?_, hZk⟩
    rw [map_sub, hea] at hZd
    omega
  -- (b) a common support, and the least one
  obtain ⟨Z₁, hZ₁0, hZ₁d, hZ₁V⟩ := exists_common_support hF hex _ (V ^ (a + b)) hVjL c
    (by omega) hsupp
  obtain ⟨Zm, hZm, hZmlb⟩ := exists_least_commonSupport hF hex ⟨Z₁, hZ₁0, hZ₁d, hZ₁V⟩
    (by omega)
  have hsymZ := hsym Zm ⟨hZm, hZmlb⟩
  -- the least common support misses `Γ`
  have hZΓ : Zm ⊓ Γ = 0 := by
    by_contra hne
    obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hP' : (Zm ⊓ Γ).coeff P ≠ 0 := WeilDivisor.mem_support_iff.mp hP
    rw [coeff_inf] at hP'
    have hZP : 0 ≤ Zm.coeff P := by simpa using WeilDivisor.coeff_le_coeff hZm.1 P
    have hΓP : 0 ≤ Γ.coeff P := by simpa using WeilDivisor.coeff_le_coeff hΓ0 P
    have hPΓ : P ∈ Γ.support := WeilDivisor.mem_support_iff.mpr (by omega)
    have hle : Γ ≤ Zm := by
      rw [WeilDivisor.le_iff]; intro Q
      by_cases hQ : Q ∈ Γ.support
      · rw [hsymZ Q hQ P hPΓ]; have := hΓ1 Q; omega
      · rw [WeilDivisor.mem_support_iff, not_not] at hQ
        rw [hQ]; simpa using WeilDivisor.coeff_le_coeff hZm.1 Q
    have := Divisor.degree_le_of_le hle
    have := hZm.2.1
    omega
  -- a section of `V` without zeros on the support
  have hVne : V ≠ ⊥ := by
    rintro rfl
    have h1 : (⊥ : Submodule k F) ^ a = ⊥ := by
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ, Submodule.mul_bot]
    rw [h1, finrank_bot] at hVa
    omega
  obtain ⟨v, hvV, hv0, hvZ⟩ := exists_avoid hVne Zm.support
    (fun P => riemannRochSpace (H - WeilDivisor.ofPoint P)) (fun P _ => hbpf P)
  have hvH := hV hvV
  have hw := pow_mem_riemannRochSpace hvH b
  have hu := pow_mem_riemannRochSpace hvH (b - a)
  have hwV : ∀ x ∈ V ^ a, x * v ^ b ∈ V ^ (a + b) := fun x hx =>
    mul_mem_pow hx (Submodule.pow_mem_pow (M := V) hvV b)
  have huV : ∀ x ∈ V ^ a, ∀ y ∈ V ^ a, x * y * v ^ (b - a) ∈ V ^ (a + b) := by
    intro x hx y hy
    have := mul_mem_pow (mul_mem_pow hx hy) (Submodule.pow_mem_pow (M := V) hvV (b - a))
    rwa [show a + a + (b - a) = a + b by omega] at this
  have hDu : a • H + b • H = a • H + a • H + (b - a) • H := by
    rw [add_assoc, ← add_nsmul H a (b - a), show a + (b - a) = b by omega]
  -- (c) the defect bound
  have hZmd := hZm.2.1
  have hZm0 := Divisor.degree_nonneg hZm.1
  have hdef := defect_bound hF hex hdeg (D := a • H + b • H) (Da := a • H) (Db := b • H)
    (Du := (b - a) • H) rfl hDu (V ^ a) (V ^ (a + b)) hVaL hVjL hw (pow_ne_zero _ hv0) hu
    hwV huV hZm.1 hZm.2.2 (fun P hP => pow_not_mem hvH (hvZ P hP) b)
    (fun P hP => pow_not_mem hvH (hvZ P hP) (b - a)) hΓ0 hZΓ c
    (by rw [hea]; omega) (by rw [hea]; omega) (by rw [hdegD]; omega)
  -- `dim J = d − h_Γ(j)`
  have hmis := finrank_missing hF (a • H + b • H)
    (V ^ (a + b) ⊔ riemannRochSpace (a • H + b • H - Γ))
  rw [inf_eq_right.mpr (sup_le hVjL (riemannRochSpace_mono (sub_le_self _ hΓ0)))] at hmis
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (V ^ (a + b))
    (riemannRochSpace (a • H + b • H - Γ))
  have eD := dim_eq_of_two_genus_lt hF hex (a • H + b • H) (by omega)
  have eDΓ := dim_eq_of_two_genus_lt hF hex (a • H + b • H - Γ) (by omega)
  rw [Divisor.dim_def] at eD eDΓ
  unfold wTerm
  rcases hdef with h0 | h1 <;> omega

end Castelnuovo
