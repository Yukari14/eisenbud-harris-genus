import Castelnuovo.PencilChoice
import Castelnuovo.EnlargeMain
import Castelnuovo.PcSecond
import Castelnuovo.Pencil

/-!
# Theorem `pts`, part (A): statement and the recovery step

Source: `linear_ranges.tex`, Theorem `pts` (A) and §3 ("A local algebra for the full linear
system").

**Setting.** The symmetric point `Γ ⊂ ℙ^r` of degree `d` is a finite separable extension `F/k`
with `IsSymmetric k F`; in a trivialization the values of the coordinates form a `k`-subspace
`W ⊆ F` with `1 ∈ W`, `dim W = r + 1` (`Γ` spans `ℙ^r`) and `dim W² = h_Γ(2)`.

**Curves.** `CurveThrough W h1 e` is the function-field form of "a geometrically integral curve of
degree at most `e` through `Γ`": a function field `K/k` with exact constants `k` (char 0), a place
`𝔓` with residue field `F`, and lifts of the coordinate values to functions regular at `𝔓`, with
the prescribed values, generating `K`, with poles bounded by a divisor of degree at most `e`.
The lifted coordinates map the curve birationally onto a curve of degree at most `e` through
`Γ` (the image of `𝔓`).

**The proof of (A)** has three parts.
1. Linear algebra at the point (`§3`, "Choosing a pencil"): a pencil, the pencil closure
   `pc:first`, the operators of `pc:second`, the numerics `(cheap)`. This produces `x`, `S' ⊆ T`,
   `P ⊇ S'T` and a `k[z]`-module with commuting operators.
2. The local algebra (`§3`, "Localizing at evaluation"): `LocalAlgebra` turns this module into a
   curve with a lift of `P` (`LiftData`).
3. Recovering coordinates (`§3`, last paragraph): Lemma `mix` bounds the pole degree `e` of the
   lifted `T` by `l - s`, so `2e < d`; Bézout makes the evaluation of `T̃²` injective, and `mix`
   again (`(inc)`) gives `e ≤ r + γ`. This file proves part 3 (`recover`).

`MixBound` is Lemma `mix` for function fields over `k` with exact constants `k`: the paper's
Lemma `mix` over `k̄` (formalized in `Mix.lean` from the classical uniform position theorem)
transported by constant field extension, which preserves the dimensions and the pole degree.
-/

namespace Castelnuovo.PtsA

open Module TauCeti Polynomial AlgebraicGeometry Castelnuovo.Sym

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **A geometrically integral curve of degree at most `e` through `Γ`** (function-field form). -/
def CurveThrough (W : Submodule k F) (h1 : (1 : F) ∈ W) (e : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K), IsFunctionField k K ∧ IsIntegrallyClosedIn k K ∧
    ∃ (𝔓 : Place k K) (ρ : 𝔓.integers →ₐ[k] F) (L : W →ₗ[k] K) (G : Divisor k K),
      Function.Surjective ρ ∧ L ⟨1, h1⟩ = 1 ∧
      (∀ w : W, ∃ h : L w ∈ 𝔓.integers, ρ ⟨L w, h⟩ = w) ∧
      IntermediateField.adjoin k (Set.range L) = ⊤ ∧
      Divisor.degree G ≤ e ∧ ∀ w, L w ∈ riemannRochSpace G

/-- **The output of the local algebra** (§3, "Localizing at evaluation"): a function field `K/k`
with exact constants `k`, a place `𝔓` with residue field `F`, and a `k`-linear lift `φ` of `P`,
regular at `𝔓` with the prescribed values, multiplicative along `S'·T`, whose values on `S'`
generate `K`. -/
def LiftData (S' T P : Submodule k F) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K), IsFunctionField k K ∧ IsIntegrallyClosedIn k K ∧
    ∃ (𝔓 : Place k K) (ρ : 𝔓.integers →ₐ[k] F) (φ : F →ₗ[k] K),
      Function.Surjective ρ ∧ φ 1 = 1 ∧
      (∀ p ∈ P, ∃ h : φ p ∈ 𝔓.integers, ρ ⟨φ p, h⟩ = p) ∧
      (∀ y ∈ S', ∀ t ∈ T, φ (y * t) = φ y * φ t) ∧
      IntermediateField.adjoin k ((S'.map φ : Submodule k K) : Set K) = ⊤

/-- **Lemma `mix`** (§3) for function fields over `k` with exact constants `k`:
`dim UV ≥ s + min(e, h - 1 + min(s, h - 1) - 1)` for `1 ∈ U ⊆ V`, `U` generating, `e` the degree
of the exact pole divisor of `V`. -/
def MixBound (k : Type) [Field k] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], IsFunctionField k K → IsIntegrallyClosedIn k K →
    ∀ (U V : Submodule k K) (G : Divisor k K), (1 : K) ∈ U → U ≤ V →
      IntermediateField.adjoin k (U : Set K) = ⊤ →
      IsLeast {D | V ≤ riemannRochSpace D} G →
      finrank k U + min (Divisor.degree G).toNat
          (finrank k V - 1 + min (finrank k U) (finrank k V - 1) - 1) ≤ finrank k (U * V)

/-- **The local algebra at the point** (§3, "Localizing at evaluation"). The `k[z]`-module
`M = k[z]^l / V` of `pc:second`, with the operators `A_y` (`y ∈ S'`) commuting on it, `A_1 = 1`,
`A_x = z`, compatible with evaluation, of degree one on `P`, and of rank `D < 2(s - 1)`,
yields a curve with a lift of `P` (`LiftData`): the algebra `𝒜 = k[z][A_y]` has a unique minimal
prime `𝔭` under the evaluation ideal `𝔪`, `K = Frac(𝒜/𝔭)` has exact constants `k` (the
symmetric group argument), the point is smooth and `𝟏` generates the module at `𝔪`. -/
def LocalAlgebra (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (x : F) (S' T P : Submodule k F) (l : ℕ) (b : Basis (Fin l) k P)
    (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (V : Submodule k[X] (Fin l → k[X]))
    (h1 : (1 : F) ∈ S') (hx : x ∈ S'),
    IsSymmetric k F → IntermediateField.adjoin k {x} = ⊤ →
    S' ≤ T → (∀ y ∈ S', ∀ t ∈ T, y * t ∈ P) →
    (∀ m ∈ V, ev x b m = 0) →
    (∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V) →
    (∀ m, A ⟨1, h1⟩ m = m) → (∀ m, A ⟨x, hx⟩ m = (X : k[X]) • m) →
    (∀ y m, ev x b (A y m) = y * ev x b m) →
    (∀ y, ∀ m ∈ V, A y m ∈ V) →
    (∀ y y' m, A y (A y' m) - A y' (A y m) ∈ V) →
    (∀ m ∈ Mdeg l 1, ev x b m = 0 → m ∈ V) →
    (∀ y (p : P), A y (iota b p) ∈ Mdeg l 1) →
    finrank k[X] ((Fin l → k[X]) ⧸ V) + 2 < 2 * finrank k S' →
    2 * finrank k S' ≤ finrank k F →
    LiftData S' T P

section Curve

variable {K : Type} [Field K] [Algebra k K]

/-- A finite-dimensional space of functions has bounded poles. -/
theorem exists_le_riemannRochSpace (hK : IsFunctionField k K) (V : Submodule k K)
    [FiniteDimensional k V] : ∃ D0 : Divisor k K, V ≤ riemannRochSpace D0 := by
  classical
  let b := Module.finBasis k V
  have hb0 : ∀ i, ((b i : V) : K) ≠ 0 := fun i h => b.ne_zero i (Subtype.ext h)
  let u : Fin (finrank k V) → Kˣ := fun i => Units.mk0 _ (hb0 i)
  refine ⟨∑ i, Divisor.poles hK (u i), ?_⟩
  have hspan : Submodule.span k (Set.range fun i => ((b i : V) : K)) = V := by
    rw [show (Set.range fun i => ((b i : V) : K)) = V.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl]
    rw [← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hle : Submodule.span k (Set.range fun i => ((b i : V) : K)) ≤
      riemannRochSpace (∑ i, Divisor.poles hK (u i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 := TauCeti.mem_riemannRochSpace_poles hK (u i)
    refine riemannRochSpace_mono ?_ h1
    exact Finset.single_le_sum (fun j _ => Divisor.poles_nonneg hK (u j)) (Finset.mem_univ i)
  intro v hv
  rw [← hspan] at hv
  exact hle hv

/-- **Bézout at a place of large degree.** A function with poles bounded by `2G` (`G ≥ 0`) that
vanishes at a place of degree greater than `2 deg G` is zero. -/
theorem eq_zero_of_vanish (hK : IsFunctionField k K) {G : Divisor k K} (hG0 : 0 ≤ G)
    (𝔓 : Place k K) (hdeg : 2 * Divisor.degree G < 𝔓.degree) {f : K}
    (hf : f ∈ riemannRochSpace (G + G)) (hf𝔓 : 𝔓.valuation f < 1) : f = 0 := by
  classical
  by_contra hf0
  set c : ℤ := (G + G).coeff 𝔓 + 1
  set D' : Divisor k K := G + G - c • WeilDivisor.ofPoint 𝔓
  have hc : 1 ≤ c := by
    have : 0 ≤ (G + G).coeff 𝔓 := by
      rw [WeilDivisor.coeff_add]
      have := hG0 𝔓
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      exact add_nonneg this this
    omega
  have hmem : f ∈ riemannRochSpace D' := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
    intro Q
    by_cases hQ : Q = 𝔓
    · subst hQ
      have hpos := (Q.valuation_lt_one_iff_ord_pos hf0).mp hf𝔓
      have hD : D'.coeff Q = -1 := by
        simp only [D', WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_self, c]
        ring
      rw [hD]; omega
    · have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf Q
      have hD : D'.coeff Q = (G + G).coeff Q := by
        simp only [D', WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne hQ]
        ring
      rw [hD]; exact h1
  have hdeg' : Divisor.degree D' < 0 := by
    have e1 : Divisor.degree D' = Divisor.degree G + Divisor.degree G - c * 𝔓.degree := by
      simp only [D', map_sub, map_zsmul, map_add, Divisor.degree_ofPoint, smul_eq_mul]
    have : (1 : ℤ) * 𝔓.degree ≤ c * 𝔓.degree :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    rw [e1]
    linarith
  have := riemannRochSpace_eq_bot_of_degree_neg hK hdeg'
  rw [this] at hmem
  exact hf0 ((Submodule.mem_bot k).mp hmem)

/-- The degree of a place whose residue field is `F` is `[F : k]`. -/
theorem degree_eq_of_surjective {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F}
    (hρ : Function.Surjective ρ) : 𝔓.degree = finrank k F := by
  have hmax : (RingHom.ker ρ).IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hker : RingHom.ker ρ = IsLocalRing.maximalIdeal 𝔓.integers :=
    IsLocalRing.eq_maximalIdeal hmax
  let e1 : 𝔓.ResidueField ≃ₐ[k] (𝔓.integers ⧸ RingHom.ker ρ) :=
    Ideal.quotientEquivAlgOfEq k hker.symm
  let e2 := Ideal.quotientKerAlgEquivOfSurjective hρ
  exact (e1.trans e2).toLinearEquiv.finrank_eq

/-- The kernel of a residue map onto `F` is the maximal ideal. -/
theorem ker_eq_maximalIdeal {𝔓 : Place k K} {ρ : 𝔓.integers →ₐ[k] F}
    (hρ : Function.Surjective ρ) : RingHom.ker ρ = IsLocalRing.maximalIdeal 𝔓.integers :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)

end Curve

/-- **Recovering coordinates** (§3, last paragraph, and the end of the proof of (A)). From the
lift produced by the local algebra, Lemma `mix` bounds the pole degree `e` of the lifted `T` by
`l - s`, hence `2e < d`; by Bézout the evaluation of `T̃²` at the point is injective, and `mix`
again (the inequality `(inc)`) gives `e ≤ n + γ`. -/
theorem recover [FiniteDimensional k F] (hmix : MixBound k) {S' T P : Submodule k F}
    (hlift : LiftData S' T P) (h1 : (1 : F) ∈ S') (hS'T : S' ≤ T)
    (hP : ∀ y ∈ S', ∀ t ∈ T, y * t ∈ P) {n γ : ℕ} (hT : finrank k T = n + 1)
    (hT2 : finrank k (T * T) ≤ 2 * n + 1 + γ) (hγ : γ + 1 < n)
    (hls : finrank k P < finrank k S' + (n + min (finrank k S') n - 1))
    (hN : 2 * (finrank k P - finrank k S') < finrank k F) :
    CurveThrough T (hS'T h1) (n + γ) := by
  classical
  obtain ⟨K, _, _, hK, hex, 𝔓, ρ, φ, hρ, hφ1, hφres, hφmul, hgen⟩ := hlift
  have hTP : T ≤ P := fun t ht => by simpa using hP 1 h1 t ht
  have hS'P : S' ≤ P := hS'T.trans hTP
  have hint : ∀ p ∈ P, φ p ∈ 𝔓.integers := fun p hp => (hφres p hp).1
  have hres : ∀ p (hp : p ∈ P), ρ ⟨φ p, hint p hp⟩ = p := fun p hp => (hφres p hp).2
  -- dimensions are preserved on subspaces of `P`
  have hfin : ∀ Q : Submodule k F, Q ≤ P → finrank k (Q.map φ) = finrank k Q := by
    intro Q hQ
    have hinj : Function.Injective (φ.comp Q.subtype) := by
      intro a c hac
      have ha := hres a (hQ a.property)
      have hc := hres c (hQ c.property)
      have hac' : (⟨φ a, hint a (hQ a.property)⟩ : 𝔓.integers) =
          ⟨φ c, hint c (hQ c.property)⟩ := Subtype.ext hac
      apply Subtype.ext
      rw [← ha, ← hc, hac']
    rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
  set U := S'.map φ with hU
  set V := T.map φ with hV
  have hUdim : finrank k U = finrank k S' := hfin S' hS'P
  have hVdim : finrank k V = n + 1 := (hfin T hTP).trans hT
  have h1U : (1 : K) ∈ U := ⟨1, h1, hφ1⟩
  have hUV : U ≤ V := Submodule.map_mono hS'T
  have h1V : (1 : K) ∈ V := hUV h1U
  have hgenV : IntermediateField.adjoin k (V : Set K) = ⊤ :=
    eq_top_iff.mpr (hgen ▸ IntermediateField.adjoin.mono k _ _ fun x hx => hUV hx)
  -- the product `UV` comes from `P`
  have hUVP : U * V ≤ P.map φ := by
    rw [Submodule.mul_le]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← hφmul y hy t ht]
    exact ⟨y * t, hP y hy t ht, rfl⟩
  have hUVdim : finrank k (U * V) ≤ finrank k P :=
    (Submodule.finrank_mono hUVP).trans (Submodule.finrank_map_le φ P)
  -- the exact pole divisor `G` of `V`
  have hVne : V ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1V))
  obtain ⟨D0, hD0⟩ := exists_le_riemannRochSpace hK V
  obtain ⟨G, hG⟩ := Enlarge.exists_least_pole hK hVne hD0
  have hGV : V ≤ riemannRochSpace G := hG.1
  have hG0 : 0 ≤ G := by
    intro Q
    have := (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mp (hGV h1V) Q
    rw [Place.ord_one] at this
    show 0 ≤ G.coeff Q
    omega
  have hdeg0 : 0 ≤ Divisor.degree G := by
    by_contra h
    push_neg at h
    have h0 := riemannRochSpace_eq_bot_of_degree_neg hK h
    exact hVne (eq_bot_iff.mpr (h0 ▸ hGV))
  set e := (Divisor.degree G).toNat with he_def
  have he : (e : ℤ) = Divisor.degree G := Int.toNat_of_nonneg hdeg0
  -- first `mix`: `e ≤ l - s`
  have hm1 := hmix K hK hex U V G h1U hUV hgen hG
  rw [hUdim, hVdim, Nat.add_sub_cancel] at hm1
  have he1 : e ≤ finrank k P - finrank k S' := by
    have h3 := hm1.trans hUVdim
    rcases min_cases e (n + min (finrank k S') n - 1) with ⟨h4, _⟩ | ⟨h4, h5⟩
    · rw [h4] at h3; omega
    · rw [h4] at h3; omega
  have hdegN : 2 * Divisor.degree G < 𝔓.degree := by
    rw [degree_eq_of_surjective hρ, ← he]; exact_mod_cast (by omega : 2 * e < finrank k F)
  -- Bézout: the evaluation of `V²` at `𝔓` is injective, with image in `T²`
  have hVint : ∀ f ∈ V, f ∈ 𝔓.integers := by
    rintro _ ⟨t, ht, rfl⟩; exact hint t (hTP ht)
  have hVVint : ∀ f ∈ V * V, f ∈ 𝔓.integers := by
    intro f hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha c hc; exact mul_mem (hVint a ha) (hVint c hc)
    · intro a c ha hc; exact add_mem ha hc
  let ev2 : (V * V : Submodule k K) →ₗ[k] F :=
    { toFun := fun f => ρ ⟨f, hVVint f f.2⟩
      map_add' := fun f g => by rw [← map_add]; rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        apply Subtype.ext
        simp [Algebra.smul_def] }
  have hev2T : ∀ f, ev2 f ∈ T * T := by
    rintro ⟨f, hf⟩
    show ρ ⟨f, hVVint f hf⟩ ∈ T * T
    refine Submodule.mul_induction_on' (C := fun f hf => ρ ⟨f, hVVint f hf⟩ ∈ T * T) ?_ ?_ hf
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      have : (⟨φ t * φ t', hVVint _ (Submodule.mul_mem_mul ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩)⟩ :
          𝔓.integers) = ⟨φ t, hint t (hTP ht)⟩ * ⟨φ t', hint t' (hTP ht')⟩ := rfl
      rw [this, map_mul, hres t (hTP ht), hres t' (hTP ht')]
      exact Submodule.mul_mem_mul ht ht'
    · intro a ha c hc h1 h2
      have : (⟨a + c, hVVint _ (add_mem ha hc)⟩ : 𝔓.integers) =
          ⟨a, hVVint a ha⟩ + ⟨c, hVVint c hc⟩ := rfl
      rw [this, map_add]
      exact add_mem h1 h2
  have hker := ker_eq_maximalIdeal hρ
  have hev2inj : Function.Injective ev2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hfL : (f : K) ∈ riemannRochSpace (G + G) :=
      riemannRochSpace_mul_le_riemannRochSpace_add G G
        (Submodule.mul_le.mpr (fun a ha c hc => Submodule.mul_mem_mul (hGV ha) (hGV hc)) f.2)
    have hfm : 𝔓.valuation (f : K) < 1 := by
      have h0 : (⟨f, hVVint f f.2⟩ : 𝔓.integers) ∈ RingHom.ker ρ := LinearMap.mem_ker.mp hf
      rw [hker] at h0
      exact (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mp h0
    exact Subtype.ext (eq_zero_of_vanish hK hG0 𝔓 hdegN hfL hfm)
  have hVV : finrank k (V * V : Submodule k K) ≤ finrank k (T * T) := by
    let ev2' : (V * V : Submodule k K) →ₗ[k] (T * T : Submodule k F) :=
      ev2.codRestrict (T * T) hev2T
    refine LinearMap.finrank_le_finrank_of_injective (f := ev2') fun a c h => hev2inj ?_
    have := congrArg Subtype.val h
    simpa [ev2'] using this
  -- second `mix` (the inequality `(inc)`): `e ≤ n + γ`
  have hm2 := hmix K hK hex V V G h1V le_rfl hgenV hG
  rw [hVdim, Nat.add_sub_cancel] at hm2
  have heγ : e ≤ n + γ := by
    have h3 := hm2.trans (hVV.trans hT2)
    have h4 : min (n + 1) n = n := min_eq_right (Nat.le_succ n)
    rw [h4] at h3
    rcases min_cases e (n + n - 1) with ⟨h5, _⟩ | ⟨h5, h6⟩
    · rw [h5] at h3; omega
    · rw [h5] at h3; omega
  -- the curve
  refine ⟨K, inferInstance, inferInstance, hK, hex, 𝔓, ρ, φ.comp T.subtype, G, hρ, hφ1,
    fun w => ⟨hint w (hTP w.property), hres w (hTP w.property)⟩, ?_, ?_,
    fun w => hGV ⟨w, w.property, rfl⟩⟩
  · have : Set.range (φ.comp T.subtype) = (V : Set K) := by
      ext f
      simp only [Set.mem_range, LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
        SetLike.mem_coe, hV, Submodule.mem_map]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨w, w.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    rw [this]; exact hgenV
  · rw [← he]; exact_mod_cast heγ

section Setup

theorem powSpan_one_eq (P : Submodule k F) (x : F) : powSpan P x 1 = addMulLeft P x := by
  apply le_antisymm
  · rw [powSpan, Submodule.span_le]
    rintro _ ⟨j, hj, p, hp, rfl⟩
    interval_cases j
    · rw [pow_zero, one_mul]; exact (le_sup_left : P ≤ addMulLeft P x) hp
    · exact (le_sup_right : P.map (LinearMap.mulLeft k x) ≤ addMulLeft P x) ⟨p, hp, by simp⟩
  · refine sup_le (le_powSpan P x 1) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨1, le_rfl, p, hp, by simp⟩

theorem mul_mem_powSpan_two {P : Submodule k F} {x u : F} (hu : u ∈ addMulLeft P x) :
    x * u ∈ powSpan P x 2 := by
  obtain ⟨a, ha, c, ⟨p, hp, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
  rw [mul_add]
  refine add_mem (Submodule.subset_span ⟨1, by norm_num, a, ha, by ring⟩)
    (Submodule.subset_span ⟨2, le_rfl, p, hp, ?_⟩)
  simp only [LinearMap.mulLeft_apply]; ring

theorem mul_addMulLeft_le {S P : Submodule k F} {x : F} (hSP : S * P = addMulLeft P x) :
    S * addMulLeft P x ≤ powSpan P x 2 := by
  rw [Submodule.mul_le]
  intro s hs u hu
  obtain ⟨a, ha, c, ⟨p, hp, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
  have h1 : s * a ∈ addMulLeft P x := by rw [← hSP]; exact Submodule.mul_mem_mul hs ha
  have h2 : s * p ∈ addMulLeft P x := by rw [← hSP]; exact Submodule.mul_mem_mul hs hp
  have e : s * (a + LinearMap.mulLeft k x p) = s * a + x * (s * p) := by
    simp only [LinearMap.mulLeft_apply]; ring
  rw [e]
  refine add_mem ?_ (mul_mem_powSpan_two h2)
  refine powSpan_mono P x (by norm_num : 1 ≤ 2) ?_
  rw [powSpan_one_eq]; exact h1

theorem finrank_addMulLeft_add_le [FiniteDimensional k F] {T P : Submodule k F} {x : F}
    (hx : x ≠ 0) (hTP : T ≤ P) (hxT : ∀ t ∈ T, x * t ∈ P) :
    finrank k (addMulLeft P x) + finrank k T ≤ 2 * finrank k P := by
  set xP := P.map (LinearMap.mulLeft k x)
  have hinj : Function.Injective (LinearMap.mulLeft k x) := mul_right_injective₀ hx
  have hxPdim : finrank k xP = finrank k P :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj P)).symm
  have hxTdim : finrank k (T.map (LinearMap.mulLeft k x)) = finrank k T :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj T)).symm
  have hxT_le : T.map (LinearMap.mulLeft k x) ≤ P ⊓ xP := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨by simpa using hxT t ht, ⟨t, hTP ht, rfl⟩⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P xP
  have h2 := Submodule.finrank_mono hxT_le
  have h3 : addMulLeft P x = P ⊔ xP := rfl
  rw [h3]
  omega

end Setup

/-- **Theorem `pts`, part (A)**, from the local algebra (`LocalAlgebra`) and Lemma `mix` over `k`
(`MixBound`). A symmetric point `Γ ⊂ ℙ^r` of degree `d` with `h_Γ(2) = 2r + 1 + γ`,
`r > 4γ`, `d ≥ 4r + 1 + ⌈3γ/2⌉` lies on a geometrically integral curve of degree at most
`r + γ`. -/
theorem pts_A [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hloc : LocalAlgebra k F) (hmix : MixBound k)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k (W * W) = 2 * r + 1 + γ)
    (hA : 4 * γ < r) (hd : 4 * r + 1 + (3 * γ + 1) / 2 ≤ finrank k F) :
    CurveThrough W h1 (r + γ) := by
  classical
  set N := finrank k F with hNdef
  -- the pencil `x`, with `k(x) = F`
  obtain ⟨x, hxW, hxdim⟩ := exists_pencil hsym W h1 hW (by omega : 2 * r + 1 ≤ N)
  have hx0 : x ∉ Set.range (algebraMap k F) := by
    rintro ⟨c, rfl⟩
    have : addMulLeft W (algebraMap k F c) = W := by
      refine le_antisymm (sup_le le_rfl ?_) le_sup_left
      rintro _ ⟨w, hw, rfl⟩
      rw [LinearMap.mulLeft_apply, ← Algebra.smul_def]
      exact W.smul_mem c hw
    rw [this, hW] at hxdim
    omega
  have hxne : x ≠ 0 := fun h => hx0 ⟨0, by rw [h, map_zero]⟩
  have hgen := adjoin_simple_eq_top hsym hx0
  -- the pencil closure `S` (Lemma `pc:first`) and `P = SW`
  obtain ⟨S, hS⟩ := pencil_closure W h1 hxW
  obtain ⟨hST, h1S, hxS, hSSP, hSdim⟩ := hS
  set P := S * W with hPdef
  have hSP : S * P = addMulLeft P x := hSSP
  set l := finrank k P with hldef
  have hTP : W ≤ P := fun t ht => by simpa using Submodule.mul_mem_mul h1S ht
  have hxTP : ∀ t ∈ W, x * t ∈ P := fun t ht => Submodule.mul_mem_mul hxS ht
  have hF1 : 2 * r + 1 ≤ l := hxdim ▸ Submodule.finrank_mono (addMulLeft_le_mul h1S hxS)
  have hF3 : finrank k S ≤ r + 1 := hW ▸ Submodule.finrank_mono hST
  have hF4 := finrank_addMulLeft_add_le hxne hTP hxTP
  rw [hW, ← powSpan_one_eq] at hF4
  rw [hW, hW2] at hSdim
  have hF5 : l ≤ finrank k (powSpan P x 1) := Submodule.finrank_mono (le_powSpan P x 1)
  have hF6a : finrank k (powSpan P x 1) ≤ finrank k (powSpan P x 2) :=
    Submodule.finrank_mono (powSpan_mono P x (by norm_num))
  have hF6b : finrank k (powSpan P x 2) ≤ N := Submodule.finrank_le _
  -- the inequality `(cd)` for `S · (P + xP) ⊆ P + xP + x²P`
  have hS0 : S ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1S))
  have h1P : (1 : F) ∈ P := hTP h1
  have hU10 : addMulLeft P x ≠ ⊥ := by
    intro h
    have h1U : (1 : F) ∈ addMulLeft P x := (le_sup_left : P ≤ addMulLeft P x) h1P
    rw [h] at h1U
    exact one_ne_zero ((Submodule.mem_bot k).mp h1U)
  have hcd := finrank_mul_ge_of_symmetric hsym hS0 hU10
  rw [← powSpan_one_eq] at hcd
  have hF7 : finrank k (powSpan P x 2) < N →
      finrank k S + finrank k (powSpan P x 1) - 1 ≤ finrank k (powSpan P x 2) := by
    intro hlt
    have hle := Submodule.finrank_mono (mul_addMulLeft_le hSP)
    rw [← powSpan_one_eq] at hle
    rcases min_cases N (finrank k S + finrank k (powSpan P x 1) - 1) with ⟨h4, _⟩ | ⟨h4, _⟩
    · rw [h4] at hcd; omega
    · rw [h4] at hcd; omega
  -- `x` has degree `N`
  have hxN : ∀ g : k[X], g ≠ 0 → g.natDegree < N → aeval x g ≠ 0 := by
    intro g hg hdeg hev
    have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have h2 := Polynomial.natDegree_le_of_dvd (minpoly.dvd k x hev) hg
    have h3 : (minpoly k x).natDegree = N := by
      rw [← IntermediateField.adjoin.finrank hint, hgen, IntermediateField.finrank_top']
    omega
  -- Lemma `pc:second`
  let b : Basis (Fin l) k P := Module.finBasisOfFinrankEq k P rfl
  have hSPmem : ∀ s ∈ S, ∀ p ∈ P, s * p ∈ powSpan P x 1 := by
    intro s hs p hp
    rw [powSpan_one_eq, ← hSP]; exact Submodule.mul_mem_mul hs hp
  have hd2 : 2 * (l - (finrank k (powSpan P x 2) - finrank k (powSpan P x 1))) < N := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h; omega
    · omega
  obtain ⟨S', hS'S, h1S', hxS', A, V, hVev, hsat, hA1, hAx, hAdeg, hAev, hAV, hAcomm, hD1, hD2,
    hR1⟩ := pc_second x N (by omega) hxN b S h1S hxS hSPmem hd2
  have hs : finrank k S' ≤ finrank k S := Submodule.finrank_mono hS'S
  -- the numerics `(cheap)`
  have hcheap1 : finrank k[X] ((Fin l → k[X]) ⧸ V) + 2 < 2 * finrank k S' := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h; omega
    · omega
  have hcheap2 : 2 * finrank k S' ≤ N := by omega
  have hls : l < finrank k S' + (r + min (finrank k S') r - 1) := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h
      rcases min_cases (finrank k S') r with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] <;> omega
    · rcases min_cases (finrank k S') r with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] <;> omega
  have hlN : 2 * (l - finrank k S') < N := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h; omega
    · omega
  -- the local algebra
  let A' : S' →ₗ[k] Module.End k[X] (Fin l → k[X]) := A.comp (Submodule.inclusion hS'S)
  have hS'W : S' ≤ W := hS'S.trans hST
  have hP' : ∀ y ∈ S', ∀ t ∈ W, y * t ∈ P := fun y hy t ht => Submodule.mul_mem_mul (hS'S hy) ht
  have hlift := hloc x S' W P l b A' V h1S' hxS' hsym hgen hS'W hP' hVev hsat
    (fun m => hA1 m) (fun m => hAx m) (fun y m => hAev _ m)
    (fun y m hm => hAV (Submodule.inclusion hS'S y) y.property m hm)
    (fun y y' m => hAcomm (Submodule.inclusion hS'S y) (Submodule.inclusion hS'S y')
      y.property y'.property m)
    hR1 (fun y p => hAdeg _ p) hcheap1 hcheap2
  -- recovering the coordinates
  exact recover hmix hlift h1S' hS'W hP' hW hW2.le (by omega) hls hlN

end Castelnuovo.PtsA
