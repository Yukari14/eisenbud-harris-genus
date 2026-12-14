import Castelnuovo.LocalFinal
import Castelnuovo.EnlargeMain
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis

/-!
# (inc) and (mix) from the uniform position theorem

Source: `linear_ranges.tex`, §1 ("We use the classical uniform position theorem in characteristic
zero in its full symmetric monodromy form for a generic hyperplane section ... this implies
(inc)") and Lemma `mix`.

The two classical inputs of `pts_A_of_inc` are derived here from one statement, the uniform
position theorem over algebraically closed fields of characteristic zero, in the form
`UniformSections` already used for Lemma `enlarge`:

* over an algebraically closed field, `UniformSections` and Lemma `mix` give `MixBound`, and a
  general form of `mix` (`mix_gen`, first factor `U^{j-1}`) gives `IncBound`;
* over a field `k` of characteristic zero, both bounds descend from the constant field extension
  `K · k̄`, using Tau Ceti's theory of constant field extensions (Riemann–Roch spaces of pole
  divisors and conorms are spanned by those of `K`, degrees and `[K : k(z)]` are preserved, and
  `k`-independent elements of `K` stay `k̄`-independent).

Result: `pts_A_of_upt`, Theorem `pts` case (A) from the uniform position theorem alone.
-/

namespace Castelnuovo.UPT

open Module TauCeti WithZero AlgebraicGeometry Castelnuovo.Enlarge Castelnuovo.LocalSmooth
  Castelnuovo.PtsA Castelnuovo.Sym
open scoped IntermediateField Classical

/-! ### Lemma `mix` with the first factor regular at the marked places -/

section MixGen

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {e : ℕ} {Q : Fin e → Place k F}

/-- **Lemma `mix`**, with `U ⊆ L(G₁)` regular at the marked places instead of `U ⊆ V`. -/
theorem mix_gen (hF : IsFunctionField k F) (hQ : Function.Injective Q)
    (hdegQ : ∀ j, (Q j).degree = 1) {U V : Submodule k F}
    {G₁ G : Divisor k F} (hUG : U ≤ riemannRochSpace G₁) (hQG₁ : ∀ j, G₁.coeff (Q j) = 0)
    (hVG : V ≤ riemannRochSpace G) (hQG : ∀ j, G.coeff (Q j) = 0)
    {f : F} (hfV : f ∈ V) (hf0 : f ≠ 0) (hD : zeroDiv hF G hf0 = marked Q Finset.univ)
    {a b : ℕ} (hUa : Separates (evalOn Q hdegQ U) a) (hVb : Separates (evalOn Q hdegQ V) b) :
    finrank k U + min e (a + b + 1) ≤ finrank k ↥(U * V) := by
  have hVreg : V ≤ regAt Q := hVG.trans (riemannRochSpace_le_regAt hQG)
  have hUreg : U ≤ regAt Q := hUG.trans (riemannRochSpace_le_regAt hQG₁)
  have hUVreg : U * V ≤ regAt Q := Submodule.mul_le.mpr fun u hu v hv =>
    mul_mem_regAt Q (hUreg hu) (hVreg hv)
  haveI : FiniteDimensional k (riemannRochSpace (G₁ + G)) :=
    finiteDimensional_riemannRochSpace hF _
  have hUV2 : U * V ≤ riemannRochSpace (G₁ + G) := Submodule.mul_le.mpr fun u hu v hv =>
    mul_mem_riemannRochSpace_add (hUG hu) (hVG hv)
  haveI : FiniteDimensional k ↥(U * V) := Submodule.finiteDimensional_of_le hUV2
  haveI : FiniteDimensional k (riemannRochSpace G₁) := finiteDimensional_riemannRochSpace hF _
  haveI : FiniteDimensional k ↥U := Submodule.finiteDimensional_of_le hUG
  -- `f` vanishes at every `Q_j`
  have hfQ : ∀ j, (Q j).valuation f < 1 := by
    intro j
    have h1 := congrArg (fun D : Divisor k F => D.coeff (Q j)) hD
    simp only [coeff_zeroDiv, hQG j, zero_add, coeff_marked_of_mem Q hQ (Finset.mem_univ j)]
      at h1
    rw [(Q j).valuation_eq_exp_neg_ord hf0, h1, ← exp_zero, exp_lt_exp]
    norm_num
  set X := (U * V).comap (regAt Q).subtype with hX
  haveI : FiniteDimensional k ↥X :=
    LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hUVreg).symm
  have hXdim : finrank k ↥X = finrank k ↥(U * V) :=
    (Submodule.comapSubtypeEquivOfLe hUVreg).finrank_eq
  have hrk := finrank_map_add_inf_ker_sub (Enlarge.ev Q hdegQ) X
  -- the image contains the product of the restrictions
  have himg : evalOn Q hdegQ U * evalOn Q hdegQ V ≤ X.map (Enlarge.ev Q hdegQ) := by
    rw [Submodule.mul_le]
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_map.mpr ⟨⟨(u : F) * v, mul_mem_regAt Q u.2 v.2⟩,
      Submodule.mul_mem_mul hu hv, ?_⟩
    funext j
    exact evalAt_mul (hdegQ j) (u.2 j) (v.2 j)
  have h1 := (finrank_mul_ge hUa hVb).trans (Submodule.finrank_mono himg)
  rw [Fintype.card_fin] at h1
  -- the kernel contains `f U`
  set K0 := U.map (LinearMap.mulLeft k f) with hK0
  have hK0dim : finrank k ↥K0 = finrank k ↥U := by
    have h := finrank_map_add_inf_ker_sub (LinearMap.mulLeft k f) U
    have hker : U ⊓ LinearMap.ker (LinearMap.mulLeft k f) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨-, hk⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply,
        mul_eq_zero] at hk
      simpa [hf0] using hk
    rw [hker, finrank_bot, add_zero] at h
    rw [← hK0] at h
    exact h
  have hK0reg : K0 ≤ regAt Q := by
    rintro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    exact mul_mem_regAt Q (hVreg hfV) (hUreg hu)
  have hK0le : K0.comap (regAt Q).subtype ≤ X ⊓ LinearMap.ker (Enlarge.ev Q hdegQ) := by
    rintro ⟨x, hxreg⟩ hx
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨?_, ?_⟩
    · show (LinearMap.mulLeft k f) u ∈ U * V
      rw [LinearMap.mulLeft_apply, mul_comm f u]
      exact Submodule.mul_mem_mul hu hfV
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext j
      show evalAt (Q j) ((LinearMap.mulLeft k f) u) = 0
      apply evalAt_eq
      rw [map_zero, sub_zero, LinearMap.mulLeft_apply, Valuation.map_mul]
      calc (Q j).valuation f * (Q j).valuation u ≤ (Q j).valuation f * 1 :=
            mul_le_mul_right (hUreg hu j) _
        _ < 1 := by rw [mul_one]; exact hfQ j
  have hK0c : finrank k ↥(K0.comap (regAt Q).subtype) = finrank k ↥K0 :=
    (Submodule.comapSubtypeEquivOfLe hK0reg).finrank_eq
  have h2 := Submodule.finrank_mono hK0le
  omega

/-- Restrictions of products contain the products of restrictions. -/
theorem evalOn_mul_le (hdegQ : ∀ j, (Q j).degree = 1) (U V : Submodule k F) :
    evalOn Q hdegQ U * evalOn Q hdegQ V ≤ evalOn Q hdegQ (U * V) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
  refine Submodule.mem_map.mpr ⟨⟨(u : F) * v, mul_mem_regAt Q u.2 v.2⟩,
    Submodule.mul_mem_mul hu hv, ?_⟩
  funext j
  exact evalAt_mul (hdegQ j) (u.2 j) (v.2 j)

/-- The constants restrict to the constant vectors. -/
theorem one_le_evalOn (hdegQ : ∀ j, (Q j).degree = 1) :
    (1 : Submodule k (Fin e → k)) ≤ evalOn Q hdegQ 1 := by
  rw [Submodule.one_eq_range]
  intro x hx
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
  refine Submodule.mem_map.mpr ⟨⟨algebraMap k F c, fun j => val_const_le_one (Q j) c⟩, ?_, ?_⟩
  · show algebraMap k F c ∈ (1 : Submodule k F)
    rw [Submodule.one_eq_range]
    exact LinearMap.mem_range.mpr ⟨c, rfl⟩
  · funext j
    show evalAt (Q j) (algebraMap k F c) = (Algebra.linearMap k (Fin e → k) c) j
    rw [Algebra.linearMap_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    apply evalAt_eq
    rw [sub_self, map_zero]
    exact zero_lt_one

/-- Restrictions of powers contain the powers of restrictions. -/
theorem evalOn_pow_le (hdegQ : ∀ j, (Q j).degree = 1) (U : Submodule k F) :
    ∀ i : ℕ, evalOn Q hdegQ U ^ i ≤ evalOn Q hdegQ (U ^ i)
  | 0 => by rw [pow_zero, pow_zero]; exact one_le_evalOn hdegQ
  | i + 1 => by
    rw [pow_succ, pow_succ]
    refine le_trans ?_ (evalOn_mul_le hdegQ _ _)
    exact Submodule.mul_le.mpr fun a ha c hc =>
      Submodule.mul_mem_mul (evalOn_pow_le hdegQ U i ha) hc

end MixGen

theorem separates_of_le {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {U V : Submodule K (ι → K)} {s : ℕ} (h : Separates U s) (hUV : U ≤ V) : Separates V s :=
  fun Z hZ p hp =>
    let ⟨u, hu, h0, hp'⟩ := h Z hZ p hp
    ⟨u, hUV hu, h0, hp'⟩

/-! ### (inc) and (mix) from uniform sections -/

section FromUniform

variable {k : Type} [Field k]

/-- **Lemma `mix` at a general hyperplane section** (`MixBound`) from uniform sections. -/
theorem mixBound_of_uniformSections
    (hupt : ∀ (K : Type) [Field K] [Algebra k K] (hK : IsFunctionField k K), UniformSections hK) :
    MixBound k := by
  intro K _ _ hK _ U V G h1 hUV hgen hG
  have hbir : Birational U :=
    ⟨1, h1, one_ne_zero, by simpa only [div_one, Set.image_id'] using hgen⟩
  obtain ⟨f, hfV, hf0, Q, hQd, hQinj, hzero, hQG, hsU, hsV⟩ := hupt K hK U V G hUV hbir hG
  have hmix := mix hK hQinj hQd hUV hG.1 hQG hfV hf0 hzero hsU hsV
  have key : finrank k V - 1 + min (finrank k U) (finrank k V - 1) - 1 ≤
      min (finrank k U) (finrank k V - 1) - 1 + (finrank k V - 2) + 1 := by
    generalize min (finrank k U) (finrank k V - 1) = m
    omega
  exact le_trans (Nat.add_le_add_left (min_le_min_left _ key) _) hmix

/-- **The growth inequality (inc)** (`IncBound`) from uniform sections. -/
theorem incBound_of_uniformSections
    (hupt : ∀ (K : Type) [Field K] [Algebra k K] (hK : IsFunctionField k K), UniformSections hK) :
    IncBound k := by
  intro K _ _ hK hKk z U h1 hz hUH hgen j hj
  set H := Divisor.poles hK z with hH
  haveI : FiniteDimensional k (riemannRochSpace H) := finiteDimensional_riemannRochSpace hK H
  have hpowL : ∀ i : ℕ, U ^ i ≤ riemannRochSpace (i • H) := fun i =>
    (pow_le_pow_of_le hUH i).trans (riemannRochSpace_pow_le_riemannRochSpace_nsmul H i)
  have hfin : ∀ i : ℕ, FiniteDimensional k ↥(U ^ i) := fun i => by
    haveI := finiteDimensional_riemannRochSpace hK (i • H)
    exact Submodule.finiteDimensional_of_le (hpowL i)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hfin' : FiniteDimensional k ↥(U ^ i * U) := by rw [← pow_succ]; exact hfin (i + 1)
  rw [show i + 1 - 1 = i by omega, pow_succ]
  by_cases htr : IsAlgebraic k (z : K)
  · -- `K` is infinite over the finite extension `k⟮z⟯`
    have hzero : finrank k⟮(z : K)⟯ K = 0 := by
      apply Module.finrank_of_not_finite
      intro hfinK
      haveI := IntermediateField.adjoin.finiteDimensional htr.isIntegral
      haveI : Module.Finite k K := Module.Finite.trans k⟮(z : K)⟯ K
      obtain ⟨t, ht⟩ := IsFunctionField.exists_transcendental hK
      exact ht (Algebra.IsAlgebraic.isAlgebraic t)
    rw [hzero, Nat.zero_min, add_zero]
    apply Submodule.finrank_mono
    intro x hx
    simpa using Submodule.mul_mem_mul hx h1
  · have hU0 : U ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1))
    obtain ⟨G, hG⟩ := exists_least_pole hK hU0 hUH
    -- the exact pole divisor of `U` is `(z)_∞`
    have hHG : H ≤ G := by
      have h0 : 0 ≤ G - H := by
        rw [WeilDivisor.nonneg_iff]
        intro P
        rw [WeilDivisor.coeff_sub, hH, Divisor.coeff_poles]
        have hP1 := (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mp (hG.1 h1) P
        have hPz := (mem_riemannRochSpace_iff_neg_le_ord z.ne_zero).mp (hG.1 hz) P
        rw [Place.ord_one] at hP1
        have : -P.ord (z : K) ⊔ 0 ≤ G.coeff P := sup_le (by omega) (by omega)
        omega
      exact sub_nonneg.mp h0
    have hGH : G = H := le_antisymm (hG.2 hUH) hHG
    have hdeg : (Divisor.degree G).toNat = finrank k⟮(z : K)⟯ K := by
      rw [hGH, hH, Divisor.degree_poles hK z htr, Int.toNat_natCast]
    have hbir : Birational U :=
      ⟨1, h1, one_ne_zero, by simpa only [div_one, Set.image_id'] using hgen⟩
    obtain ⟨f, hfU, hf0, Q, hQd, hQinj, hzero, hQG, -, hsV⟩ :=
      hupt K hK U U G le_rfl hbir hG
    have hUi : U ^ i ≤ riemannRochSpace (i • G) :=
      (pow_le_pow_of_le hG.1 i).trans (riemannRochSpace_pow_le_riemannRochSpace_nsmul G i)
    have hQGi : ∀ j, (i • G).coeff (Q j) = 0 := fun j => by
      rw [WeilDivisor.coeff_nsmul, hQG j, mul_zero]
    have hsUi : Separates (evalOn Q hQd (U ^ i)) (i * (finrank k U - 2)) :=
      separates_of_le (hsV.pow i) (evalOn_pow_le hQd U i)
    have h := mix_gen hK hQinj hQd hUi hQGi hG.1 hQG hfU hf0 hzero hsUi hsV
    rw [hdeg] at h
    have hmul : (i + 1) * (finrank k U - 2) = i * (finrank k U - 2) + (finrank k U - 2) :=
      Nat.succ_mul _ _
    rw [hmul, show 1 + (i * (finrank k U - 2) + (finrank k U - 2)) =
      i * (finrank k U - 2) + (finrank k U - 2) + 1 by ring]
    exact h

end FromUniform

/-! ### Descent along the constant field extension `K · k'` -/

section Descent

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K']
variable [Algebra k k'] [Algebra k K] [Algebra k K'] [Algebra k' K'] [Algebra K K']
variable [IsScalarTower k k' K'] [IsScalarTower k K K']

variable (k' K') in
/-- The `k'`-span in `K'` of a `k`-subspace of `K`. -/
noncomputable def bc (W : Submodule k K) : Submodule k' K' :=
  Submodule.span k' (algebraMap K K' '' (W : Set K))

theorem subset_bc (W : Submodule k K) {w : K} (hw : w ∈ W) :
    algebraMap K K' w ∈ bc k' K' W :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem bc_mono {W W' : Submodule k K} (h : W ≤ W') : bc k' K' W ≤ bc k' K' W' :=
  Submodule.span_mono (Set.image_mono h)

theorem bc_mul (W W' : Submodule k K) : bc k' K' (W * W') = bc k' K' W * bc k' K' W' := by
  apply le_antisymm
  · rw [bc, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    show algebraMap K K' x ∈ bc k' K' W * bc k' K' W'
    refine Submodule.mul_induction_on (C := fun x => algebraMap K K' x ∈ bc k' K' W * bc k' K' W')
      hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul]
      exact Submodule.mul_mem_mul (subset_bc W ha) (subset_bc W' hb)
    · rw [map_add]
      exact add_mem ha hb
  · rw [bc, bc, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    show algebraMap K K' a * algebraMap K K' b ∈ (bc k' K' (W * W') : Set K')
    rw [← map_mul]
    exact subset_bc _ (Submodule.mul_mem_mul ha hb)

theorem bc_one : bc k' K' (1 : Submodule k K) = 1 := by
  apply le_antisymm
  · rw [bc, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hx
    show algebraMap K K' (algebraMap k K c) ∈ (1 : Submodule k' K')
    rw [← IsScalarTower.algebraMap_apply k K K', IsScalarTower.algebraMap_apply k k' K']
    exact Submodule.mem_one.mpr ⟨_, rfl⟩
  · rw [Submodule.one_le]
    have := subset_bc (k' := k') (K' := K') (1 : Submodule k K) (Submodule.one_le.mp le_rfl)
    rwa [map_one] at this

theorem bc_pow (W : Submodule k K) : ∀ i : ℕ, bc k' K' (W ^ i) = bc k' K' W ^ i
  | 0 => by rw [pow_zero, pow_zero, bc_one]
  | i + 1 => by rw [pow_succ, pow_succ, bc_mul, bc_pow W i]

theorem finrank_bc [Algebra.IsSeparable k k'] (hex : IsIntegrallyClosedIn k K)
    (W : Submodule k K) [FiniteDimensional k W] :
    finrank k' (bc k' K' W) = finrank k W := by
  let b := Module.finBasis k W
  have hli : LinearIndependent k' (algebraMap K K' ∘ fun i => (b i : K)) :=
    linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn_of_isSeparable hex
      (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  have hspan : bc k' K' W = Submodule.span k' (Set.range (algebraMap K K' ∘ fun i => (b i : K))) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, hf, rfl⟩
      lift f to W using hf
      induction b.mem_span f using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using add_mem hx hy
      | smul a x _ hx =>
        rw [Submodule.coe_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
          ← Algebra.smul_def]
        exact Submodule.smul_of_tower_mem _ a hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, (b i).2, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

variable [Algebra.IsSeparable k k']

/-- **Descent of (inc)** along a separable algebraic constant field extension. -/
theorem incBound_descent (hinc : IncBound k') (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤) (z : Kˣ)
    (U : Submodule k K) (h1 : (1 : K) ∈ U) (hz : (z : K) ∈ U)
    (hUH : U ≤ riemannRochSpace (Divisor.poles hK z))
    (hgen : IntermediateField.adjoin k (U : Set K) = ⊤) (j : ℕ) (hj : 1 ≤ j) :
    finrank k ↥(U ^ (j - 1)) + min (finrank k⟮(z : K)⟯ K) (1 + j * (finrank k U - 2)) ≤
      finrank k ↥(U ^ j) := by
  have hK' : IsFunctionField k' K' := hK.of_constantCompositum_eq_top h
  have hK'k : IsIntegrallyClosedIn k' K' := IsIntegrallyClosedIn.of_constantCompositum_eq_top hKk h
  haveI : FiniteDimensional k (riemannRochSpace (Divisor.poles hK z)) :=
    finiteDimensional_riemannRochSpace hK _
  have hfin : ∀ i : ℕ, FiniteDimensional k ↥(U ^ i) := fun i => by
    haveI := finiteDimensional_riemannRochSpace hK (i • Divisor.poles hK z)
    exact Submodule.finiteDimensional_of_le ((pow_le_pow_of_le hUH i).trans
      (riemannRochSpace_pow_le_riemannRochSpace_nsmul _ i))
  have hdim : ∀ i : ℕ, finrank k' ↥(bc k' K' U ^ i) = finrank k ↥(U ^ i) := fun i => by
    haveI := hfin i
    rw [← bc_pow, finrank_bc hKk]
  haveI : FiniteDimensional k U := Submodule.finiteDimensional_of_le hUH
  have hdim1 : finrank k' ↥(bc k' K' U) = finrank k U := finrank_bc hKk U
  have hb : finrank k'⟮algebraMap K K' (z : K)⟯ K' = finrank k⟮(z : K)⟯ K :=
    finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top hKk h (z : K)
  have h1' : (1 : K') ∈ bc k' K' U := by simpa using subset_bc (k' := k') (K' := K') U h1
  have hz' : ((Units.map (algebraMap K K' : K →* K') z : K'ˣ) : K') ∈ bc k' K' U :=
    subset_bc U hz
  have hUH' : bc k' K' U ≤ riemannRochSpace (Divisor.poles (hK.of_constantCompositum_eq_top h)
      (Units.map (algebraMap K K' : K →* K') z)) := by
    have hL := riemannRochSpace_nsmul_poles_eq_span_of_constantCompositum_eq_top hK hKk h 1 z
    rw [one_smul, one_smul] at hL
    rw [hL]
    exact Submodule.span_mono (Set.image_mono hUH)
  have hgen' : IntermediateField.adjoin k' ((bc k' K' U : Submodule k' K') : Set K') = ⊤ := by
    rw [eq_top_iff, ← adjoin_image_eq_top_of_constantCompositum_eq_top hgen h]
    exact IntermediateField.adjoin.mono _ _ _ Submodule.subset_span
  have hmain := hinc K' (hK.of_constantCompositum_eq_top h) hK'k
    (Units.map (algebraMap K K' : K →* K') z) (bc k' K' U) h1' hz' hUH' hgen' j hj
  rw [hdim, hdim, hdim1] at hmain
  have hz'v : ((Units.map (algebraMap K K' : K →* K') z : K'ˣ) : K') = algebraMap K K' (z : K) :=
    rfl
  rw [hz'v, hb] at hmain
  exact hmain

/-- **Descent of Lemma `mix` at a general section** along a separable algebraic constant field
extension. -/
theorem mixBound_descent (hmix : MixBound k') (hK : IsFunctionField k K)
    (hKk : IsIntegrallyClosedIn k K) (h : constantCompositum K k' K' = ⊤)
    (U V : Submodule k K) (G : Divisor k K) (h1 : (1 : K) ∈ U) (hUV : U ≤ V)
    (hgen : IntermediateField.adjoin k (U : Set K) = ⊤)
    (hG : IsLeast {D | V ≤ riemannRochSpace D} G) :
    finrank k U + min (Divisor.degree G).toNat
        (finrank k V - 1 + min (finrank k U) (finrank k V - 1) - 1) ≤ finrank k ↥(U * V) := by
  haveI : Algebra.IsAlgebraic K K' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  haveI : Algebra.IsIntegral K K' := inferInstance
  haveI : ∀ P : Place k K, Finite {P' : Place k' K' // P'.restrict k K = P} := fun P =>
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK h P).to_subtype
  have hK' : IsFunctionField k' K' := hK.of_constantCompositum_eq_top h
  have hK'k : IsIntegrallyClosedIn k' K' := IsIntegrallyClosedIn.of_constantCompositum_eq_top hKk h
  haveI : FiniteDimensional k (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le hG.1
  haveI : FiniteDimensional k U := Submodule.finiteDimensional_of_le (hUV.trans hG.1)
  haveI : FiniteDimensional k (riemannRochSpace (G + G)) := finiteDimensional_riemannRochSpace hK _
  haveI : FiniteDimensional k ↥(U * V) := Submodule.finiteDimensional_of_le
    (Submodule.mul_le.mpr fun u hu v hv =>
      mul_mem_riemannRochSpace_add (hG.1 (hUV hu)) (hG.1 hv))
  have hLG : riemannRochSpace (Divisor.conorm k' K' G) = bc k' K' (riemannRochSpace G) :=
    riemannRochSpace_conorm_eq_span hKk h hK G
  have hG' : IsLeast {D | bc k' K' V ≤ riemannRochSpace D} (Divisor.conorm k' K' G) := by
    refine ⟨?_, fun D' hD' => ?_⟩
    · show bc k' K' V ≤ riemannRochSpace (Divisor.conorm k' K' G)
      rw [hLG]
      exact bc_mono hG.1
    · have hD'' : bc k' K' V ≤ riemannRochSpace D' := hD'
      apply sub_nonneg.mp
      rw [WeilDivisor.nonneg_iff]
      intro P'
      rw [WeilDivisor.coeff_sub, Divisor.coeff_conorm,
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one,
        one_mul]
      set P := P'.restrict k K
      -- some `v ∈ V` attains the bound of `G` at `P`
      obtain ⟨v, hvV, hv0, hvP⟩ : ∃ v ∈ V, v ≠ 0 ∧ P.ord v = -G.coeff P := by
        by_contra hno
        push_neg at hno
        have hle : V ≤ riemannRochSpace (G - WeilDivisor.ofPoint P) := by
          intro v hv
          by_cases hv0 : v = 0
          · rw [hv0]; exact zero_mem _
          rw [mem_riemannRochSpace_iff_neg_le_ord hv0]
          intro Q
          have hQ := (mem_riemannRochSpace_iff_neg_le_ord hv0).mp (hG.1 hv) Q
          by_cases hQP : Q = P
          · subst hQP
            have := hno v hv hv0
            rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]
            omega
          · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP]
            omega
        have hP := (WeilDivisor.nonneg_iff _).mp (sub_nonneg.mpr (hG.2 hle)) P
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hP
        omega
      have hv' : algebraMap K K' v ∈ riemannRochSpace D' := hD'' (subset_bc V hvV)
      have hv'0 : algebraMap K K' v ≠ 0 := (map_ne_zero _).mpr hv0
      have hord := (mem_riemannRochSpace_iff_neg_le_ord hv'0).mp hv' P'
      rw [Place.ord_algebraMap_restrict k K P' v,
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h, Nat.cast_one,
        one_mul, hvP] at hord
      omega
  have hdeg : Divisor.degree (Divisor.conorm k' K' G) = Divisor.degree G :=
    Divisor.degree_conorm_of_constantCompositum_eq_top hK hKk h G
  have h1' : (1 : K') ∈ bc k' K' U := by simpa using subset_bc (k' := k') (K' := K') U h1
  have hgen' : IntermediateField.adjoin k' ((bc k' K' U : Submodule k' K') : Set K') = ⊤ := by
    rw [eq_top_iff, ← adjoin_image_eq_top_of_constantCompositum_eq_top hgen h]
    exact IntermediateField.adjoin.mono _ _ _ Submodule.subset_span
  have hmain := hmix K' hK' hK'k (bc k' K' U) (bc k' K' V) (Divisor.conorm k' K' G) h1'
    (bc_mono hUV) hgen' hG'
  rw [← bc_mul, finrank_bc hKk, finrank_bc hKk, finrank_bc hKk, hdeg] at hmain
  exact hmain

end Descent

/-! ### The constant field extension by an algebraic closure -/

section AlgClosed

variable {k : Type} [Field k]

/-- `K · k̄` inside an algebraic closure of `K`, with `k̄` algebraically closed. -/
theorem exists_algClosed_compositum (K : Type) [Field K] [Algebra k K] :
    ∃ (F' : IntermediateField K (AlgebraicClosure K)) (k' : IntermediateField k F'),
      IsAlgClosed k' ∧ Algebra.IsIntegral k k' ∧ constantCompositum K k' F' = ⊤ := by
  let Ω := AlgebraicClosure K
  let A := algebraicClosure k Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed k
  let F' := IntermediateField.adjoin K (A : Set Ω)
  let k' : IntermediateField k F' := A.comap (F'.val.restrictScalars k)
  have hmem : ∀ a : A, (a : Ω) ∈ F' := fun a => IntermediateField.subset_adjoin K _ a.2
  refine ⟨F', k', ?_, ?_, ?_⟩
  · let e : A ≃+* k' :=
      { toFun := fun a => ⟨⟨a, hmem a⟩, by
          show (F'.val.restrictScalars k) ⟨a, hmem a⟩ ∈ A
          exact a.2⟩
        invFun := fun x => ⟨((x : F') : Ω), x.property⟩
        left_inv := fun a => rfl
        right_inv := fun x => rfl
        map_mul' := fun a b => rfl
        map_add' := fun a b => rfl }
    exact IsAlgClosed.of_ringEquiv A k' e
  · refine ⟨fun x => ?_⟩
    have hx : IsIntegral k (((x : F') : Ω)) :=
      (mem_algebraicClosure_iff.mp (show ((x : F') : Ω) ∈ A from x.property)).isIntegral
    exact (isIntegral_algHom_iff ((F'.val.restrictScalars k).comp k'.val)
      (Subtype.val_injective.comp Subtype.val_injective)).mp hx
  · let T' : Set F' := Subtype.val ⁻¹' (A : Set Ω)
    have hT'T : Subtype.val '' T' = (A : Set Ω) :=
      Set.image_preimage_eq_of_subset fun x hx => by
        simpa using IntermediateField.subset_adjoin K (A : Set Ω) hx
    have htop : IntermediateField.adjoin K T' = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, hT'T, IntermediateField.lift_top]
    rw [eq_top_iff, ← htop, constantCompositum_def]
    refine IntermediateField.adjoin.mono _ _ _ fun x hx => ?_
    exact ⟨⟨x, hx⟩, rfl⟩

end AlgClosed

/-! ### The uniform position theorem and `pts` case (A) -/

/-- **The uniform position theorem** (classical, characteristic zero; Harris, in the full
symmetric monodromy form): over an algebraically closed field of characteristic zero, a general
hyperplane section of a birational linear system consists of `deg` distinct points in uniform
position (`UniformSections`). -/
def UniformPositionThm : Prop :=
  ∀ (k₀ : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] (K : Type) [Field K] [Algebra k₀ K]
    (hK : IsFunctionField k₀ K), UniformSections hK

variable {k : Type} [Field k] [CharZero k]

/-- **(inc)** over any field of characteristic zero, from the uniform position theorem. -/
theorem incBound_of_upt (hupt : UniformPositionThm) : IncBound k := by
  intro K _ _ hK hKk z U h1 hz hUH hgen j hj
  obtain ⟨F', k', hac, hint, h⟩ := exists_algClosed_compositum (k := k) K
  haveI := hac
  haveI := hint
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact incBound_descent (incBound_of_uniformSections (hupt k')) hK hKk h z U h1 hz hUH hgen j hj

/-- **Lemma `mix` at a general section** over any field of characteristic zero, from the uniform
position theorem. -/
theorem mixBound_of_upt (hupt : UniformPositionThm) : MixBound k := by
  intro K _ _ hK hKk U V G h1 hUV hgen hG
  obtain ⟨F', k', hac, hint, h⟩ := exists_algClosed_compositum (k := k) K
  haveI := hac
  haveI := hint
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  haveI : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact mixBound_descent (mixBound_of_uniformSections (hupt k')) hK hKk h U V G h1 hUV hgen hG

/-- **Theorem `pts`, case (A)**, from the uniform position theorem alone: `Γ` symmetric of degree
`N`, `W ∋ 1`, `dim W = r + 1`, `dim W² = 2r + 1 + γ`, `4γ < r`, `N ≥ 4r + 1 + ⌈3γ/2⌉`; then `Γ`
lies on a curve of degree at most `r + γ`. -/
theorem pts_A_of_upt {F : Type} [Field F] [Algebra k F] [FiniteDimensional k F]
    (hsym : IsSymmetric k F) (hupt : UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k (W * W) = 2 * r + 1 + γ)
    (hA : 4 * γ < r) (hd : 4 * r + 1 + (3 * γ + 1) / 2 ≤ finrank k F) :
    CurveThrough W h1 (r + γ) :=
  LocalAlg.pts_A_of_inc hsym (incBound_of_upt hupt) (mixBound_of_upt hupt) W h1 hr hW hW2 hA hd

end Castelnuovo.UPT
