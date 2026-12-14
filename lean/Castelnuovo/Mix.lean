import Castelnuovo.EnlargeFits
import Castelnuovo.Separation

/-!
# Lemma `mix`

Source: `linear_ranges.tex`, Section 3, Lemma `mix`: for `U ⊆ V` on a curve, with `V` cutting
the general hyperplane section in `e` distinct points,
`dim UV ≥ dim U + min(e, h − 1 + min(s, h − 1) − 1)`.

Proof (as in the paper). Let `f ∈ V` have zero divisor `G + div f = Q_1 + … + Q_e` (distinct
degree-one places off `G`). Restriction to the `Q_j` kills `f U ⊆ UV` (dimension `dim U`), and
its image contains the coordinatewise product of the restrictions of `U` and `V`, which has
dimension at least `min(e, a + b + 1)` when they separate `a` and `b` positions (`(cd)`,
`Castelnuovo.finrank_mul_ge`). The separation is the uniform position of the general hyperplane
section, a hypothesis here.
-/

namespace Castelnuovo.Enlarge

open Module TauCeti WithZero AlgebraicGeometry
open scoped Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Values at degree-one places -/

/-- The value of `f` at a place, when `f` is congruent to a constant there. -/
noncomputable def evalAt (Q : Place k F) (f : F) : k :=
  if h : ∃ c : k, Q.valuation (f - algebraMap k F c) < 1 then h.choose else 0

theorem evalAt_eq {Q : Place k F} {f : F} {c : k}
    (h : Q.valuation (f - algebraMap k F c) < 1) : evalAt Q f = c := by
  have hex : ∃ c : k, Q.valuation (f - algebraMap k F c) < 1 := ⟨c, h⟩
  rw [evalAt, dif_pos hex]
  have h2 := hex.choose_spec
  by_contra hne
  have hlt : Q.valuation (algebraMap k F (hex.choose - c)) < 1 := by
    have e : algebraMap k F (hex.choose - c) =
        (f - algebraMap k F c) - (f - algebraMap k F hex.choose) := by rw [map_sub]; ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt h h2)
  rw [val_const_eq_one _ (sub_ne_zero.mpr hne)] at hlt
  exact lt_irrefl _ hlt

theorem evalAt_spec {Q : Place k F} (hQ : Q.degree = 1) {f : F} (hf : Q.valuation f ≤ 1) :
    Q.valuation (f - algebraMap k F (evalAt Q f)) < 1 := by
  obtain ⟨c, hc⟩ := (Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.1 hQ) f
    ((Q.mem_integers_iff).mpr hf)
  rw [evalAt_eq hc]; exact hc

theorem evalAt_add {Q : Place k F} (hQ : Q.degree = 1) {f g : F} (hf : Q.valuation f ≤ 1)
    (hg : Q.valuation g ≤ 1) : evalAt Q (f + g) = evalAt Q f + evalAt Q g := by
  apply evalAt_eq
  have e : f + g - algebraMap k F (evalAt Q f + evalAt Q g) =
      (f - algebraMap k F (evalAt Q f)) + (g - algebraMap k F (evalAt Q g)) := by
    rw [map_add]; ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt (evalAt_spec hQ hf) (evalAt_spec hQ hg))

theorem evalAt_smul {Q : Place k F} (hQ : Q.degree = 1) {f : F} (hf : Q.valuation f ≤ 1)
    (c : k) : evalAt Q (c • f) = c * evalAt Q f := by
  apply evalAt_eq
  have e : c • f - algebraMap k F (c * evalAt Q f) =
      algebraMap k F c * (f - algebraMap k F (evalAt Q f)) := by
    rw [map_mul, Algebra.smul_def]; ring
  rw [e, Valuation.map_mul]
  calc _ ≤ 1 * Q.valuation (f - algebraMap k F (evalAt Q f)) :=
        mul_le_mul_left (val_const_le_one _ c) _
    _ < 1 := by rw [one_mul]; exact evalAt_spec hQ hf

theorem evalAt_mul {Q : Place k F} (hQ : Q.degree = 1) {f g : F} (hf : Q.valuation f ≤ 1)
    (hg : Q.valuation g ≤ 1) : evalAt Q (f * g) = evalAt Q f * evalAt Q g := by
  apply evalAt_eq
  have e : f * g - algebraMap k F (evalAt Q f * evalAt Q g) =
      (f - algebraMap k F (evalAt Q f)) * g +
        algebraMap k F (evalAt Q f) * (g - algebraMap k F (evalAt Q g)) := by
    rw [map_mul]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    calc _ ≤ Q.valuation (f - algebraMap k F (evalAt Q f)) * 1 := mul_le_mul_right hg _
      _ < 1 := by rw [mul_one]; exact evalAt_spec hQ hf
  · rw [Valuation.map_mul]
    calc _ ≤ 1 * Q.valuation (g - algebraMap k F (evalAt Q g)) :=
          mul_le_mul_left (val_const_le_one _ _) _
      _ < 1 := by rw [one_mul]; exact evalAt_spec hQ hg

/-! ### Restriction to a set of places -/

variable {e : ℕ} (Q : Fin e → Place k F)

/-- Functions regular at every `Q_j`. -/
def regAt : Submodule k F where
  carrier := {f | ∀ j, (Q j).valuation f ≤ 1}
  add_mem' hf hg j := (Valuation.map_add _ _ _).trans (max_le (hf j) (hg j))
  zero_mem' j := by simp
  smul_mem' c f hf j := by
    rw [Algebra.smul_def, Valuation.map_mul]
    exact mul_le_one' (val_const_le_one _ c) (hf j)

theorem mul_mem_regAt {f g : F} (hf : f ∈ regAt Q) (hg : g ∈ regAt Q) : f * g ∈ regAt Q :=
  fun j => by rw [Valuation.map_mul]; exact mul_le_one' (hf j) (hg j)

/-- Restriction to the places `Q_j`. -/
noncomputable def ev (hQ : ∀ j, (Q j).degree = 1) : regAt Q →ₗ[k] (Fin e → k) where
  toFun f := fun j => evalAt (Q j) f
  map_add' f g := by
    funext j
    exact evalAt_add (hQ j) (f.2 j) (g.2 j)
  map_smul' c f := by
    funext j
    exact evalAt_smul (hQ j) (f.2 j) c

/-- The restriction of a subspace `U ⊆ F` to the places `Q_j`. -/
noncomputable def evalOn (hQ : ∀ j, (Q j).degree = 1) (U : Submodule k F) :
    Submodule k (Fin e → k) :=
  (U.comap (regAt Q).subtype).map (ev Q hQ)

variable {Q}

theorem riemannRochSpace_le_regAt {G : Divisor k F} (hQG : ∀ j, G.coeff (Q j) = 0) :
    riemannRochSpace G ≤ regAt Q := by
  intro f hf j
  have := (mem_riemannRochSpace_iff.mp hf) (Q j)
  rwa [hQG j, exp_zero] at this

/-- **Lemma `mix`.** -/
theorem mix (hF : IsFunctionField k F) (hQ : Function.Injective Q)
    (hdegQ : ∀ j, (Q j).degree = 1) {U V : Submodule k F} (hUV : U ≤ V)
    {G : Divisor k F} (hVG : V ≤ riemannRochSpace G) (hQG : ∀ j, G.coeff (Q j) = 0)
    {f : F} (hfV : f ∈ V) (hf0 : f ≠ 0) (hD : zeroDiv hF G hf0 = marked Q Finset.univ)
    {a b : ℕ} (hUa : Separates (evalOn Q hdegQ U) a) (hVb : Separates (evalOn Q hdegQ V) b) :
    finrank k U + min e (a + b + 1) ≤ finrank k ↥(U * V) := by
  have hVreg : V ≤ regAt Q := hVG.trans (riemannRochSpace_le_regAt hQG)
  have hUreg : U ≤ regAt Q := hUV.trans hVreg
  have hUVreg : U * V ≤ regAt Q := Submodule.mul_le.mpr fun u hu v hv =>
    mul_mem_regAt Q (hUreg hu) (hVreg hv)
  haveI : FiniteDimensional k (riemannRochSpace (G + G)) :=
    finiteDimensional_riemannRochSpace hF _
  have hUV2 : U * V ≤ riemannRochSpace (G + G) := Submodule.mul_le.mpr fun u hu v hv =>
    mul_mem_riemannRochSpace_add (hVG (hUV hu)) (hVG hv)
  haveI : FiniteDimensional k ↥(U * V) := Submodule.finiteDimensional_of_le hUV2
  haveI : FiniteDimensional k (riemannRochSpace G) := finiteDimensional_riemannRochSpace hF _
  haveI : FiniteDimensional k ↥V := Submodule.finiteDimensional_of_le hVG
  haveI : FiniteDimensional k ↥U := Submodule.finiteDimensional_of_le (hUV.trans hVG)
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
  have hrk := finrank_map_add_inf_ker_sub (ev Q hdegQ) X
  -- the image contains the product of the restrictions
  have himg : evalOn Q hdegQ U * evalOn Q hdegQ V ≤ X.map (ev Q hdegQ) := by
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
  have hK0le : K0.comap (regAt Q).subtype ≤ X ⊓ LinearMap.ker (ev Q hdegQ) := by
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

end Castelnuovo.Enlarge
