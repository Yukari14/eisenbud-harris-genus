import Castelnuovo.EnlargeSym
import Castelnuovo.GenericPencil
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# Theorem `pts`, case (B)

The derivative step of `linear_ranges.tex` (§4): induction on the excess `γ`. The generic pencil
(`GenericPencil.exists_pencil_dichotomy`) either gives the Veronese branch
(`PtsB.pts_B_veronese`), or a proper subspace `S ∋ a` of `W` whose excess has dropped. In the
second case the induction hypothesis applied to `a⁻¹S` and Lemma `enlarge` at a symmetric point
(`EnlargeSym.curveThrough_enlarge`) give the curve through `a⁻¹W`; rescaling by `a` gives the
curve through `W` (principal divisors have degree zero).

Only the uniform position theorem (`UPT.UniformPositionThm`) is assumed.
-/

namespace Castelnuovo.PtsBFull

open Module TauCeti AlgebraicGeometry Castelnuovo.Sym Castelnuovo.PtsA

variable {k F : Type} [Field k] [Field F] [Algebra k F]

section Scale

/-- Multiplication by a nonzero element preserves dimensions of subspaces. -/
theorem finrank_map_mulLeft {x : F} (hx : x ≠ 0) (X : Submodule k F) :
    finrank k (X.map (LinearMap.mulLeft k x)) = finrank k X :=
  (Submodule.equivMapOfInjective _
    (fun y z h => mul_left_cancel₀ hx (by simpa using h)) X).finrank_eq.symm

/-- Rescaling commutes with products of subspaces. -/
theorem map_mulLeft_mul (x : F) (X Y : Submodule k F) :
    X.map (LinearMap.mulLeft k x) * Y.map (LinearMap.mulLeft k x) =
      (X * Y).map (LinearMap.mulLeft k (x * x)) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    refine ⟨m * n, Submodule.mul_mem_mul hm hn, ?_⟩
    simp only [LinearMap.mulLeft_apply]
    ring
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro m hm n hn
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    have e : x * x * (m * n) = (LinearMap.mulLeft k x m) * (LinearMap.mulLeft k x n) := by
      simp only [LinearMap.mulLeft_apply]
      ring
    rw [e]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hm) (Submodule.mem_map_of_mem hn)

/-- **Rescaling the coordinates** by a nonzero `a ∈ W`: a curve of degree `e` through the
points in the coordinates `a⁻¹W` is one through them in the coordinates `W` (the lift is divided
by the lift of `a⁻¹`, which moves the pole divisor by a principal divisor). -/
theorem curveThrough_of_map_mulLeft {W : Submodule k F} (h1 : (1 : F) ∈ W) {a : F} (ha : a ∈ W)
    (ha0 : a ≠ 0) (h1' : (1 : F) ∈ W.map (LinearMap.mulLeft k a⁻¹)) {e : ℕ}
    (hc : CurveThrough (W.map (LinearMap.mulLeft k a⁻¹)) h1' e) : CurveThrough W h1 e := by
  obtain ⟨K, _, _, hK, hKk, 𝔓, ρ, L', G', hρ, hL1, hLρ, hgen, hdeg, hLG⟩ := hc
  let ι : W →ₗ[k] W.map (LinearMap.mulLeft k a⁻¹) :=
    (LinearMap.mulLeft k a⁻¹).submoduleMap W
  have hι : ∀ w : W, ((ι w : W.map (LinearMap.mulLeft k a⁻¹)) : F) = a⁻¹ * w := fun w => by
    simp [ι]
  obtain ⟨hu𝒪, hρu⟩ := hLρ (ι ⟨1, h1⟩)
  set u : K := L' (ι ⟨1, h1⟩) with hu
  have hρu' : ρ ⟨u, hu𝒪⟩ = a⁻¹ := by rw [hρu, hι]; simp
  have hu0 : u ≠ 0 := by
    intro h0
    have e : (⟨u, hu𝒪⟩ : 𝔓.integers) = 0 := Subtype.ext h0
    have := hρu'
    rw [e, map_zero] at this
    exact inv_ne_zero ha0 this.symm
  have hval : 𝔓.valuation u = 1 := by
    refine le_antisymm (𝔓.mem_integers_iff.mp hu𝒪) (not_lt.mp fun hlt => ?_)
    have hmem : (⟨u, hu𝒪⟩ : 𝔓.integers) ∈ IsLocalRing.maximalIdeal 𝔓.integers :=
      (𝔓.mem_maximalIdeal_iff_valuation_lt_one).mpr hlt
    rw [← ker_eq_maximalIdeal hρ, RingHom.mem_ker, hρu'] at hmem
    exact inv_ne_zero ha0 hmem
  have huinv : u⁻¹ ∈ 𝔓.integers :=
    𝔓.mem_integers_iff.mpr (by rw [map_inv₀, hval, inv_one])
  have hρinv : ρ ⟨u⁻¹, huinv⟩ = a := by
    have hmul : (⟨u⁻¹, huinv⟩ : 𝔓.integers) * ⟨u, hu𝒪⟩ = 1 :=
      Subtype.ext (show u⁻¹ * u = 1 from inv_mul_cancel₀ hu0)
    have h2 := congrArg ρ hmul
    rw [map_mul, map_one, hρu'] at h2
    calc ρ ⟨u⁻¹, huinv⟩ = ρ ⟨u⁻¹, huinv⟩ * a⁻¹ * a := by
          rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      _ = a := by rw [h2, one_mul]
  let L : W →ₗ[k] K := (LinearMap.mulLeft k u⁻¹).comp (L'.comp ι)
  have hLapp : ∀ w, L w = u⁻¹ * L' (ι w) := fun w => rfl
  have hlift : ∀ w : W, ∃ h : L w ∈ 𝔓.integers, ρ ⟨L w, h⟩ = w := by
    intro w
    obtain ⟨hw𝒪, hρw⟩ := hLρ (ι w)
    have hmem : L w ∈ 𝔓.integers := mul_mem huinv hw𝒪
    refine ⟨hmem, ?_⟩
    have e : (⟨L w, hmem⟩ : 𝔓.integers) = ⟨u⁻¹, huinv⟩ * ⟨L' (ι w), hw𝒪⟩ := rfl
    rw [e, map_mul, hρinv, hρw, hι, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hLa : L ⟨a, ha⟩ = u⁻¹ := by
    have e : ι ⟨a, ha⟩ = ⟨1, h1'⟩ := Subtype.ext (by rw [hι]; exact inv_mul_cancel₀ ha0)
    rw [hLapp, e, hL1, mul_one]
  have hgen' : IntermediateField.adjoin k (Set.range L) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have e : (⟨_, hx⟩ : W.map (LinearMap.mulLeft k a⁻¹)) = ι ⟨y, hy⟩ :=
      Subtype.ext (by rw [hι]; simp)
    have e2 : L' (ι ⟨y, hy⟩) = (L ⟨a, ha⟩)⁻¹ * L ⟨y, hy⟩ := by
      rw [hLa, inv_inv, hLapp, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [e, e2]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩))
      (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩)
  let z : Kˣ := Units.mk0 u⁻¹ (inv_ne_zero hu0)
  refine ⟨K, inferInstance, inferInstance, hK, hKk, 𝔓, ρ, L, G' - Divisor.principal hK z, hρ,
    ?_, hlift, hgen', ?_, ?_⟩
  · rw [hLapp]
    exact inv_mul_cancel₀ hu0
  · rw [Divisor.degree_sub, Divisor.degree_principal, sub_zero]
    exact hdeg
  · intro w
    rw [hLapp]
    exact mul_mem_riemannRochSpace_sub_principal hK z (hLG (ι w))

end Scale

/-- The induction on the excess `γ` behind case (B). -/
theorem pts_B_aux [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (γ : ℕ) :
    ∀ (W : Submodule k F) (h1 : (1 : F) ∈ W) (r : ℕ), 2 ≤ r → finrank k W = r + 1 →
      finrank k ↥(W * W) = 2 * r + 1 + γ → 2 * γ < r → 11 * r + 1 ≤ finrank k F →
      CurveThrough W h1 (r + γ) := by
  induction γ using Nat.strong_induction_on with
  | _ γ ih =>
  intro W h1 r hr hW hW2 hB hd
  rcases GenericPencil.exists_pencil_dichotomy hsym W h1 hW (by omega) with
    ⟨a, ha, b, hb, h3⟩ | ⟨a, ha, ha0, S, hSW, haS, hSne, hcod, hdesc⟩
  · exact PtsB.pts_B_veronese hsym hupt W h1 hr hW hW2 hB hd ha hb h3
  -- the numerical data of the descent step
  have hS0 : S ≠ ⊥ := fun h => ha0 ((Submodule.mem_bot k).mp (h ▸ haS))
  have hsle : finrank k S ≤ r + 1 := hW ▸ Submodule.finrank_mono hSW
  have hslt : finrank k S < r + 1 := by
    refine lt_of_le_of_ne hsle fun h => hSne ?_
    exact Submodule.eq_of_le_of_finrank_eq hSW (h.trans hW.symm)
  have hs1 : 1 ≤ finrank k S :=
    Nat.one_le_iff_ne_zero.mpr fun h => hS0 (Submodule.finrank_eq_zero.mp h)
  have hSS : 2 * finrank k S ≤ finrank k ↥(S * S) + 1 := by
    have h := finrank_mul_ge_of_symmetric hsym hS0 hS0
    rw [min_eq_right (by omega)] at h
    omega
  obtain ⟨c, hc⟩ : ∃ c, finrank k S + c = r + 1 := ⟨r + 1 - finrank k S, by omega⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, finrank k ↥(S * W) = 2 * r + 1 + lam :=
    ⟨finrank k ↥(S * W) - (2 * r + 1), by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', finrank k S = r' + 1 := ⟨finrank k S - 1, by omega⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ', finrank k ↥(S * S) = 2 * r' + 1 + γ' :=
    ⟨finrank k ↥(S * S) - (2 * r' + 1), by omega⟩
  have hcl : c + lam ≤ γ := by omega
  have hγl : γ' ≤ lam := by omega
  -- rescale by `a⁻¹`, so that the subspace contains `1`
  have hainv : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have h1S' : (1 : F) ∈ S.map (LinearMap.mulLeft k a⁻¹) := ⟨a, haS, by simp [ha0]⟩
  have h1W' : (1 : F) ∈ W.map (LinearMap.mulLeft k a⁻¹) := ⟨a, ha, by simp [ha0]⟩
  have hS'W' : S.map (LinearMap.mulLeft k a⁻¹) ≤ W.map (LinearMap.mulLeft k a⁻¹) :=
    Submodule.map_mono hSW
  have hdS' : finrank k (S.map (LinearMap.mulLeft k a⁻¹)) = r' + 1 := by
    rw [finrank_map_mulLeft hainv]; exact hr'
  have hdW' : finrank k (W.map (LinearMap.mulLeft k a⁻¹)) = r + 1 := by
    rw [finrank_map_mulLeft hainv]; exact hW
  have hdSS' : finrank k ↥(S.map (LinearMap.mulLeft k a⁻¹) * S.map (LinearMap.mulLeft k a⁻¹)) =
      2 * r' + 1 + γ' := by
    rw [map_mulLeft_mul, finrank_map_mulLeft (mul_ne_zero hainv hainv)]; exact hγ'
  have hdSW' : finrank k ↥(S.map (LinearMap.mulLeft k a⁻¹) * W.map (LinearMap.mulLeft k a⁻¹)) =
      2 * r + 1 + lam := by
    rw [map_mulLeft_mul, finrank_map_mulLeft (mul_ne_zero hainv hainv)]; exact hlam
  -- the induction hypothesis for `a⁻¹S`
  have hcur := ih γ' (by omega) (S.map (LinearMap.mulLeft k a⁻¹)) h1S' r' (by omega) hdS' hdSS'
    (by omega) (by omega)
  -- Lemma `enlarge` from `a⁻¹S` to `a⁻¹W`
  have hbig := EnlargeSym.curveThrough_enlarge hsym hupt hS'W' h1S' h1W' (r := r) (c := c)
    (lam := lam) (e := r' + γ') (by omega) (by rw [finrank_map_mulLeft hainv]; omega) hdW'
    hdSW'.le (by omega) (by omega) (by omega) (by omega) hcur
  -- rescale back by `a`
  exact curveThrough_of_map_mulLeft h1 ha ha0 h1W' (PtsB.curveThrough_mono hbig (by omega))

/-- **Theorem `pts`, case (B)** (§4, "The derivative step"). A symmetric point `Γ ⊂ ℙ^r` of
degree `d` with `h_Γ(2) = 2r + 1 + γ`, `r ≥ 2`, `r > 2γ` and `d ≥ 11r + 1` lies on a
geometrically integral curve of degree at most `r + γ`, through which the residue map is
defined at the marked point. Only the uniform position theorem is assumed. -/
theorem pts_B [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k (W * W) = 2 * r + 1 + γ)
    (hB : 2 * γ < r) (hd : 11 * r + 1 ≤ finrank k F) :
    CurveThrough W h1 (r + γ) :=
  pts_B_aux hsym hupt γ W h1 r hr hW hW2 hB hd

end Castelnuovo.PtsBFull
