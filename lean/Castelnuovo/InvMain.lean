import Castelnuovo.InvCubic
import Castelnuovo.InvSym
import Castelnuovo.InvEnd

/-!
# The quadratic inverse theorem

Source: `eh_large_ranges.tex`, §4. Induction on the excess `γ`, given the dichotomy
`InverseDichotomy` (the Veronese branch, or a proper subspace `S ∋ a` with a good chain to `W`
over the algebraic closure). The Veronese branch is `inverse_veronese`; in the other branch the
induction hypothesis for `a⁻¹S`, the chain version of Lemma `enlarge`
(`curveThrough_chain_max`) and the degree reduction `curveThrough_reduce` give the curve
through `a⁻¹W`, and rescaling by `a` gives the curve through `W`.
-/

namespace Castelnuovo.Inverse

open Module TauCeti AlgebraicGeometry Castelnuovo.Sym Castelnuovo.PtsA Castelnuovo.PtsBFull
open scoped TensorProduct

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The dichotomy (to be supplied by `exists_inverse_dichotomy`). -/
def InverseDichotomy (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (W : Submodule k F), (1 : F) ∈ W → ∀ {r : ℕ}, finrank k W = r + 1 →
    2 * r + 1 ≤ finrank k F → finrank k ↥(W * W) + 1 ≤ 3 * r →
    (∃ a ∈ W, ∃ b ∈ W, W * (W * W) = Submodule.span k {a, b} * (W * W)) ∨
    (∃ a ∈ W, a ≠ 0 ∧ ∃ S : Submodule k F, S ≤ W ∧ a ∈ S ∧ S ≠ W ∧
      finrank k ↥(S * W) + finrank k W ≤ finrank k ↥(W * W) + finrank k S ∧
      finrank k ↥(S * S) + 2 * finrank k W ≤ finrank k ↥(S * W) + 2 * finrank k S ∧
      2 * r + 1 ≤ finrank k ↥(S * W) ∧
      GoodChainBar k S W)

/-- `k' ⊗ (cX) = (1 ⊗ c)(k' ⊗ X)`. -/
theorem bc_map_mulLeft (k' : Type) [Field k'] [Algebra k k'] (X : Submodule k F) (c : F) :
    bc k' (X.map (LinearMap.mulLeft k c)) =
      (bc k' X).map (LinearMap.mulLeft k'
        ((Algebra.TensorProduct.includeRight : F →ₐ[k] k' ⊗[k] F) c)) := by
  unfold bc
  rw [Submodule.map_span]
  congr 1
  rw [Submodule.map_coe, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro x _
  simp [map_mul]

/-- Good chains over the algebraic closure are transported by rescaling. -/
theorem GoodChainBar.map_mulLeft {S W : Submodule k F} (h : GoodChainBar k S W) {c : F}
    (hc : c ≠ 0) :
    GoodChainBar k (S.map (LinearMap.mulLeft k c)) (W.map (LinearMap.mulLeft k c)) := by
  intro k' _ _ _ _
  let u : (k' ⊗[k] F)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight : F →ₐ[k] k' ⊗[k] F).toMonoidHom
      (Units.mk0 c hc)
  have hu : (u : k' ⊗[k] F) = (Algebra.TensorProduct.includeRight : F →ₐ[k] k' ⊗[k] F) c := by
    simp [u]
  have := (h k').map_mulLeft u
  rw [hu] at this
  rw [bc_map_mulLeft, bc_map_mulLeft]
  exact this

/-- The induction on the excess `γ`. -/
theorem quadratic_inverse_aux [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (hdich : InverseDichotomy k F) (γ : ℕ) :
    ∀ (W : Submodule k F) (h1 : (1 : F) ∈ W) (r : ℕ), 2 ≤ r → finrank k W = r + 1 →
      finrank k ↥(W * W) = 2 * r + 1 + γ → γ + 2 ≤ r → 7 * (r + γ) + 2 ≤ finrank k F →
      CurveThrough W h1 (r + γ) := by
  induction γ using Nat.strong_induction_on with
  | _ γ ih =>
  intro W h1 r hr hW hW2 hγ hd
  rcases hdich W h1 hW (by omega) (by omega) with
    ⟨a, ha, b, hb, h3⟩ | ⟨a, ha, ha0, S, hSW, haS, hSne, hi1, hi2, hSWge, hchain⟩
  · exact inverse_veronese hsym hupt W h1 hr hW hW2 hγ hd ha hb h3
  -- the numerical data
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
  -- rescale by `a⁻¹`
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
  have hdWW' : finrank k ↥(W.map (LinearMap.mulLeft k a⁻¹) * W.map (LinearMap.mulLeft k a⁻¹)) =
      2 * r + 1 + γ := by
    rw [map_mulLeft_mul, finrank_map_mulLeft (mul_ne_zero hainv hainv)]; exact hW2
  have hchain' := hchain.map_mulLeft hainv
  -- the induction hypothesis for `a⁻¹S`
  have hcur := ih γ' (by omega) (S.map (LinearMap.mulLeft k a⁻¹)) h1S' r' (by omega) hdS' hdSS'
    (by omega) (by omega)
  -- Lemma `enlarge` along the good chain, from `a⁻¹S` to `a⁻¹W`
  have hbig := curveThrough_chain_max hsym hupt hS'W' h1S' h1W' (r := r) (c := c)
    (lam := lam) (e := r' + γ') (s := r' + 1) (by omega) hdS' (by omega) hdW'
    hdSW'.le hchain' (by omega) (by rw [hdSW', hdSS']; omega)
    (by rw [hdSW', hdSS']; omega) (by omega) (by rw [hdSW', hdSS']; omega) hcur
  -- reduce the degree to `r + γ`
  have hred := curveThrough_reduce hupt _ h1W' hdW' hdWW' hγ
    (by rw [hdSW', hdSS']; omega) hbig
  -- rescale back by `a`
  exact curveThrough_of_map_mulLeft h1 ha ha0 h1W' hred

/-- **The quadratic inverse theorem**, given the dichotomy. -/
theorem quadratic_inverse_of_dich [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm) (hdich : InverseDichotomy k F)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ)
    (hγ : γ + 2 ≤ r) (hd : 7 * (r + γ) + 2 ≤ finrank k F) :
    CurveThrough W h1 (r + γ) :=
  quadratic_inverse_aux hsym hupt hdich γ W h1 r hr hW hW2 hγ hd

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.quadratic_inverse_of_dich
