import Castelnuovo.QSixMain

/-!
# Theorem Q, end of §8: the jet algebra `L[ε]/(ε³)`

`T3 L = L[X]/(X³)`, the constant term `ev3 : T3 L → L`, and the three facts used in the count:
`z = ev3 z + ε z'`, elements with nonzero constant term are units, and `1, εw, (εw)²` span
`T3 L` whenever `ev3 w ≠ 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.Q.End

open Module Polynomial

/-- `L[ε]/(ε³) = L[X]/(X³)`. -/
abbrev T3 (L : Type*) [Field L] := AdjoinRoot (X ^ 3 : L[X])

variable {L : Type*} [Field L]

/-- `ε`. -/
noncomputable def ε3 : T3 L := AdjoinRoot.root (X ^ 3 : L[X])

theorem eps3_cube : (ε3 : T3 L) ^ 3 = 0 := by
  have := AdjoinRoot.eval₂_root (X ^ 3 : L[X])
  simpa [ε3] using this

/-- The power basis `1, ε, ε²`. -/
noncomputable def pb3 : PowerBasis L (T3 L) := AdjoinRoot.powerBasis' (monic_X_pow 3)

instance : Module.Finite L (T3 L) := pb3.finite

theorem finrank_T3 : finrank L (T3 L) = 3 := by rw [pb3.finrank]; simp [pb3]

/-- The constant term `L[ε]/(ε³) → L`. -/
noncomputable def ev3 : T3 L →ₐ[L] L :=
  AdjoinRoot.liftAlgHom (X ^ 3 : L[X]) (AlgHom.id L L) (0 : L) (by simp)

theorem ev3_eps : ev3 (ε3 : T3 L) = 0 := by
  simp [ev3, ε3]

theorem ev3_mk (f : L[X]) : ev3 (AdjoinRoot.mk (X ^ 3 : L[X]) f) = f.eval 0 := by
  simp [ev3, AdjoinRoot.liftAlgHom, Polynomial.eval₂_eq_eval_map]

/-- `z = z(0) + ε z'`. -/
theorem decomp (z : T3 L) : ∃ z', z = algebraMap L (T3 L) (ev3 z) + ε3 * z' := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : X ∣ f - C (f.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨g, hg⟩ := hd
  refine ⟨AdjoinRoot.mk _ g, ?_⟩
  rw [ev3_mk, ε3, ← AdjoinRoot.mk_X, ← map_mul, ← hg, map_sub, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]
  ring

theorem isUnit_of_ev3 {z : T3 L} (hz : ev3 z ≠ 0) : IsUnit z := by
  obtain ⟨z', hz'⟩ := decomp z
  rw [hz']
  refine IsNilpotent.isUnit_add_left_of_commute ⟨3, ?_⟩
    ((isUnit_iff_ne_zero.2 hz).map (algebraMap L (T3 L))) (Commute.all _ _)
  rw [mul_pow, eps3_cube, zero_mul]

/-- `ε² w = w(0) ε²`. -/
theorem eps_sq_mul (w : T3 L) :
    ε3 ^ 2 * w = algebraMap L (T3 L) (ev3 w) * ε3 ^ 2 := by
  obtain ⟨w', hw'⟩ := decomp w
  conv_lhs => rw [hw']
  linear_combination w' * eps3_cube (L := L)

/-- If `w(0) ≠ 0`, then `1, εw, (εw)²` span `L[ε]/(ε³)`. -/
theorem span_top {w : T3 L} (hw : ev3 w ≠ 0) (V : Submodule L (T3 L)) (h1 : 1 ∈ V)
    (h2 : ε3 * w ∈ V) (h3 : (ε3 * w) ^ 2 ∈ V) : V = ⊤ := by
  have smul_mem' : ∀ (c : L) {z : T3 L}, z ∈ V → algebraMap L (T3 L) c * z ∈ V := by
    intro c z hz
    rw [← Algebra.smul_def]
    exact V.smul_mem c hz
  -- `ε² ∈ V`
  have he2 : ε3 ^ 2 ∈ V := by
    have hsq : (ε3 * w) ^ 2 = algebraMap L (T3 L) (ev3 w ^ 2) * ε3 ^ 2 := by
      rw [show (ε3 * w) ^ 2 = ε3 ^ 2 * w ^ 2 by ring, eps_sq_mul, map_pow]
    have := smul_mem' (ev3 w ^ 2)⁻¹ h3
    rwa [hsq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hw), map_one,
      one_mul] at this
  -- `ε ∈ V`
  have he1 : ε3 ∈ V := by
    obtain ⟨w', hw'⟩ := decomp w
    have hew : ε3 * w = algebraMap L (T3 L) (ev3 w) * ε3 + algebraMap L (T3 L) (ev3 w') * ε3 ^ 2 := by
      rw [← eps_sq_mul]
      conv_lhs => rw [hw']
      ring
    have hm : algebraMap L (T3 L) (ev3 w) * ε3 ∈ V := by
      have := V.sub_mem h2 (smul_mem' (ev3 w') he2)
      rwa [hew, add_sub_cancel_right] at this
    have := smul_mem' (ev3 w)⁻¹ hm
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, one_mul] at this
  -- everything
  rw [eq_top_iff]
  intro z _
  obtain ⟨z₁, hz₁⟩ := decomp z
  obtain ⟨z₂, hz₂⟩ := decomp z₁
  have hz : z = algebraMap L (T3 L) (ev3 z) * 1 + algebraMap L (T3 L) (ev3 z₁) * ε3 +
      ε3 ^ 2 * z₂ := by
    conv_lhs => rw [hz₁, hz₂]
    ring
  rw [hz, eps_sq_mul]
  exact V.add_mem (V.add_mem (smul_mem' _ h1) (smul_mem' _ he1)) (smul_mem' _ he2)

end Castelnuovo.Q.End
