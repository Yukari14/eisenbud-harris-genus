import Castelnuovo.PtsBFull

/-!
# The quadratic inverse theorem, part 1: cubic generation and the Veronese branch

Source: `eh_large_ranges.tex`, §4 (`sec:inverse`): Lemma `lem:cubicgen` and Case 1 of the proof of
Theorem `thm:inverse`.

* `cubicgen_core`: `1, x ∈ T`, `T³ = T² + xT²`, `dim T = R + 1`, `dim T² = 2R + 1 + η`,
  `3η < R`, `R ≥ 4`, `2d > 7(R + η) + 2`. Lemma `pc:first` holds with `S = T`, `P = T²`, and
  Lemma `pc:second`, the local algebra and the recovery of coordinates give a curve of degree
  `≤ R + η` (the cheap conditions are checked in the two cases `U₂ ≠ F`, `U₂ = F`).
* `cubicgen`: the same for a pencil `a, b ∈ V` with `V³ = span{a, b} V²` (rescale by `a⁻¹`).
* `inverse_veronese`: Case 1 of the inverse theorem. If `W³ = span{a, b} W²` then
  `W⁶ = span{a², b²} W⁴`, and `cubicgen` for the Veronese coordinates `W²` (`R = 2r + γ`,
  `η ≤ γ`) followed by `PtsB.curveThrough_half` gives a curve of degree `≤ r + γ`.

Only the uniform position theorem (`UPT.UniformPositionThm`) is assumed.
-/

namespace Castelnuovo.Inverse

open Module TauCeti Polynomial AlgebraicGeometry Castelnuovo.Sym Castelnuovo.PtsA

variable {k F : Type} [Field k] [Field F] [Algebra k F]

section Spans

/-- `span{c} · X = cX`. -/
theorem span_singleton_mul_eq_map (c : F) (X : Submodule k F) :
    Submodule.span k {c} * X = X.map (LinearMap.mulLeft k c) := by
  ext y
  rw [Submodule.mem_span_singleton_mul, Submodule.mem_map]
  simp only [LinearMap.mulLeft_apply]

/-- `span{1, x} · X = X + xX`. -/
theorem span_one_pair_mul (x : F) (X : Submodule k F) :
    Submodule.span k {1, x} * X = addMulLeft X x := by
  rw [show ({1, x} : Set F) = {1} ∪ {x} from rfl, Submodule.span_union, Submodule.sup_mul,
    ← Submodule.one_eq_span, one_mul, span_singleton_mul_eq_map]
  rfl

/-- `span{c} · span{a, b} = span{ca, cb}`. -/
theorem span_singleton_mul_pair (c a b : F) :
    Submodule.span k {c} * Submodule.span k {a, b} = Submodule.span k {c * a, c * b} := by
  rw [Submodule.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨u, rfl, v, hv, rfl⟩
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨c, rfl, a, Or.inl rfl, rfl⟩
    · exact ⟨c, rfl, b, Or.inr rfl, rfl⟩

/-- `span{a, b}⁴ ≤ span{a², b²} · span{a, b}²`. -/
theorem pair_pow_four_le (a b : F) :
    (Submodule.span k {a, b} * Submodule.span k {a, b}) *
        (Submodule.span k {a, b} * Submodule.span k {a, b}) ≤
      Submodule.span k {a * a, b * b} *
        (Submodule.span k {a, b} * Submodule.span k {a, b}) := by
  set PP := Submodule.span k {a, b} * Submodule.span k {a, b} with hPP
  set Q := Submodule.span k {a * a, b * b} with hQ
  have ha : a ∈ Submodule.span k {a, b} := Submodule.subset_span (Set.mem_insert _ _)
  have hb : b ∈ Submodule.span k {a, b} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have haa : a * a ∈ Q := Submodule.subset_span (Set.mem_insert _ _)
  have hbb : b * b ∈ Q := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hab : a * b ∈ PP := Submodule.mul_mem_mul ha hb
  have haa2 : a * a ∈ PP := Submodule.mul_mem_mul ha ha
  have hbb2 : b * b ∈ PP := Submodule.mul_mem_mul hb hb
  -- `Π² = Q ⊔ span{ab}`
  have hPPle : PP ≤ Q ⊔ Submodule.span k {a * b} := by
    rw [hPP, Submodule.mul_le]
    intro u hu v hv
    obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨d1, d2, rfl⟩ := Submodule.mem_span_pair.mp hv
    have e : (c1 • a + c2 • b) * (d1 • a + d2 • b) =
        ((c1 * d1) • (a * a) + (c2 * d2) • (b * b)) + (c1 * d2 + c2 * d1) • (a * b) := by
      simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_add]; ring
    rw [e]
    exact Submodule.add_mem_sup
      (add_mem (Submodule.smul_mem _ _ haa) (Submodule.smul_mem _ _ hbb))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  calc PP * PP ≤ (Q ⊔ Submodule.span k {a * b}) * PP := mul_le_mul' hPPle le_rfl
    _ = Q * PP ⊔ Submodule.span k {a * b} * PP := Submodule.sup_mul _ _ _
    _ ≤ Q * PP := by
        refine sup_le le_rfl ?_
        rw [Submodule.mul_le]
        intro u hu v hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [smul_mul_assoc]
        refine Submodule.smul_mem _ c ?_
        -- `ab · Π² ≤ Q Π²`, checked on generators of `Π²`
        have hv' := hPPle hv
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv'
        rw [mul_add]
        refine add_mem ?_ ?_
        · obtain ⟨e1, e2, rfl⟩ := Submodule.mem_span_pair.mp hy
          have e : a * b * (e1 • (a * a) + e2 • (b * b)) =
              e1 • ((a * a) * (a * b)) + e2 • ((b * b) * (a * b)) := by
            simp only [Algebra.smul_def]; ring
          rw [e]
          exact add_mem (Submodule.smul_mem _ _ (Submodule.mul_mem_mul haa hab))
            (Submodule.smul_mem _ _ (Submodule.mul_mem_mul hbb hab))
        · obtain ⟨e1, rfl⟩ := Submodule.mem_span_singleton.mp hz
          have e : a * b * (e1 • (a * b)) = e1 • ((a * a) * (b * b)) := by
            simp only [Algebra.smul_def]; ring
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul haa hbb2)

end Spans

/-- **Lemma `cubicgen`, normalized pencil**: `1, x ∈ T` with `T³ = T² + xT²`. -/
theorem cubicgen_core [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm)
    (T : Submodule k F) (h1 : (1 : F) ∈ T) {R η : ℕ} (hR4 : 4 ≤ R)
    (hT : finrank k T = R + 1) (hT2 : finrank k (T * T) = 2 * R + 1 + η)
    (hRη : 3 * η < R) (hd : 7 * (R + η) + 2 < 2 * finrank k F)
    {x : F} (hxT : x ∈ T) (h3 : T * (T * T) = addMulLeft (T * T) x) :
    CurveThrough T h1 (R + η) := by
  classical
  set N := finrank k F with hNdef
  set P := T * T with hPdef
  set l := finrank k P with hldef
  have hloc : LocalAlgebra k F := LocalAlg.localAlgebra_of_localModelHyp
    (LocalAlg.localModelHyp_of_incBound (UPT.incBound_of_upt hupt))
  have hmix : MixBound k := UPT.mixBound_of_upt hupt
  have hTP : T ≤ P := fun t ht => by simpa using Submodule.mul_mem_mul h1 ht
  have h1P : (1 : F) ∈ P := hTP h1
  have hT0 : T ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1))
  have hP0 : P ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1P))
  -- `x` is not a constant
  have hx0 : x ∉ Set.range (algebraMap k F) := by
    rintro ⟨c, rfl⟩
    have hc : addMulLeft P (algebraMap k F c) = P := by
      refine le_antisymm (sup_le le_rfl ?_) le_sup_left
      rintro _ ⟨w, hw, rfl⟩
      rw [LinearMap.mulLeft_apply, ← Algebra.smul_def]
      exact P.smul_mem c hw
    have hcd := finrank_mul_ge_of_symmetric hsym hT0 hP0
    rw [h3, hc, hT] at hcd
    rcases min_cases N (R + 1 + l - 1) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] at hcd <;> omega
  have hxne : x ≠ 0 := fun h => hx0 ⟨0, by rw [h, map_zero]⟩
  have hgen := adjoin_simple_eq_top hsym hx0
  have hSP : T * P = addMulLeft P x := h3
  have hxTP : ∀ t ∈ T, x * t ∈ P := fun t ht => Submodule.mul_mem_mul hxT ht
  have hF4 := finrank_addMulLeft_add_le hxne hTP hxTP
  rw [hT, ← powSpan_one_eq] at hF4
  have hF5 : l ≤ finrank k (powSpan P x 1) := Submodule.finrank_mono (le_powSpan P x 1)
  have hF6a : finrank k (powSpan P x 1) ≤ finrank k (powSpan P x 2) :=
    Submodule.finrank_mono (powSpan_mono P x (by norm_num))
  have hF6b : finrank k (powSpan P x 2) ≤ N := Submodule.finrank_le _
  have hU10 : addMulLeft P x ≠ ⊥ := by
    intro h
    have h1U : (1 : F) ∈ addMulLeft P x := (le_sup_left : P ≤ addMulLeft P x) h1P
    rw [h] at h1U
    exact one_ne_zero ((Submodule.mem_bot k).mp h1U)
  have hcd := finrank_mul_ge_of_symmetric hsym hT0 hU10
  rw [← powSpan_one_eq] at hcd
  have hF7 : finrank k (powSpan P x 2) < N →
      finrank k T + finrank k (powSpan P x 1) - 1 ≤ finrank k (powSpan P x 2) := by
    intro hlt
    have hle := Submodule.finrank_mono (mul_addMulLeft_le hSP)
    rw [← powSpan_one_eq] at hle
    rcases min_cases N (finrank k T + finrank k (powSpan P x 1) - 1) with ⟨h4, _⟩ | ⟨h4, _⟩
    · rw [h4] at hcd; omega
    · rw [h4] at hcd; omega
  rw [hT] at hF7
  have hxN : ∀ g : k[X], g ≠ 0 → g.natDegree < N → aeval x g ≠ 0 := by
    intro g hg hdeg hev
    have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have h2 := Polynomial.natDegree_le_of_dvd (minpoly.dvd k x hev) hg
    have h3' : (minpoly k x).natDegree = N := by
      rw [← IntermediateField.adjoin.finrank hint, hgen, IntermediateField.finrank_top']
    omega
  -- Lemma `pc:second` with `S = T`
  let b : Basis (Fin l) k P := Module.finBasisOfFinrankEq k P rfl
  have hSPmem : ∀ s ∈ T, ∀ p ∈ P, s * p ∈ powSpan P x 1 := by
    intro s hs p hp
    rw [powSpan_one_eq, ← hSP]; exact Submodule.mul_mem_mul hs hp
  have hd2 : 2 * (l - (finrank k (powSpan P x 2) - finrank k (powSpan P x 1))) < N := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h; omega
    · omega
  obtain ⟨S', hS'S, h1S', hxS', A, V, hVev, hsat, hA1, hAx, hAdeg, hAev, hAV, hAcomm, hD1, hD2,
    hR1⟩ := pc_second x N (by omega) hxN b T h1 hxT hSPmem hd2
  have hs : finrank k S' ≤ finrank k T := Submodule.finrank_mono hS'S
  rw [hT] at hs hD1
  -- the numerics `(cheap)`
  have hcheap1 : finrank k[X] ((Fin l → k[X]) ⧸ V) + 2 < 2 * finrank k S' := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h; omega
    · omega
  have hcheap2 : 2 * finrank k S' ≤ N := by omega
  have hls : l < finrank k S' + (R + min (finrank k S') R - 1) := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h
      rcases min_cases (finrank k S') R with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] <;> omega
    · rcases min_cases (finrank k S') R with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] <;> omega
  have hlN : 2 * (l - finrank k S') < N := by
    rcases hF6b.lt_or_eq with h | h
    · have := hF7 h; omega
    · omega
  -- the local algebra
  let A' : S' →ₗ[k] Module.End k[X] (Fin l → k[X]) := A.comp (Submodule.inclusion hS'S)
  have hP' : ∀ y ∈ S', ∀ t ∈ T, y * t ∈ P := fun y hy t ht =>
    Submodule.mul_mem_mul (hS'S hy) ht
  have hlift := hloc x S' T P l b A' V h1S' hxS' hsym hgen hS'S hP' hVev hsat
    (fun m => hA1 m) (fun m => hAx m) (fun y m => hAev _ m)
    (fun y m hm => hAV (Submodule.inclusion hS'S y) y.property m hm)
    (fun y y' m => hAcomm (Submodule.inclusion hS'S y) (Submodule.inclusion hS'S y')
      y.property y'.property m)
    hR1 (fun y p => hAdeg _ p) hcheap1 hcheap2
  -- recovering the coordinates
  exact recover hmix hlift h1S' hS'S hP' hT hT2.le (by omega) hls hlN

/-- **Lemma `cubicgen`** (`eh_large_ranges.tex`, §4): `V ∋ 1`, `dim V = R + 1`,
`dim V² = 2R + 1 + η`, `3η < R`, `R ≥ 4`, a pencil `a, b ∈ V` with `V³ = span{a, b} V²`, and
`2d > 7(R + η) + 2`. Then the points lie on a curve of degree at most `R + η`. -/
theorem cubicgen [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm)
    (V : Submodule k F) (h1 : (1 : F) ∈ V) {R η : ℕ} (hR4 : 4 ≤ R)
    (hV : finrank k V = R + 1) (hV2 : finrank k (V * V) = 2 * R + 1 + η)
    (hRη : 3 * η < R) (hd : 7 * (R + η) + 2 < 2 * finrank k F)
    {a b : F} (ha : a ∈ V) (hb : b ∈ V)
    (h3 : V * (V * V) = Submodule.span k {a, b} * (V * V)) :
    CurveThrough V h1 (R + η) := by
  have h11 : (1 : F) ∈ V * V := by simpa using Submodule.mul_mem_mul h1 h1
  have hV0 : V ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1))
  have hV20 : V * V ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h11))
  have hcd3 := finrank_mul_ge_of_symmetric hsym hV0 hV20
  -- `a ≠ 0`
  have ha0 : a ≠ 0 := by
    intro ha0
    have hle : Submodule.span k {a, b} * (V * V) ≤ (V * V).map (LinearMap.mulLeft k b) := by
      rw [ha0, Submodule.span_insert_zero]; exact PtsB.span_singleton_mul_le b (V * V)
    have := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
    rw [← h3, hV2] at this
    rw [hV, hV2] at hcd3
    rcases min_cases (finrank k F) (R + 1 + (2 * R + 1 + η) - 1) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      rw [h4] at hcd3 <;> omega
  -- rescale by `a⁻¹`
  set c := a⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ha0
  set T := V.map (LinearMap.mulLeft k c) with hTdef
  have h1T : (1 : F) ∈ T := ⟨a, ha, by simp [hc, ha0]⟩
  have hxT : c * b ∈ T := ⟨b, hb, rfl⟩
  have hTs : T = Submodule.span k {c} * V := (span_singleton_mul_eq_map c V).symm
  have hdT : finrank k T = R + 1 := by rw [PtsBFull.finrank_map_mulLeft hc0]; exact hV
  have hdT2 : finrank k (T * T) = 2 * R + 1 + η := by
    rw [PtsBFull.map_mulLeft_mul, PtsBFull.finrank_map_mulLeft (mul_ne_zero hc0 hc0)]; exact hV2
  have h3T : T * (T * T) = addMulLeft (T * T) (c * b) := by
    rw [← span_one_pair_mul]
    have e1 : (1 : F) = c * a := by rw [hc, inv_mul_cancel₀ ha0]
    rw [e1, ← span_singleton_mul_pair, hTs]
    calc Submodule.span k {c} * V * (Submodule.span k {c} * V * (Submodule.span k {c} * V))
        = Submodule.span k {c} * Submodule.span k {c} * Submodule.span k {c} *
            (V * (V * V)) := by ac_rfl
      _ = Submodule.span k {c} * Submodule.span k {c} * Submodule.span k {c} *
            (Submodule.span k {a, b} * (V * V)) := by rw [h3]
      _ = Submodule.span k {c} * Submodule.span k {a, b} *
            (Submodule.span k {c} * V * (Submodule.span k {c} * V)) := by ac_rfl
  have hcur := cubicgen_core hsym hupt T h1T hR4 hdT hdT2 hRη hd hxT h3T
  exact PtsBFull.curveThrough_of_map_mulLeft h1 ha ha0 h1T hcur

/-- **Case 1 of the quadratic inverse theorem** (`eh_large_ranges.tex`, §4, `ss:flag`): if
`W³ = span{a, b} W²`, the Veronese coordinates `W²` satisfy the hypotheses of `cubicgen` with
`R = 2r + γ`, `η ≤ γ`, and the curve descends to one of degree `≤ r + γ` for `W`. -/
theorem inverse_veronese [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hupt : UPT.UniformPositionThm)
    (W : Submodule k F) (h1 : (1 : F) ∈ W) {r γ : ℕ} (hr : 2 ≤ r)
    (hW : finrank k W = r + 1) (hW2 : finrank k (W * W) = 2 * r + 1 + γ)
    (hγ : γ + 2 ≤ r) (hd : 7 * (r + γ) + 2 ≤ finrank k F)
    {a b : F} (ha : a ∈ W) (hb : b ∈ W)
    (h3 : W * (W * W) = Submodule.span k {a, b} * (W * W)) :
    CurveThrough W h1 (r + γ) := by
  have h11 : (1 : F) ∈ W * W := by simpa using Submodule.mul_mem_mul h1 h1
  have hW0 : W ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h1))
  have hW20 : W * W ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot k).mp (h ▸ h11))
  have hcd3 := finrank_mul_ge_of_symmetric hsym hW0 hW20
  have hcd4 := finrank_mul_ge_of_symmetric hsym hW20 hW20
  have hab : a * b ≠ 0 := by
    intro hab0
    have := PtsB.finrank_pair_mul_le_of_mul_eq_zero hab0 (W * W)
    rw [← h3] at this
    rw [hW, hW2] at hcd3
    rcases min_cases (finrank k F) (r + 1 + (2 * r + 1 + γ) - 1) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      rw [h4] at hcd3 <;> omega
  have hinc3 := PtsB.finrank_pair_mul_add_le hab (X := W * W) (Y := W)
    (fun y hy => Submodule.mul_mem_mul ha hy) (fun y hy => Submodule.mul_mem_mul hb hy)
  rw [← h3, hW] at hinc3
  have h4 : W * W * (W * W) = Submodule.span k {a, b} * (W * (W * W)) :=
    calc W * W * (W * W) = W * (Submodule.span k {a, b} * (W * W)) := by rw [mul_assoc, h3]
      _ = Submodule.span k {a, b} * (W * (W * W)) := mul_left_comm _ _ _
  have hinc4 := PtsB.finrank_pair_mul_add_le hab (X := W * (W * W)) (Y := W * W)
    (fun y hy => Submodule.mul_mem_mul ha hy) (fun y hy => Submodule.mul_mem_mul hb hy)
  rw [← h4] at hinc4
  -- the pencil `a², b²` generates the cubics of the Veronese coordinates
  set PI := Submodule.span k {a, b} with hPI
  have hW4 : W * W * (W * W) = PI * PI * (W * W) := by
    rw [h4, h3]; ac_rfl
  have hW6 : W * W * (W * W * (W * W)) = Submodule.span k {a * a, b * b} * (W * W * (W * W)) := by
    apply le_antisymm
    · calc W * W * (W * W * (W * W)) = PI * PI * (PI * PI) * (W * W) := by
            rw [hW4, show W * W * (PI * PI * (W * W)) = PI * PI * (W * W * (W * W)) by ac_rfl, hW4]
            ac_rfl
        _ ≤ Submodule.span k {a * a, b * b} * (PI * PI) * (W * W) :=
            mul_le_mul' (pair_pow_four_le a b) le_rfl
        _ = Submodule.span k {a * a, b * b} * (W * W * (W * W)) := by rw [hW4]; ac_rfl
    · refine mul_le_mul' ?_ le_rfl
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Submodule.mul_mem_mul ha ha, Submodule.mul_mem_mul hb hb⟩
  -- `cubicgen` for `W²`
  set h4n := finrank k ↥(W * W * (W * W)) with hh4n
  have hA := cubicgen hsym hupt (W * W) h11 (R := 2 * r + γ)
    (η := h4n - 1 - 2 * (2 * r + γ)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Submodule.mul_mem_mul ha ha) (Submodule.mul_mem_mul hb hb) hW6
  have hhalf := PtsB.curveThrough_half h1 h11 hA (by omega)
  exact PtsB.curveThrough_mono hhalf (by omega)

end Castelnuovo.Inverse
