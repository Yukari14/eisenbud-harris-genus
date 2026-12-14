import Castelnuovo.PcRestrict
import Castelnuovo.PcSat

/-!
# Lemma `pc:second`

Source: `linear_ranges.tex`, Section 2, Lemma `pc:second` and its proof.

Setting: `F/k` a finite field extension, `x ∈ F` such that no nonzero polynomial of degree `< N`
vanishes at `x` (this is `k(x) = F`, `[F:k] = N`), `N > 1`; `1, x ∈ S`, and `S P ⊆ P + xP`
(the output of Lemma `pc:first`). With `U_i = P + xP + ⋯ + xⁱP`, `l = dim P`,
`d₀ = dim U₁ - l`, `d₁ = dim U₂ - dim U₁`, and `2 (l - d₁) < N`.

Conclusion: a subspace `S' ≤ S` containing `1, x`, operators `A_s` on `M = k[z]^l` (`M` is
`k[z] ⊗ P` through a basis of `P`), and a saturated `k[z]`-submodule `V` killed by the
evaluation, such that on the free module `M/V`:
`A_1 = I`, `A_x = z I`, `A_s P ⊆ P + zP`, `ev (A_s w) = s · ev w`, the `A_s` (`s ∈ S'`)
preserve `V` and commute modulo `V`, and the rank `D` of `M/V` satisfies
`d₁ + codim_S S' ≤ D ≤ d₀`.
-/

namespace Castelnuovo

open Polynomial Module Submodule

noncomputable section

variable {k : Type*} [Field k] {l : ℕ}

/-! ### Maximal independent families -/

theorem exists_maxIndep (H : Set (Fin l → k[X])) :
    ∃ u, ∃ h : Fin u → (Fin l → k[X]), (∀ i, h i ∈ H) ∧ LinearIndependent k[X] h ∧
      ∀ n (v : Fin n → (Fin l → k[X])), (∀ i, v i ∈ H) → LinearIndependent k[X] v → n ≤ u := by
  classical
  let Pn : ℕ → Prop := fun n =>
    ∃ v : Fin n → (Fin l → k[X]), (∀ i, v i ∈ H) ∧ LinearIndependent k[X] v
  have hP0 : Pn 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  obtain ⟨h, hH, hh⟩ := Nat.findGreatest_spec (P := Pn) (Nat.zero_le l) hP0
  exact ⟨_, h, hH, hh, fun n v hv hli =>
    Nat.le_findGreatest (card_le_of_linIndep hli) ⟨v, hv, hli⟩⟩

theorem mem_sat_of_not_linIndep {u : ℕ} (h : Fin u → (Fin l → k[X]))
    (hh : LinearIndependent k[X] h) (w : Fin l → k[X])
    (hw : ¬ LinearIndependent k[X] (Fin.snoc (α := fun _ => Fin l → k[X]) h w)) :
    w ∈ sat (span k[X] (Set.range h)) := by
  obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hw
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  by_cases hl : g (Fin.last u) = 0
  · exfalso
    rw [hl, zero_smul, add_zero] at hsum
    have h0 := (Fintype.linearIndependent_iff.1 hh) _ hsum
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hi (h0 j)
    · exact hi hl
  · refine ⟨g (Fin.last u), hl, ?_⟩
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact neg_mem (sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j)))

/-! ### Unit vectors -/

theorem eq_sum_single (m : Fin l → k[X]) : m = ∑ i, m i • Pi.single i (1 : k[X]) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem single_eq_iota {F : Type*} [Field F] [Algebra k F] {P : Submodule k F}
    (b : Basis (Fin l) k P) (i : Fin l) : iota b (b i) = Pi.single i (1 : k[X]) := by
  classical
  funext j
  rw [iota_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem iota_eq_sum {F : Type*} [Field F] [Algebra k F] {P : Submodule k F}
    (b : Basis (Fin l) k P) (p : P) : iota b p = ∑ i, b.repr p i • Pi.single i (1 : k[X]) := by
  conv_lhs => rw [← b.sum_repr p]
  simp only [map_sum, map_smul, single_eq_iota]

/-- A `k[z]`-linear endomorphism of `M` is determined by the images of the unit vectors. -/
theorem endo_apply (A : Module.End k[X] (Fin l → k[X])) (m : Fin l → k[X]) :
    A m = ∑ i, m i • A (Pi.single i 1) := by
  conv_lhs => rw [eq_sum_single m]
  simp only [map_sum, map_smul]

section Second

variable {F : Type*} [Field F] [Algebra k F]

/-- `P + xP + ⋯ + xⁿP`. -/
def powSpan (P : Submodule k F) (x : F) (n : ℕ) : Submodule k F :=
  span k {y | ∃ j ≤ n, ∃ p ∈ P, y = x ^ j * p}

theorem powSpan_mono (P : Submodule k F) (x : F) {n n' : ℕ} (h : n ≤ n') :
    powSpan P x n ≤ powSpan P x n' :=
  span_mono fun _ ⟨j, hj, p, hp, e⟩ => ⟨j, hj.trans h, p, hp, e⟩

theorem le_powSpan (P : Submodule k F) (x : F) (n : ℕ) : P ≤ powSpan P x n :=
  fun p hp => subset_span ⟨0, Nat.zero_le _, p, hp, by simp⟩

theorem Upow_eq (x : F) {P : Submodule k F} (b : Basis (Fin l) k P) (n : ℕ) :
    Upow x b n = powSpan P x n := by
  apply le_antisymm
  · rintro y ⟨m, hm, rfl⟩
    rw [ev_apply]
    refine sum_mem fun i _ => ?_
    have hmi := mem_Mdeg.1 hm i
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hmi), Finset.sum_mul]
    refine sum_mem fun j hj => ?_
    rw [smul_mul_assoc]
    exact smul_mem _ _ (subset_span ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), b i,
      (b i).2, rfl⟩)
  · rw [powSpan, span_le]
    rintro y ⟨j, hj, p, hp, rfl⟩
    refine ⟨(X ^ j : k[X]) • iota b ⟨p, hp⟩, mem_Mdeg.2 fun i => ?_, ?_⟩
    · simp only [Pi.smul_apply, iota_apply, smul_eq_mul]
      calc ((X : k[X]) ^ j * C _).natDegree ≤ (X ^ j : k[X]).natDegree + (C _).natDegree :=
            natDegree_mul_le
        _ ≤ j + 0 := add_le_add (natDegree_X_pow_le j) (natDegree_C _).le
        _ ≤ n := by omega
    · show ev x b ((X ^ j : k[X]) • iota b ⟨p, hp⟩) = x ^ j * p
      rw [ev_smul, ev_iota, map_pow, aeval_X]

/-- A functional taking the value `1` at `a` and `0` at `c`. -/
theorem exists_functional {V : Type*} [AddCommGroup V] [Module k V] {a c : V}
    (h : a ∉ span k {c}) : ∃ f : V →ₗ[k] k, f a = 1 ∧ f c = 0 := by
  obtain ⟨f, hfa, hfc⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨(f a)⁻¹ • f, by simp [hfa], ?_⟩
  have : f c ∈ (span k {c}).map f := mem_map_of_mem (mem_span_singleton_self c)
  rw [hfc, mem_bot] at this
  simp [this]

/-- **The lifts** `w ↦ s w` from `P` to `M_1`, linear in `s`, with `A_1 = I`, `A_x = z`. -/
theorem exists_lift (x : F) {P : Submodule k F} (b : Basis (Fin l) k P) (S : Submodule k F)
    (h1 : (1 : F) ∈ S) (hxS : x ∈ S) (hx1 : ∀ c : k, x ≠ algebraMap k F c)
    (hSP : ∀ s ∈ S, ∀ p ∈ P, s * p ∈ powSpan P x 1) :
    ∃ L : S →ₗ[k] P →ₗ[k] (Fin l → k[X]),
      (∀ s p, L s p ∈ Mdeg l 1) ∧ (∀ s p, ev x b (L s p) = s * p) ∧
      (∀ p, L ⟨1, h1⟩ p = iota b p) ∧ (∀ p, L ⟨x, hxS⟩ p = (X : k[X]) • iota b p) := by
  -- a right inverse of the evaluation `M_1 → U_1`
  let E1 : Mdeg l 1 →ₗ[k] Upow x b 1 :=
    LinearMap.codRestrict (Upow x b 1) ((ev x b).domRestrict (Mdeg l 1))
      (fun m => ⟨m, m.2, rfl⟩)
  have hE1 : LinearMap.range E1 = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, m, hm, rfl⟩ -
    exact ⟨⟨m, hm⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := E1.exists_rightInverse_of_surjective hE1
  have hσev : ∀ y, ev x b (σ y : Fin l → k[X]) = y := fun y =>
    congr_arg Subtype.val (LinearMap.congr_fun hσ y)
  have hmem : ∀ s : S, ∀ p : P, (s : F) * p ∈ Upow x b 1 := fun s p => by
    rw [Upow_eq]; exact hSP s s.2 p p.2
  let μ : S →ₗ[k] P →ₗ[k] Upow x b 1 :=
    LinearMap.mk₂ k (fun s p => ⟨(s : F) * p, hmem s p⟩)
      (fun a b' p => Subtype.ext (by simp [add_mul]))
      (fun c a p => Subtype.ext (by simp [smul_mul_assoc]))
      (fun s a b' => Subtype.ext (by simp [mul_add]))
      (fun c s a => Subtype.ext (by simp [mul_smul_comm]))
  let L0 : S →ₗ[k] P →ₗ[k] (Fin l → k[X]) := μ.compr₂ ((Mdeg l 1).subtype ∘ₗ σ)
  have hL0mem : ∀ s p, L0 s p ∈ Mdeg l 1 := fun s p => (σ (μ s p)).2
  have hL0ev : ∀ s p, ev x b (L0 s p) = s * p := fun s p => hσev (μ s p)
  -- correct on `1` and `x`
  set one : S := ⟨1, h1⟩
  set xx : S := ⟨x, hxS⟩
  have hone : one ∉ span k {xx} := by
    intro hm
    obtain ⟨c, hc⟩ := mem_span_singleton.1 hm
    have hc' : c • x = 1 := congr_arg Subtype.val hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc'
    apply hx1 c⁻¹
    rw [Algebra.algebraMap_eq_smul_one, ← hc', smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hxx : xx ∉ span k {one} := by
    intro hm
    obtain ⟨c, hc⟩ := mem_span_singleton.1 hm
    have hc' : c • (1 : F) = x := congr_arg Subtype.val hc
    exact hx1 c (by rw [← hc', Algebra.algebraMap_eq_smul_one])
  have hone_def : ((one : S) : F) = 1 := rfl
  have hxx_def : ((xx : S) : F) = x := rfl
  obtain ⟨α, hα1, hαx⟩ := exists_functional hone
  obtain ⟨β, hβx, hβ1⟩ := exists_functional hxx
  let L : S →ₗ[k] P →ₗ[k] (Fin l → k[X]) :=
    L0 + α.smulRight (iota b - L0 one) + β.smulRight (zL ∘ₗ iota b - L0 xx)
  have hL : ∀ s p, L s p = L0 s p + α s • (iota b p - L0 one p) +
      β s • ((X : k[X]) • iota b p - L0 xx p) := fun s p => rfl
  refine ⟨L, fun s p => ?_, fun s p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hL]
    refine add_mem (add_mem (hL0mem s p) (smul_mem _ _ (sub_mem ?_ (hL0mem _ _))))
      (smul_mem _ _ (sub_mem (X_smul_mem_Mdeg (iota_mem_Mdeg_zero b p)) (hL0mem _ _)))
    exact Mdeg_mono (Nat.zero_le 1) (iota_mem_Mdeg_zero b p)
  · rw [hL, map_add, map_add, map_smul, map_smul, map_sub, map_sub, hL0ev, hL0ev, hL0ev,
      ev_smul, ev_iota, aeval_X, hone_def, hxx_def]
    simp
  · rw [hL, hα1, hβ1]; simp
  · rw [hL, hαx, hβx]; simp

/-- The `k[z]`-linear extension of a lift. -/
def opOf {P : Submodule k F} (b : Basis (Fin l) k P) {S : Submodule k F}
    (L : S →ₗ[k] P →ₗ[k] (Fin l → k[X])) : S →ₗ[k] Module.End k[X] (Fin l → k[X]) :=
  ((Pi.basisFun k[X] (Fin l)).constr k).toLinearMap ∘ₗ LinearMap.pi fun i => L.flip (b i)

theorem opOf_single {P : Submodule k F} (b : Basis (Fin l) k P) {S : Submodule k F}
    (L : S →ₗ[k] P →ₗ[k] (Fin l → k[X])) (s : S) (i : Fin l) :
    opOf b L s (Pi.single i 1) = L s (b i) := by
  have := (Pi.basisFun k[X] (Fin l)).constr_basis k (fun j => L s (b j)) i
  rw [Pi.basisFun_apply] at this
  exact this

theorem opOf_apply {P : Submodule k F} (b : Basis (Fin l) k P) {S : Submodule k F}
    (L : S →ₗ[k] P →ₗ[k] (Fin l → k[X])) (s : S) (m : Fin l → k[X]) :
    opOf b L s m = ∑ i, m i • L s (b i) := by
  rw [endo_apply]
  simp only [opOf_single]

theorem opOf_iota {P : Submodule k F} (b : Basis (Fin l) k P) {S : Submodule k F}
    (L : S →ₗ[k] P →ₗ[k] (Fin l → k[X])) (s : S) (p : P) :
    opOf b L s (iota b p) = L s p := by
  rw [iota_eq_sum, map_sum]
  simp only [LinearMap.map_smul_of_tower, opOf_single]
  conv_rhs => rw [← b.sum_repr p]
  simp only [map_sum, map_smul]

set_option maxHeartbeats 4000000 in
/-- **Lemma `pc:second`.** -/
theorem pc_second [FiniteDimensional k F] (x : F) (N : ℕ) (hN : 1 < N)
    (hxN : ∀ g : k[X], g ≠ 0 → g.natDegree < N → aeval x g ≠ 0)
    {P : Submodule k F} (b : Basis (Fin l) k P) (S : Submodule k F)
    (h1 : (1 : F) ∈ S) (hxS : x ∈ S)
    (hSP : ∀ s ∈ S, ∀ p ∈ P, s * p ∈ powSpan P x 1)
    (hd : 2 * (l - (finrank k (powSpan P x 2) - finrank k (powSpan P x 1))) < N) :
    ∃ S' : Submodule k F, S' ≤ S ∧ (1 : F) ∈ S' ∧ x ∈ S' ∧
    ∃ A : S →ₗ[k] Module.End k[X] (Fin l → k[X]),
    ∃ V : Submodule k[X] (Fin l → k[X]),
      (∀ m ∈ V, ev x b m = 0) ∧
      (∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V) ∧
      (∀ m, A ⟨1, h1⟩ m = m) ∧ (∀ m, A ⟨x, hxS⟩ m = (X : k[X]) • m) ∧
      (∀ s : S, ∀ p : P, A s (iota b p) ∈ Mdeg l 1) ∧
      (∀ s : S, ∀ m, ev x b (A s m) = s * ev x b m) ∧
      (∀ s : S, (s : F) ∈ S' → ∀ m ∈ V, A s m ∈ V) ∧
      (∀ s t : S, (s : F) ∈ S' → (t : F) ∈ S' → ∀ m, A s (A t m) - A t (A s m) ∈ V) ∧
      finrank k (powSpan P x 2) - finrank k (powSpan P x 1) + (finrank k S - finrank k S') ≤
        finrank k[X] ((Fin l → k[X]) ⧸ V) ∧
      finrank k[X] ((Fin l → k[X]) ⧸ V) ≤ finrank k (powSpan P x 1) - l ∧
      (∀ m ∈ Mdeg l 1, ev x b m = 0 → m ∈ V) := by
  classical
  -- `x` is not a constant
  have hx1 : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    refine hxN (X - C c) (X_sub_C_ne_zero c) (by rw [natDegree_X_sub_C]; exact hN) ?_
    simp [hc]
  obtain ⟨L, hLmem, hLev, hL1, hLx⟩ := exists_lift x b S h1 hxS hx1 hSP
  set A := opOf b L
  set one : S := ⟨1, h1⟩
  set xx : S := ⟨x, hxS⟩
  -- basic properties of the operators
  have hAiota : ∀ s p, A s (iota b p) = L s p := opOf_iota b L
  have hAone : ∀ m, A one m = m := by
    intro m
    rw [opOf_apply]
    conv_rhs => rw [eq_sum_single m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL1, single_eq_iota]
  have hAx : ∀ m, A xx m = (X : k[X]) • m := by
    intro m
    rw [opOf_apply]
    conv_rhs => rw [eq_sum_single m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hLx, single_eq_iota, smul_comm]
  have hAev : ∀ s m, ev x b (A s m) = s * ev x b m := by
    intro s m
    rw [opOf_apply, map_sum, ev_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_smul, hLev, mul_left_comm]
  have hAdeg : ∀ s n m, m ∈ Mdeg l n → A s m ∈ Mdeg l (n + 1) := by
    intro s n m hm
    rw [opOf_apply]
    refine mem_Mdeg.2 fun j => ?_
    rw [Finset.sum_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    calc _ ≤ _ := natDegree_mul_le
      _ ≤ n + 1 := add_le_add (mem_Mdeg.1 hm i) (mem_Mdeg.1 (hLmem s (b i)) j)
  have hAz : ∀ s m, A s ((X : k[X]) • m) = (X : k[X]) • A s m := fun s m => map_smul _ _ _
  -- the operators as `k`-linear maps, for the restriction lemma
  let A2 : S →ₗ[k] Module.End k (Fin l → k[X]) :=
    { toFun := fun s => (A s).restrictScalars k
      map_add' := fun s t => LinearMap.ext fun m => by simp
      map_smul' := fun c s => LinearMap.ext fun m => by simp }
  have hA2 : ∀ s m, A2 s m = A s m := fun s m => rfl
  set P0 : Submodule k (Fin l → k[X]) := LinearMap.range (iota b)
  set R1 := Rel x b 1
  have hM1 : Mdeg l 1 ≤ P0 ⊔ P0.map zL := Mdeg_one_le b
  have hR1 : R1 ≤ P0 ⊔ P0.map zL := inf_le_left.trans hM1
  have hAP : ∀ s, ∀ p ∈ P0, A2 s p ∈ P0 ⊔ P0.map zL := by
    rintro s p ⟨q, rfl⟩
    rw [hA2, hAiota]; exact hM1 (hLmem s q)
  -- all relation spaces lie in `R₂`
  have hrel2 : ∀ B : Submodule k S, relSpace zL A2 P0 R1 B ≤ Rel x b 2 := by
    intro B
    have hRel : ∀ m, m ∈ Mdeg l 2 → ev x b m = 0 → m ∈ Rel x b 2 := fun m h1 h2 => ⟨h1, h2⟩
    refine sup_le (sup_le (sup_le ?_ ?_) (span_le.2 ?_)) (span_le.2 ?_)
    · intro r hr
      exact hRel r (Mdeg_mono (by norm_num) hr.1) hr.2
    · rintro m ⟨r, hr, rfl⟩
      refine hRel _ (X_smul_mem_Mdeg hr.1) ?_
      rw [zL_apply, ev_smul]
      have : ev x b r = 0 := hr.2
      rw [this, mul_zero]
    · rintro m ⟨s, -, r, hr, rfl⟩
      refine hRel _ (hAdeg s 1 r hr.1) ?_
      rw [hA2, hAev]
      have : ev x b r = 0 := hr.2
      rw [this, mul_zero]
    · rintro m ⟨s, -, t, -, p, ⟨q, rfl⟩, rfl⟩
      simp only [hA2, hAiota]
      refine hRel _ (sub_mem (hAdeg s 1 _ (hLmem t q)) (hAdeg t 1 _ (hLmem s q))) ?_
      rw [map_sub, hAev, hAev, hLev, hLev, mul_left_comm, sub_self]
  have : FiniteDimensional k (Rel x b 2) := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional k (relSpace zL A2 P0 R1 ⊤) :=
    Submodule.finiteDimensional_of_le (hrel2 ⊤)
  -- the second restriction
  obtain ⟨S0, h1S0, hxS0, hcl, hdim⟩ := pc_restrict zL A2 P0 R1 (fun s m => hAz s m) one xx
    (fun m => hAone m) (fun m => hAx m) hAP hR1
  set H := relSpace zL A2 P0 R1 S0 with hHdef
  have : FiniteDimensional k H := Submodule.finiteDimensional_of_le (hrel2 S0)
  have hHR2 : H ≤ Rel x b 2 := hrel2 S0
  -- the `k[z]`-span of `H`
  set J := span k[X] (H : Set (Fin l → k[X]))
  have hJev : ∀ m ∈ J, ev x b m = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem y hy => exact (hHR2 hy).2
    | zero => simp
    | add a c _ _ ha hc => rw [map_add, ha, hc, add_zero]
    | smul g a _ ha => rw [ev_smul, ha, mul_zero]
  have hAJ : ∀ s : S, s ∈ S0 → ∀ m ∈ J, A s m ∈ J := by
    intro s hs m hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, c, ⟨c', hc', rfl⟩, he⟩ := mem_sup.1 (hcl s hs y hy)
      rw [← hA2, ← he, zL_apply]
      exact add_mem (subset_span ha) (smul_mem _ _ (subset_span hc'))
    | zero => simp
    | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
    | smul g a _ ha => rw [map_smul]; exact smul_mem _ _ ha
  -- a maximal independent family in `H`
  obtain ⟨u, h, hH, hh, hmax⟩ := exists_maxIndep (H : Set (Fin l → k[X]))
  set V := sat (span k[X] (Set.range h))
  have hspanJ : span k[X] (Set.range h) ≤ J := span_le.2 (by rintro _ ⟨i, rfl⟩; exact subset_span (hH i))
  have hHV : ∀ w ∈ H, w ∈ V := by
    intro w hw
    refine mem_sat_of_not_linIndep h hh w fun hli => ?_
    have := hmax (u + 1) _ (fun i => ?_) hli
    · omega
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hH j
      · simpa using hw
  have hJV : J ≤ V := span_le.2 hHV
  -- ranks: `dim R₁ ≤ u`
  have : FiniteDimensional k R1 := Submodule.finiteDimensional_of_le inf_le_left
  set r1 := finrank k R1
  have hr1u : r1 ≤ u := by
    let bR := Module.finBasis k R1
    let v : Fin r1 → (Fin l → k[X]) := fun i => (bR i : Fin l → k[X])
    have hv1 : ∀ i, v i ∈ Mdeg l 1 := fun i => (bR i).2.1
    have hinj : LinearMap.ker ((topCoeff 1).domRestrict R1) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      rintro ⟨m, hm⟩ h0
      apply Subtype.ext
      refine Rel_inf_Mdeg_zero x b hm (mem_Mdeg.2 fun i => ?_)
      have hc : (m i).coeff 1 = 0 := congr_fun h0 i
      refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        exact hc
      · exact coeff_eq_zero_of_natDegree_lt ((mem_Mdeg.1 hm.1 i).trans_lt h2)
    have htop : LinearIndependent k (fun i => fun j => (v i j).coeff 1) := by
      have h2 := bR.linearIndependent.map' _ hinj
      have e : (⇑((topCoeff 1).domRestrict R1) ∘ ⇑bR) = fun i => fun j => (v i j).coeff 1 := rfl
      rwa [e] at h2
    exact hmax r1 v (fun i => R1_le_relSpace S0 (bR i).2) (linIndep_of_top 1 v hv1 htop)
  -- ranks: `u ≤ dim H - dim R₁`
  set Q := R1 ⊔ R1.map zL
  have hzinj : Function.Injective (zL : (Fin l → k[X]) →ₗ[k] (Fin l → k[X])) := by
    intro a c hac
    funext i
    have := congr_fun hac i
    simp only [zL_apply, Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ X_ne_zero this
  have hdisj : R1 ⊓ R1.map zL = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy, r, hr, rfl⟩
    rw [mem_bot]
    have hr0 : r ∈ Mdeg l 0 := by
      refine mem_Mdeg.2 fun i => ?_
      have hyi := mem_Mdeg.1 hy.1 i
      simp only [zL_apply, Pi.smul_apply, smul_eq_mul] at hyi
      by_cases hri : r i = 0
      · simp [hri]
      · rw [natDegree_X_mul hri] at hyi; omega
    rw [Rel_inf_Mdeg_zero x b hr hr0, map_zero]
  have hQ : finrank k Q = 2 * r1 := by
    have h : finrank k Q + finrank k ↥(R1 ⊓ R1.map zL) = r1 + finrank k (R1.map zL) :=
      Submodule.finrank_sup_add_finrank_inf_eq _ _
    rw [hdisj, finrank_bot, add_zero] at h
    have hz : finrank k (R1.map zL) = r1 :=
      (Submodule.equivMapOfInjective _ hzinj R1).finrank_eq.symm
    omega
  have hQH : Q ≤ H := sup_le (R1_le_relSpace S0) (fun y ⟨r, hr, e⟩ => e ▸ z_mem_relSpace S0 hr)
  obtain ⟨W0, hW0⟩ := (Q.comap H.subtype).exists_isCompl
  set W := W0.map H.subtype
  have hW : finrank k Q + finrank k W = finrank k H := by
    have h := Submodule.finrank_add_eq_of_isCompl hW0
    rw [(Submodule.comapSubtypeEquivOfLe hQH).finrank_eq, ] at h
    rwa [show finrank k W = finrank k W0 from Submodule.finrank_map_subtype_eq _ _]
  set w := finrank k W
  let bR := Module.finBasis k R1
  let bW := Module.finBasis k W
  let G : Fin r1 ⊕ Fin w → (Fin l → k[X]) :=
    Sum.elim (fun i => (bR i : Fin l → k[X])) (fun j => (bW j : Fin l → k[X]))
  have hRG : (R1 : Set (Fin l → k[X])) ⊆ span k[X] (Set.range G) := by
    intro y hy
    have : (⟨y, hy⟩ : R1) ∈ span k (Set.range bR) := by rw [bR.span_eq]; trivial
    have h2 : y ∈ span k (Set.range fun i => (bR i : Fin l → k[X])) := by
      have := Submodule.apply_mem_span_image_iff_mem_span (f := R1.subtype) Subtype.val_injective
        |>.2 this
      rw [← Set.range_comp] at this
      exact this
    refine span_le_restrictScalars k k[X] _ (span_mono ?_ h2)
    rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
  have hWG : (W : Set (Fin l → k[X])) ⊆ span k[X] (Set.range G) := by
    intro y hy
    have : (⟨y, hy⟩ : W) ∈ span k (Set.range bW) := by rw [bW.span_eq]; trivial
    have h2 : y ∈ span k (Set.range fun i => (bW i : Fin l → k[X])) := by
      have := Submodule.apply_mem_span_image_iff_mem_span (f := W.subtype) Subtype.val_injective
        |>.2 this
      rw [← Set.range_comp] at this
      exact this
    refine span_le_restrictScalars k k[X] _ (span_mono ?_ h2)
    rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩
  have hHG : ∀ y ∈ H, y ∈ span k[X] (Set.range G) := by
    intro y hy
    have htop : (⟨y, hy⟩ : H) ∈ Q.comap H.subtype ⊔ W0 := by rw [hW0.sup_eq_top]; trivial
    obtain ⟨a, ha, c, hc, hac⟩ := mem_sup.1 htop
    have hy' : y = (a : Fin l → k[X]) + c := by rw [← Submodule.coe_add, hac]
    rw [hy']
    refine add_mem ?_ (hWG ⟨c, hc, rfl⟩)
    obtain ⟨a1, ha1, a2, ⟨r, hr, rfl⟩, he⟩ := mem_sup.1 (show (a : Fin l → k[X]) ∈ Q from ha)
    rw [← he, zL_apply]
    exact add_mem (hRG ha1) (smul_mem _ _ (hRG hr))
  have huw : u ≤ r1 + w := by
    let h' : Fin u → span k[X] (Set.range G) := fun i => ⟨h i, hHG _ (hH i)⟩
    have hli : LinearIndependent k[X] h' := LinearIndependent.of_comp (span k[X] _).subtype hh
    have h2 := hli.fintype_card_le_finrank
    have h3 := finrank_range_le_card (R := k[X]) G
    simp only [Fintype.card_fin, Fintype.card_sum] at h2 h3
    exact h2.trans h3
  -- ranks of `V` and `M/V`
  have hVrank : finrank k[X] V = u := by
    apply le_antisymm
    · by_contra hcon
      push Not at hcon
      obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := k[X]) (M := V)
        (Nat.succ_le_of_lt hcon)
      exact not_linIndep_sat h (fun i => (f i : Fin l → k[X])) (fun i => (f i).2)
        (hf.map' V.subtype (ker_subtype V))
    · let h' : Fin u → V := fun i => ⟨h i, le_sat _ (subset_span (Set.mem_range_self i))⟩
      have hli : LinearIndependent k[X] h' := LinearIndependent.of_comp V.subtype hh
      simpa using hli.fintype_card_le_finrank
  have hquot := Submodule.finrank_quotient_add_finrank V
  rw [finrank_M, hVrank] at hquot
  -- dimension bookkeeping
  have hR1U : r1 + finrank k (powSpan P x 1) = l * (1 + 1) := by
    have := finrank_Rel_add x b 1; rwa [Upow_eq] at this
  have hR2U : finrank k (Rel x b 2) + finrank k (powSpan P x 2) = l * (2 + 1) := by
    have := finrank_Rel_add x b 2; rwa [Upow_eq] at this
  have hHtop : finrank k (relSpace zL A2 P0 R1 ⊤) ≤ finrank k (Rel x b 2) :=
    Submodule.finrank_mono (hrel2 ⊤)
  have hPl : finrank k P = l := by simpa using Module.finrank_eq_card_basis b
  have hU12 := Submodule.finrank_mono (powSpan_mono P x (show 1 ≤ 2 by norm_num))
  have hlU1 := Submodule.finrank_mono (le_powSpan P x 1)
  rw [hPl] at hlU1
  have hS0 : finrank k S0 ≤ finrank k S := Submodule.finrank_le S0
  have hS' : finrank k (S0.map S.subtype) = finrank k S0 := Submodule.finrank_map_subtype_eq _ _
  have hu2 : 2 * u < N := by omega
  -- evaluation kills `V`
  have hVev : ∀ m ∈ V, ev x b m = 0 := by
    intro m hm
    obtain ⟨g, hg, hgdeg, hgm⟩ := exists_low_annihilator h hh
      (fun i => (hHR2 (hH i)).1) hm
    have h0 : ev x b (g • m) = 0 := hJev _ (hspanJ hgm)
    rw [ev_smul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (hxN g hg (by omega))
  refine ⟨S0.map S.subtype, ?_, ⟨one, h1S0, rfl⟩, ⟨xx, hxS0, rfl⟩, A, V, hVev,
    fun g hg m hm => sat_saturated _ hg hm, hAone, hAx, fun s p => ?_, hAev, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, -, rfl⟩; exact s.2
  · rw [hAiota]; exact hLmem s p
  · rintro s ⟨s', hs', hss'⟩ m hm
    have hs : s ∈ S0 := by rwa [show s = s' from Subtype.ext hss'.symm]
    obtain ⟨g, hg, hgm⟩ := hm
    refine sat_saturated _ hg ?_
    rw [← map_smul]
    exact hJV (hAJ s hs _ (hspanJ hgm))
  · rintro s t ⟨s', hs', hss'⟩ ⟨t', ht', htt'⟩ m
    have hs : s ∈ S0 := by rwa [show s = s' from Subtype.ext hss'.symm]
    have ht : t ∈ S0 := by rwa [show t = t' from Subtype.ext htt'.symm]
    refine hJV ?_
    have e : A s (A t m) - A t (A s m) =
        ∑ i, m i • (A s (A t (Pi.single i 1)) - A t (A s (Pi.single i 1))) := by
      conv_lhs => rw [eq_sum_single m]
      simp only [map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
    rw [e]
    refine sum_mem fun i _ => smul_mem _ _ (subset_span ?_)
    have := comm_mem_relSpace (z := zL) (A := A2) (P := P0) (R1 := R1) hs ht
      (p := iota b (b i)) ⟨b i, rfl⟩
    rwa [hA2, hA2, hA2, hA2, single_eq_iota] at this
  · rw [hS']; omega
  · omega
  · intro m hm hev
    exact hHV m ((le_sup_left.trans (le_sup_left.trans le_sup_left) :
      R1 ≤ relSpace zL A2 P0 R1 S0) ⟨hm, hev⟩)

/-- The quotient by a saturated submodule is a free `k[z]`-module (so `M/V` in `pc_second` is
free of rank `finrank k[X] (M ⧸ V)`). -/
theorem free_quotient_of_saturated (V : Submodule k[X] (Fin l → k[X]))
    (hV : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V) :
    Module.Free k[X] ((Fin l → k[X]) ⧸ V) := by
  have : Module.IsTorsionFree k[X] ((Fin l → k[X]) ⧸ V) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro g q hq
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective V q
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero V).2 (hV g hg m hq)
  infer_instance

end Second

end

end Castelnuovo
