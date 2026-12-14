import Castelnuovo.InvChain
import Castelnuovo.Derivative

/-!
# The quadratic inverse theorem: the rank flag

Source: `eh_large_ranges.tex`, §4, Lemma `lem:flag`.

`S = {u ∈ W : φ(u · W²) = 0}`. For `y ∈ W` let `C_y : W → W^*`, `C_y u = (z ↦ φ(y u z))`.
* `key_deriv`: differentiating `s y = Q + a u + b w` (`Q ∈ S²`) gives `h u ∈ W y + S W` for
  every `h ∈ W` (`D a = h`, `D b = 0`).
* `mem_sup_of_dom`: hence `range C_u ≤ range C_y`, `ker C_y ≤ ker C_u`; if `y ∉ U` has
  `ker C_y` of maximal dimension among `W ∖ U`, an eigenvalue `z` of `C_y^{-1} C_u` gives
  `u − z y ∈ U`.
* `exists_step`: the space `{s ∈ S : s y ∈ S U}` is nonzero, by the count `hρ`.
* `goodChain_of_flag`: iterate.
-/

namespace Castelnuovo.Inverse

open Module

section Eig

variable {K V X : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup X] [Module K X]

/-- If `range f ≤ range g` and `g ≠ 0`, then `f v = z g v` for some `v ∉ ker g`. -/
theorem exists_eig (f g : V →ₗ[K] X) (hfg : LinearMap.range f ≤ LinearMap.range g)
    (hg : g ≠ 0) : ∃ (z : K) (v : V), g v ≠ 0 ∧ f v = z • g v := by
  obtain ⟨σ, hσ⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have hgσ : ∀ r : LinearMap.range g, g (σ r) = r := fun r =>
    congrArg Subtype.val (LinearMap.congr_fun hσ r)
  let f' : V →ₗ[K] LinearMap.range g :=
    f.codRestrict (LinearMap.range g) (fun v => hfg ⟨v, rfl⟩)
  haveI : Nontrivial (LinearMap.range g) :=
    Submodule.nontrivial_iff_ne_bot.mpr (by rwa [Ne, LinearMap.range_eq_bot])
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f' ∘ₗ σ)
  obtain ⟨r, hr⟩ := hc.exists_hasEigenvector
  refine ⟨c, σ r, ?_, ?_⟩
  · rw [hgσ]
    exact fun h => hr.2 (Subtype.ext h)
  · have h2 := congrArg Subtype.val hr.apply_eq_smul
    rw [hgσ]
    exact h2

end Eig

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- `C_y u z = φ (y u z)`. -/
noncomputable def Cf (W : Submodule K A) (φ : A →ₗ[K] K) (y : A) :
    W →ₗ[K] Module.Dual K W :=
  LinearMap.mk₂ K (fun u z => φ (y * u * z))
    (fun u1 u2 z => by simp [mul_add, add_mul])
    (fun c u z => by simp [mul_smul_comm, smul_mul_assoc])
    (fun u z1 z2 => by simp [mul_add])
    (fun c u z => by simp [mul_smul_comm])

theorem Cf_apply (W : Submodule K A) (φ : A →ₗ[K] K) (y : A) (u z : W) :
    Cf W φ y u z = φ (y * u * z) := rfl

theorem Cf_sub_smul (W : Submodule K A) (φ : A →ₗ[K] K) (u y : A) (c : K) :
    Cf W φ (u - c • y) = Cf W φ u - c • Cf W φ y := by
  ext v z
  simp only [Cf_apply, LinearMap.sub_apply, LinearMap.smul_apply, sub_mul, smul_mul_assoc,
    map_sub, map_smul, smul_eq_mul]

theorem mem_of_Cf_eq_zero {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0) {y : A} (hy : y ∈ W)
    (h0 : Cf W φ y = 0) : y ∈ S := by
  rw [hSdef]
  refine ⟨hy, fun z hz => ?_⟩
  refine Submodule.mul_induction_on (C := fun z => φ (y * z) = 0) hz
    (fun m hm n hn => ?_) (fun x x' hx hx' => ?_)
  · have := LinearMap.congr_fun (LinearMap.congr_fun h0 ⟨m, hm⟩) ⟨n, hn⟩
    simp only [LinearMap.zero_apply, Cf_apply] at this
    show φ (y * (m * n)) = 0
    rw [← mul_assoc]; exact this
  · show φ (y * (x + x')) = 0
    rw [mul_add, map_add, hx, hx', add_zero]

/-- **Differentiating a relation.** -/
theorem key_deriv {S W : Submodule K A} (hSW : S ≤ W) {a b s y u w Q h : A} (ha : a ∈ S)
    (hb : b ∈ S) (hs : s ∈ S) (hy : y ∈ W) (hu : u ∈ W) (hw : w ∈ W) (hQ : Q ∈ S * S)
    (heq : s * y = Q + (a * u + b * w)) {D : A →+ A} (hD : IsLeibniz D)
    (hDW : ∀ x ∈ W, D x ∈ W) (hDa : D a = h) (hDb : D b = 0) :
    h * u - D s * y ∈ S * W := by
  have h1 := congrArg D heq
  rw [hD, map_add, map_add, hD, hD, hDa, hDb] at h1
  have key : h * u - D s * y = s * D y - D Q - a * D u - b * D w := by
    linear_combination -h1
  rw [key]
  refine sub_mem (sub_mem (sub_mem (Submodule.mul_mem_mul hs (hDW y hy))
    (deriv_mem_of_mem_sq hSW hD hDW hQ)) (Submodule.mul_mem_mul ha (hDW u hu)))
    (Submodule.mul_mem_mul hb (hDW w hw))

/-- **The eigenvalue step.** -/
theorem mem_sup_of_dom [IsAlgClosed K] [FiniteDimensional K A] {S W : Submodule K A}
    {φ : A →ₗ[K] K} (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    {U : Submodule K A} (hSU : S ≤ U) {y u : A} (hy : y ∈ W) (hyU : y ∉ U) (hu : u ∈ W)
    (hmax : ∀ x ∈ W, x ∉ U →
      finrank K (LinearMap.ker (Cf W φ x)) ≤ finrank K (LinearMap.ker (Cf W φ y)))
    (hdom : ∀ h ∈ W, ∃ s' ∈ W, h * u - s' * y ∈ S * W) : u ∈ U ⊔ K ∙ y := by
  have hS : ∀ u ∈ S, ∀ z ∈ W * W, φ (u * z) = 0 := fun u hu => ((hSdef u).1 hu).2
  have hd : ∀ h ∈ W, ∃ s' ∈ W, ∀ z ∈ W, φ (u * h * z) = φ (y * s' * z) := by
    intro h hh
    obtain ⟨s', hs', hmem⟩ := hdom h hh
    refine ⟨s', hs', fun z hz => ?_⟩
    have hass : S * W * W = S * (W * W) := mul_assoc _ _ _
    have h1 : (h * u - s' * y) * z ∈ S * (W * W) := by
      rw [← hass]; exact Submodule.mul_mem_mul hmem hz
    have h2 := phi_vanish hS h1
    have e : (h * u - s' * y) * z = u * h * z - y * s' * z := by ring
    rw [e, map_sub, sub_eq_zero] at h2
    exact h2
  have hrange : LinearMap.range (Cf W φ u) ≤ LinearMap.range (Cf W φ y) := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨s', hs', hz⟩ := hd h h.2
    exact ⟨⟨s', hs'⟩, LinearMap.ext fun z => (hz z z.2).symm⟩
  have hker : LinearMap.ker (Cf W φ y) ≤ LinearMap.ker (Cf W φ u) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext h
    obtain ⟨s', hs', hz⟩ := hd h h.2
    have h1 := hz v v.2
    have h2 := LinearMap.congr_fun hv ⟨s', hs'⟩
    simp only [LinearMap.zero_apply, Cf_apply] at h2
    show φ (u * v * h) = 0
    have e1 : u * v * h = u * h * v := by ring
    have e2 : y * s' * v = y * v * s' := by ring
    rw [e1, h1, e2]; exact h2
  have hy0 : Cf W φ y ≠ 0 := fun h0 => hyU (hSU (mem_of_Cf_eq_zero hSdef hy h0))
  obtain ⟨z, v, hv0, hv⟩ := exists_eig (Cf W φ u) (Cf W φ y) hrange hy0
  have hxW : u - z • y ∈ W := sub_mem hu (Submodule.smul_mem _ _ hy)
  have hlt : LinearMap.ker (Cf W φ y) < LinearMap.ker (Cf W φ (u - z • y)) := by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨fun v' hv' => ?_, v, ?_, fun h => hv0 (LinearMap.mem_ker.mp h)⟩
    · rw [LinearMap.mem_ker, Cf_sub_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.mem_ker.mp (hker hv'), LinearMap.mem_ker.mp hv', smul_zero, sub_zero]
    · rw [LinearMap.mem_ker, Cf_sub_smul, LinearMap.sub_apply, LinearMap.smul_apply, hv,
        sub_self]
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  have hxU : u - z • y ∈ U := by
    by_contra hxU
    have := hmax _ hxW hxU
    omega
  refine Submodule.mem_sup.mpr ⟨u - z • y, hxU, z • y,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y), sub_add_cancel u _⟩

theorem mem_pencil_mul {W : Submodule K A} {a b x : A}
    (hx : x ∈ Submodule.span K {a, b} * W) : ∃ u ∈ W, ∃ w ∈ W, x = a * u + b * w := by
  refine Submodule.mul_induction_on (C := fun x => ∃ u ∈ W, ∃ w ∈ W, x = a * u + b * w) hx
    (fun m hm n hn => ?_) (fun x x' hx hx' => ?_)
  · obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp hm
    refine ⟨c1 • n, Submodule.smul_mem _ _ hn, c2 • n, Submodule.smul_mem _ _ hn, ?_⟩
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  · obtain ⟨u, hu, w, hw, rfl⟩ := hx
    obtain ⟨u', hu', w', hw', rfl⟩ := hx'
    exact ⟨u + u', add_mem hu hu', w + w', add_mem hw hw', by ring⟩

/-- **One step of the flag.** -/
theorem exists_step [IsAlgClosed K] [FiniteDimensional K A] {S W : Submodule K A}
    (hSW : S ≤ W) {a b : A} (ha : a ∈ S) (hb : b ∈ S) {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    (hDa : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ x ∈ W, D x ∈ W) ∧ D a = e ∧ D b = 0)
    (hDb : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ x ∈ W, D x ∈ W) ∧ D a = 0 ∧ D b = e)
    (hρ : finrank K ↥(S * W) + 3 ≤
      finrank K ↥(S * S ⊔ Submodule.span K {a, b} * W) + finrank K S)
    {U : Submodule K A} (hSU : S ≤ U) (hUW : U ≤ W) (hne : U ≠ W) :
    ∃ y ∈ W, y ∉ U ∧ ∃ f ∈ S, f ≠ 0 ∧ f * y ∈ S * U := by
  classical
  -- a vector outside `U` of minimal rank
  obtain ⟨x0, hx0W, hx0U⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hUW hne)
  let κ : A → ℕ := fun x => finrank K (LinearMap.ker (Cf W φ x))
  have hκ : ∀ x, κ x ≤ finrank K W := fun x => Submodule.finrank_le _
  let Pn : ℕ → Prop := fun n => ∃ x ∈ W, x ∉ U ∧ κ x = n
  have hP0 : Pn (κ x0) := ⟨x0, hx0W, hx0U, rfl⟩
  obtain ⟨y, hy, hyU, hyκ⟩ := Nat.findGreatest_spec (P := Pn) (hκ x0) hP0
  have hmax : ∀ x ∈ W, x ∉ U → κ x ≤ κ y := by
    intro x hx hxU
    rw [hyκ]
    exact Nat.le_findGreatest (hκ x) ⟨x, hx, hxU, rfl⟩
  refine ⟨y, hy, hyU, ?_⟩
  -- the count
  set T := S * S ⊔ Submodule.span K {a, b} * W with hT
  have hpairS : Submodule.span K {a, b} ≤ S := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hTSW : T ≤ S * W := sup_le (mul_le_mul' le_rfl hSW) (mul_le_mul' hpairS le_rfl)
  let χ : S →ₗ[K] A ⧸ T := T.mkQ ∘ₗ LinearMap.mulRight K y ∘ₗ S.subtype
  have hχr : LinearMap.range χ ≤ (S * W).map T.mkQ := by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : A) * y, Submodule.mul_mem_mul s.2 hy, rfl⟩
  have hmapdim : finrank K ↥((S * W).map T.mkQ) + finrank K T = finrank K ↥(S * W) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (T.mkQ ∘ₗ (S * W).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe hTSW).finrank_eq] at h1
    exact h1
  have hχ1 := LinearMap.finrank_range_add_finrank_ker χ
  have hχ2 := Submodule.finrank_mono hχr
  let ψ : S →ₗ[K] A ⧸ (S * U) := (S * U).mkQ ∘ₗ LinearMap.mulRight K y ∘ₗ S.subtype
  let ψE : LinearMap.ker χ →ₗ[K] A ⧸ (S * U) := ψ ∘ₗ (LinearMap.ker χ).subtype
  let L : K × K →ₗ[K] A ⧸ (S * U) :=
    (LinearMap.toSpanSingleton K _ ((S * U).mkQ (a * y))).coprod
      (LinearMap.toSpanSingleton K _ ((S * U).mkQ (b * y)))
  have hψL : LinearMap.range ψE ≤ LinearMap.range L := by
    rintro _ ⟨x, rfl⟩
    have hxT : ((x : S) : A) * y ∈ T := by
      have := LinearMap.mem_ker.mp x.2
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    obtain ⟨Q, hQ, t, ht, hQt⟩ := Submodule.mem_sup.mp hxT
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_pencil_mul ht
    set s : A := ((x : S) : A) with hs
    have hsS : s ∈ S := (x : S).2
    have heq : s * y = Q + (a * u + b * w) := hQt.symm
    have hdu : ∀ h ∈ W, ∃ s' ∈ W, h * u - s' * y ∈ S * W := by
      intro h hh
      obtain ⟨D, hD, hDW, hDa', hDb'⟩ := hDa h hh
      exact ⟨D s, hDW s (hSW hsS),
        key_deriv hSW ha hb hsS hy hu hw hQ heq hD hDW hDa' hDb'⟩
    have hdw : ∀ h ∈ W, ∃ s' ∈ W, h * w - s' * y ∈ S * W := by
      intro h hh
      obtain ⟨D, hD, hDW, hDa', hDb'⟩ := hDb h hh
      have heq' : s * y = Q + (b * w + a * u) := by rw [heq, add_comm (a * u)]
      exact ⟨D s, hDW s (hSW hsS),
        key_deriv hSW hb ha hsS hy hw hu hQ heq' hD hDW hDb' hDa'⟩
    have huU := mem_sup_of_dom hSdef hSU hy hyU hu hmax hdu
    have hwU := mem_sup_of_dom hSdef hSU hy hyU hw hmax hdw
    obtain ⟨u0, hu0, _, hz1, rfl⟩ := Submodule.mem_sup.mp huU
    obtain ⟨w0, hw0, _, hz2, rfl⟩ := Submodule.mem_sup.mp hwU
    obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hz1
    obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hz2
    refine ⟨(c1, c2), ?_⟩
    show c1 • (S * U).mkQ (a * y) + c2 • (S * U).mkQ (b * y) = (S * U).mkQ (s * y)
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    have e : c1 • (a * y) + c2 • (b * y) - s * y = -(Q + a * u0 + b * w0) := by
      rw [heq]
      simp only [mul_add, mul_smul_comm]
      abel
    rw [e]
    refine neg_mem (add_mem (add_mem ((mul_le_mul' le_rfl hSU) hQ)
      (Submodule.mul_mem_mul ha hu0)) (Submodule.mul_mem_mul hb hw0))
  have hL : finrank K (LinearMap.range L) ≤ 2 := by
    have := LinearMap.finrank_range_le L
    simpa using this
  have hψ1 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(LinearMap.ker χ))
    (V₂ := A ⧸ (S * U)) ψE
  have hψ2 := Submodule.finrank_mono hψL
  have hker0 : LinearMap.ker ψE ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hψ1
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker0
  refine ⟨((x : S) : A), (x : S).2, fun h => hx0 ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact h
  · have := LinearMap.mem_ker.mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mp this

/-- **The rank flag** (`lem:flag`): a good chain from `S` to `W`. -/
theorem goodChain_of_flag [IsAlgClosed K] [FiniteDimensional K A] {S W : Submodule K A}
    (hSW : S ≤ W) {a b : A} (ha : a ∈ S) (hb : b ∈ S) {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    (hDa : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ x ∈ W, D x ∈ W) ∧ D a = e ∧ D b = 0)
    (hDb : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ x ∈ W, D x ∈ W) ∧ D a = 0 ∧ D b = e)
    (hρ : finrank K ↥(S * W) + 3 ≤
      finrank K ↥(S * S ⊔ Submodule.span K {a, b} * W) + finrank K S) :
    GoodChain K S W := by
  classical
  let Uof : (ℕ → A) → ℕ → Submodule K A := fun Y m =>
    S ⊔ Submodule.span K (Y '' {l | l < m})
  suffices H : ∀ k (Y : ℕ → A) (m : ℕ), (∀ j < m, Y j ∈ W) →
      (∀ j < m, ∃ f ∈ S, f ≠ 0 ∧ f * Y j ∈ S * Uof Y j) →
      finrank K W - finrank K (Uof Y m) = k → GoodChain K S W by
    exact H _ (fun _ => 0) 0 (fun j hj => absurd hj (Nat.not_lt_zero _))
      (fun j hj => absurd hj (Nat.not_lt_zero _)) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Y m hYW hgood hk
  have hUW : Uof Y m ≤ W :=
    sup_le hSW (Submodule.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hYW j hj))
  by_cases hUeq : Uof Y m = W
  · refine ⟨m, fun i => Y i, fun i => hYW i i.2, ?_, fun i => ?_⟩
    · have : Set.range (fun i : Fin m => Y i) = Y '' {l | l < m} := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
        · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩
      rw [this]; exact hUeq
    · obtain ⟨f, hfS, hf0, hfy⟩ := hgood i i.2
      refine ⟨f, hfS, hf0, ?_⟩
      have : (fun i : Fin m => Y i) '' Set.Iio i = Y '' {l | l < (i : ℕ)} := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, Fin.lt_def.mp hj, rfl⟩
        · rintro ⟨l, hl, rfl⟩
          exact ⟨⟨l, lt_trans hl i.2⟩, Fin.lt_def.mpr hl, rfl⟩
      rw [this]; exact hfy
  · obtain ⟨y, hyW, hyU, f, hfS, hf0, hfy⟩ :=
      exists_step hSW ha hb hSdef hDa hDb hρ le_sup_left hUW hUeq
    let Y' : ℕ → A := fun l => if l < m then Y l else y
    have himg : ∀ j ≤ m, Y' '' {l | l < j} = Y '' {l | l < j} := by
      intro j hj
      apply Set.image_congr
      intro l hl
      have hlm : l < m := lt_of_lt_of_le hl hj
      show (if l < m then Y l else y) = Y l
      rw [if_pos hlm]
    have hU' : ∀ j ≤ m, Uof Y' j = Uof Y j := fun j hj => by
      show S ⊔ _ = S ⊔ _
      rw [himg j hj]
    have hYm : Y' m = y := by
      show (if m < m then Y m else y) = y
      rw [if_neg (lt_irrefl m)]
    have hyU' : y ∈ Uof Y' (m + 1) :=
      (le_sup_right : Submodule.span K (Y' '' {l | l < m + 1}) ≤ Uof Y' (m + 1))
        (Submodule.subset_span ⟨m, Nat.lt_succ_self m, hYm⟩)
    have hmono : Uof Y' m ≤ Uof Y' (m + 1) :=
      sup_le_sup_left (Submodule.span_mono (Set.image_mono (by
        intro l hl
        exact Nat.lt_succ_of_lt hl))) _
    have hlt : Uof Y m < Uof Y' (m + 1) := by
      rw [← hU' m le_rfl]
      exact lt_of_le_of_ne hmono (fun h => hyU (by
        show y ∈ Uof Y m
        rw [← hU' m le_rfl, h]; exact hyU'))
    have hW' : ∀ j < m + 1, Y' j ∈ W := by
      intro j hj
      by_cases hjm : j < m
      · show (if j < m then Y j else y) ∈ W
        rw [if_pos hjm]; exact hYW j hjm
      · show (if j < m then Y j else y) ∈ W
        rw [if_neg hjm]; exact hyW
    have hgood' : ∀ j < m + 1, ∃ f ∈ S, f ≠ 0 ∧ f * Y' j ∈ S * Uof Y' j := by
      intro j hj
      rw [hU' j (by omega)]
      by_cases hjm : j < m
      · show ∃ f ∈ S, f ≠ 0 ∧ f * (if j < m then Y j else y) ∈ S * Uof Y j
        rw [if_pos hjm]; exact hgood j hjm
      · have hjm' : j = m := by omega
        rw [hjm']
        show ∃ f ∈ S, f ≠ 0 ∧ f * (if m < m then Y m else y) ∈ S * Uof Y m
        rw [if_neg (lt_irrefl m)]
        exact ⟨f, hfS, hf0, hfy⟩
    have hle' : Uof Y' (m + 1) ≤ W :=
      sup_le hSW (Submodule.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hW' j hj))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_mono hle'
    exact ih _ (by omega) Y' (m + 1) hW' hgood' rfl

end Castelnuovo.Inverse

#print axioms Castelnuovo.Inverse.goodChain_of_flag
