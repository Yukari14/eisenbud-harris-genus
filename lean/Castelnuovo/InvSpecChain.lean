import Castelnuovo.InvSpec
import Castelnuovo.InvChain

/-!
# The quadratic inverse theorem: specializing a good chain

A good chain over `Ω = Frac(k[X_σ])^alg`, from the span of `jΩ(sf)` to the span of `1 ⊗ w`
(`sf` with polynomial coordinates), specializes at a `k`-point `t` (off a given hypersurface)
to a good chain over every algebraically closed `k'`, from `k' ⊗ span_k(spec_t sf)` to
`k' ⊗ span_k(w)` (`goodChainBar_of_spec`).

All coefficients of the chain (coordinates of the `yᵢ`, of the denominators `fᵢ`, of the
membership relations and of the spanning relations) are finitely many elements of `Ω`;
`exists_spec` gives a subalgebra `B ∋` all of them and `ψ : B → k'` extending evaluation at
`t`. The relations hold in `B ⊗ F` (it embeds in `Ω ⊗ F`), and `ψ ⊗ id` carries them to
`k' ⊗ F`. A nonzero coordinate of each `fᵢ` is kept nonzero.
-/

namespace Castelnuovo.Inverse

open Module Castelnuovo.GenericPencil
open scoped TensorProduct

section TensorMap

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem tmap_smul {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂] [Algebra k A₁] [Algebra k A₂]
    (f : A₁ →ₐ[k] A₂) (a : A₁) (x : A₁ ⊗[k] F) :
    Algebra.TensorProduct.map f (AlgHom.id k F) (a • x) =
      f a • Algebra.TensorProduct.map f (AlgHom.id k F) x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1

theorem tmap_coord {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂] [Algebra k A₁] [Algebra k A₂]
    [FiniteDimensional k F] (f : A₁ →ₐ[k] A₂) (x : A₁ ⊗[k] F) (j : Fin (finrank k F)) :
    (Algebra.TensorProduct.basis A₂ (Module.finBasis k F)).repr
        (Algebra.TensorProduct.map f (AlgHom.id k F) x) j =
      f ((Algebra.TensorProduct.basis A₁ (Module.finBasis k F)).repr x j) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.basis_repr_tmul,
      Algebra.TensorProduct.basis_repr_tmul]
    simp [Finsupp.mapRange_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem tmap_injective {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂] [Algebra k A₁]
    [Algebra k A₂] [FiniteDimensional k F] (f : A₁ →ₐ[k] A₂) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k F)) := by
  intro x x' h
  apply (Algebra.TensorProduct.basis A₁ (Module.finBasis k F)).ext_elem
  intro j
  apply hf
  rw [← tmap_coord, ← tmap_coord, h]

theorem tmap_tmap {A₁ A₂ A₃ : Type*} [CommRing A₁] [CommRing A₂] [CommRing A₃] [Algebra k A₁]
    [Algebra k A₂] [Algebra k A₃] (f : A₁ →ₐ[k] A₂) (g : A₂ →ₐ[k] A₃) (x : A₁ ⊗[k] F) :
    Algebra.TensorProduct.map g (AlgHom.id k F) (Algebra.TensorProduct.map f (AlgHom.id k F) x) =
      Algebra.TensorProduct.map (g.comp f) (AlgHom.id k F) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `span k' (f '' span k s) = span k' (f '' s)`. -/
theorem span_image_span' {k' M : Type*} [Field k'] [Algebra k k'] [AddCommGroup M] [Module k M]
    [Module k' M] [IsScalarTower k k' M] {E : Type*} [AddCommGroup E] [Module k E]
    (f : E →ₗ[k] M) (s : Set E) :
    Submodule.span k' (f '' (Submodule.span k s : Set E)) = Submodule.span k' (f '' s) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have h1 : f u ∈ Submodule.map f (Submodule.span k s) := Submodule.mem_map_of_mem hu
    rw [Submodule.map_span] at h1
    exact Submodule.span_le_restrictScalars k k' _ h1
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

end TensorMap

section Spec

variable {k F : Type} [Field k] [Field F] [Algebra k F] {σ : Type}

local notation "𝓡" => MvPolynomial σ k
local notation "𝕂" => K0 σ k
local notation "Ω" => AlgebraicClosure (K0 σ k)

variable (σ k) in
/-- `R → Ω`. -/
noncomputable def ιR : 𝓡 →ₐ[k] Ω :=
  (IsScalarTower.toAlgHom k 𝕂 Ω).comp (IsScalarTower.toAlgHom k 𝓡 𝕂)

variable (σ k F) in
/-- `R ⊗ F → Ω ⊗ F`. -/
noncomputable def jΩ : 𝓡 ⊗[k] F →ₐ[k] Ω ⊗[k] F :=
  Algebra.TensorProduct.map (ιR k σ) (AlgHom.id k F)

theorem ιR_apply (p : 𝓡) :
    ιR k σ p = algebraMap 𝕂 Ω (algebraMap 𝓡 𝕂 p) := rfl

/-- Membership in the product with a partial span. -/
theorem mul_sup_span_le {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m n : ℕ}
    (u : Fin m → A) (y : Fin n → A) (i : Fin n) :
    Submodule.span K (Set.range u) *
        (Submodule.span K (Set.range u) ⊔ Submodule.span K (y '' Set.Iio i)) ≤
      Submodule.span K (Set.range (Sum.elim (fun pp : Fin m × Fin m => u pp.1 * u pp.2)
        (fun pq : Fin m × Fin n => u pq.1 * if pq.2 < i then y pq.2 else 0))) := by
  rw [Submodule.mul_sup, Set.Sum.elim_range, Submodule.span_union]
  refine sup_le_sup (by rw [span_range_mul]) ?_
  have hle : Submodule.span K (y '' Set.Iio i) ≤
      Submodule.span K (Set.range fun q : Fin n => if q < i then y q else 0) := by
    rw [Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact Submodule.subset_span ⟨q, by simp [show q < i from hq]⟩
  refine le_trans (mul_le_mul' le_rfl hle) (le_of_eq ?_)
  exact (span_range_mul (K := K) u (fun q : Fin n => if q < i then y q else 0)).symm

theorem mem_sup_span_range {K A : Type*} [Field K] [CommRing A] [Algebra K A] {m n : ℕ}
    (u : Fin m → A) (y : Fin n → A) {x : A}
    (hx : x ∈ Submodule.span K (Set.range u) ⊔ Submodule.span K (Set.range y)) :
    x ∈ Submodule.span K (Set.range (Sum.elim u y)) := by
  rwa [Set.Sum.elim_range, Submodule.span_union]

variable [CharZero k] [FiniteDimensional k F] [Fintype σ]

/-- **Specializing a good chain.** -/
theorem goodChainBar_of_spec {ι : Type} [Fintype ι] {m : ℕ} (w : ι → F) (sf : Fin m → 𝓡 ⊗[k] F)
    (hsfW : ∀ t p, spec t (sf p) ∈ Submodule.span k (Set.range w))
    (hchain : GoodChain Ω (Submodule.span Ω (Set.range fun p => jΩ k F σ (sf p)))
      (Submodule.span Ω (Set.range fun l => jΩ k F σ ((1 : 𝓡) ⊗ₜ[k] w l))))
    {q : 𝓡} (hq : q ≠ 0) :
    ∃ t : σ → k, MvPolynomial.eval t q ≠ 0 ∧
      GoodChainBar k (Submodule.span k (Set.range fun p => spec t (sf p)))
        (Submodule.span k (Set.range w)) := by
  classical
  obtain ⟨n, y, hyW, hspan, hf⟩ := hchain
  set u : Fin m → Ω ⊗[k] F := fun p => jΩ k F σ (sf p) with hu
  set v : ι → Ω ⊗[k] F := fun l => jΩ k F σ ((1 : 𝓡) ⊗ₜ[k] w l) with hv
  set bΩ := Algebra.TensorProduct.basis Ω (Module.finBasis k F) with hbΩ
  -- the Ω-coefficients
  have hY : ∀ i, ∃ c : ι → Ω, ∑ l, c l • v l = y i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (hyW i)
  choose Y hY using hY
  choose f hfS hf0 hfy using hf
  have hF : ∀ i, ∃ c : Fin m → Ω, ∑ p, c p • u p = f i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (hfS i)
  choose Fc hFc using hF
  set g : Fin n → (Fin m × Fin m) ⊕ (Fin m × Fin n) → Ω ⊗[k] F := fun i =>
    Sum.elim (fun pp : Fin m × Fin m => u pp.1 * u pp.2)
      (fun pq : Fin m × Fin n => u pq.1 * if pq.2 < i then y pq.2 else 0) with hg
  have hC : ∀ i, ∃ c : (Fin m × Fin m) ⊕ (Fin m × Fin n) → Ω, ∑ q, c q • g i q = f i * y i :=
    fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (mul_sup_span_le u y i (hfy i))
  choose Cm hCm using hC
  have hD : ∀ l, ∃ c : Fin m ⊕ Fin n → Ω, ∑ q, c q • Sum.elim u y q = v l := by
    intro l
    have : v l ∈ Submodule.span Ω (Set.range u) ⊔ Submodule.span Ω (Set.range y) := by
      rw [hspan]; exact Submodule.subset_span ⟨l, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun Ω).mp (mem_sup_span_range u y this)
  choose Dc hDc using hD
  have hj0 : ∀ i, ∃ j, bΩ.repr (f i) j ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    exact hf0 i (bΩ.ext_elem (fun j => by rw [h j, map_zero, Finsupp.zero_apply]))
  choose j0 hj0 using hj0
  -- the finite sets
  let X : Finset Ω := (Finset.univ.image fun il : Fin n × ι => Y il.1 il.2) ∪
    (Finset.univ.image fun ip : Fin n × Fin m => Fc ip.1 ip.2) ∪
    (Finset.univ.image fun iq : Fin n × ((Fin m × Fin m) ⊕ (Fin m × Fin n)) => Cm iq.1 iq.2) ∪
    (Finset.univ.image fun lq : ι × (Fin m ⊕ Fin n) => Dc lq.1 lq.2)
  let Z : Finset Ω := Finset.univ.image fun i => bΩ.repr (f i) (j0 i)
  have hZ : ∀ z ∈ Z, z ≠ 0 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hj0 i
  obtain ⟨t, ht, hall⟩ := exists_spec X Z hZ hq
  refine ⟨t, ht, fun k' _ _ _ _ => ?_⟩
  obtain ⟨B, ψ, hpR, hXB, hZB⟩ := hall k'
  have hYB : ∀ i l, Y i l ∈ B := fun i l => hXB _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, l), Finset.mem_univ _, rfl⟩))))
  have hFB : ∀ i p, Fc i p ∈ B := fun i p => hXB _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, p), Finset.mem_univ _, rfl⟩))))
  have hCB : ∀ i q, Cm i q ∈ B := fun i q => hXB _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, q), Finset.mem_univ _, rfl⟩)))
  have hDB : ∀ l q, Dc l q ∈ B := fun l q => hXB _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(l, q), Finset.mem_univ _, rfl⟩))
  -- the maps
  let ιRB : 𝓡 →ₐ[k] B := AlgHom.codRestrict (ιR k σ) B (fun p => (hpR p).1)
  have hιRB : ∀ p, ψ (ιRB p) = algebraMap k k' (MvPolynomial.eval t p) := fun p =>
    (hpR p).2
  let jB : 𝓡 ⊗[k] F →ₐ[k] B ⊗[k] F := Algebra.TensorProduct.map ιRB (AlgHom.id k F)
  let ιB : B ⊗[k] F →ₐ[k] Ω ⊗[k] F := Algebra.TensorProduct.map B.val (AlgHom.id k F)
  let Ψ : B ⊗[k] F →ₐ[k] k' ⊗[k] F := Algebra.TensorProduct.map ψ (AlgHom.id k F)
  have hιBinj : Function.Injective ιB := tmap_injective _ Subtype.val_injective
  have hιBj : ∀ x, ιB (jB x) = jΩ k F σ x := by
    intro x
    rw [tmap_tmap]
    rfl
  have hΨj : ∀ x, Ψ (jB x) = Algebra.TensorProduct.includeRight (spec t x) := by
    intro x
    rw [tmap_tmap]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p m =>
      rw [Algebra.TensorProduct.map_tmul, spec_tmul, Algebra.TensorProduct.includeRight_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', AlgHom.comp_apply, hιRB,
        Algebra.smul_def, mul_one]
      rfl
    | add x x' hx hx' => simp only [map_add, hx, hx']
  have hιBs : ∀ (b : B) x, ιB (b • x) = (b : Ω) • ιB x := fun b x => tmap_smul _ b x
  have hΨs : ∀ (b : B) x, Ψ (b • x) = ψ b • Ψ x := fun b x => tmap_smul _ b x
  -- lifts to `B ⊗ F`
  let yB : Fin n → B ⊗[k] F := fun i => ∑ l, (⟨Y i l, hYB i l⟩ : B) • jB ((1 : 𝓡) ⊗ₜ[k] w l)
  let fB : Fin n → B ⊗[k] F := fun i => ∑ p, (⟨Fc i p, hFB i p⟩ : B) • jB (sf p)
  have hyB : ∀ i, ιB (yB i) = y i := by
    intro i
    simp only [yB, map_sum, hιBs, hιBj]
    exact hY i
  have hfB : ∀ i, ιB (fB i) = f i := by
    intro i
    simp only [fB, map_sum, hιBs, hιBj]
    exact hFc i
  let gB : Fin n → (Fin m × Fin m) ⊕ (Fin m × Fin n) → B ⊗[k] F := fun i =>
    Sum.elim (fun pp : Fin m × Fin m => jB (sf pp.1) * jB (sf pp.2))
      (fun pq : Fin m × Fin n => jB (sf pq.1) * if pq.2 < i then yB pq.2 else 0)
  have hgB : ∀ i q, ιB (gB i q) = g i q := by
    intro i q
    rcases q with pp | pq
    · simp only [gB, g, Sum.elim_inl, map_mul, hιBj, hu]
    · simp only [gB, g, Sum.elim_inr, map_mul, hιBj]
      split_ifs <;> simp [hyB, hu]
  have hmemB : ∀ i, fB i * yB i = ∑ q, (⟨Cm i q, hCB i q⟩ : B) • gB i q := by
    intro i
    apply hιBinj
    rw [map_mul, hfB, hyB, map_sum, ← hCm i]
    simp only [hιBs, hgB]
  have hspanB : ∀ l, jB ((1 : 𝓡) ⊗ₜ[k] w l) =
      ∑ q, (⟨Dc l q, hDB l q⟩ : B) • Sum.elim (fun p => jB (sf p)) yB q := by
    intro l
    apply hιBinj
    rw [hιBj, map_sum, show jΩ k F σ ((1 : 𝓡) ⊗ₜ[k] w l) = v l from rfl, ← hDc l]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hιBs]
    rcases q with p | i
    · simp only [Sum.elim_inl, hιBj, hu]
    · simp only [Sum.elim_inr, hyB]
  -- the specialized chain
  set S' := Submodule.span k (Set.range fun p => spec t (sf p)) with hS'
  set W' := Submodule.span k (Set.range w) with hW'
  have hbcS : bc k' S' = Submodule.span k'
      (Set.range fun p => Algebra.TensorProduct.includeRight (R := k) (A := k') (spec t (sf p))) := by
    have h := span_image_span' (k' := k')
      ((Algebra.TensorProduct.includeRight : F →ₐ[k] k' ⊗[k] F).toLinearMap)
      (Set.range fun p => spec t (sf p))
    rw [← Set.range_comp] at h
    exact h
  have hbcW : bc k' W' = Submodule.span k'
      (Set.range fun l => Algebra.TensorProduct.includeRight (R := k) (A := k') (w l)) := by
    have h := span_image_span' (k' := k')
      ((Algebra.TensorProduct.includeRight : F →ₐ[k] k' ⊗[k] F).toLinearMap) (Set.range w)
    rw [← Set.range_comp] at h
    exact h
  have hS'W' : bc k' S' ≤ bc k' W' := by
    rw [hbcS, hbcW, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [← hbcW]
    exact Submodule.subset_span ⟨spec t (sf p), hsfW t p, rfl⟩
  have hjS : ∀ p, Ψ (jB (sf p)) ∈ bc k' S' := by
    intro p
    rw [hΨj, hbcS]
    exact Submodule.subset_span ⟨p, rfl⟩
  have hjW : ∀ l, Ψ (jB ((1 : 𝓡) ⊗ₜ[k] w l)) ∈ bc k' W' := by
    intro l
    rw [hΨj, spec_one_tmul, hbcW]
    exact Submodule.subset_span ⟨l, rfl⟩
  refine ⟨n, fun i => Ψ (yB i), fun i => ?_, ?_, fun i => ⟨Ψ (fB i), ?_, ?_, ?_⟩⟩
  · simp only [yB, map_sum, hΨs]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hjW l)
  · apply le_antisymm
    · refine sup_le hS'W' ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [yB, map_sum, hΨs]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hjW l)
    · rw [hbcW, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      have e := congrArg Ψ (hspanB l)
      rw [hΨj, spec_one_tmul] at e
      show Algebra.TensorProduct.includeRight (w l) ∈ _
      rw [e, map_sum]
      refine Submodule.sum_mem _ fun q _ => ?_
      rw [hΨs]
      refine Submodule.smul_mem _ _ ?_
      rcases q with p | i
      · exact Submodule.mem_sup_left (hjS p)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  · simp only [fB, map_sum, hΨs]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hjS p)
  · intro h0
    have hz : bΩ.repr (f i) (j0 i) ∈ Z := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨hzB, hψz⟩ := hZB _ hz
    apply hψz
    have e1 : (⟨bΩ.repr (f i) (j0 i), hzB⟩ : B) =
        (Algebra.TensorProduct.basis B (Module.finBasis k F)).repr (fB i) (j0 i) := by
      apply Subtype.ext
      show bΩ.repr (f i) (j0 i) = _
      rw [← hfB i]
      exact tmap_coord B.val (fB i) (j0 i)
    rw [e1, ← tmap_coord ψ (fB i) (j0 i)]
    show (Algebra.TensorProduct.basis k' (Module.finBasis k F)).repr (Ψ (fB i)) (j0 i) = 0
    rw [h0, map_zero, Finsupp.zero_apply]
  · have e : Ψ (fB i) * Ψ (yB i) = ∑ q, Ψ ((⟨Cm i q, hCB i q⟩ : B) • gB i q) := by
      rw [← map_mul, hmemB i, map_sum]
    show Ψ (fB i) * Ψ (yB i) ∈ _
    rw [e]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [hΨs]
    refine Submodule.smul_mem _ _ ?_
    rcases q with pp | pq
    · simp only [gB, Sum.elim_inl, map_mul]
      exact Submodule.mul_mem_mul (hjS pp.1) (Submodule.mem_sup_left (hjS pp.2))
    · simp only [gB, Sum.elim_inr, map_mul]
      refine Submodule.mul_mem_mul (hjS pq.1) ?_
      split_ifs with hlt
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨pq.2, hlt, rfl⟩)
      · rw [map_zero]; exact zero_mem _

end Spec

end Castelnuovo.Inverse
