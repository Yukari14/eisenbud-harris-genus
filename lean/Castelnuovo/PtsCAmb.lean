import Castelnuovo.PtsCBC
import Castelnuovo.PtsCLevel

/-!
# Theorem `pts`, case (C): the projected curves over `k̄`, in ambient coordinates

Fix centres `J₀` with forms `λ_p` (`p ∈ J₀`) dual to the points `x_p`. For `J ⊆ J₀` the
projection from `J` is `π_J v = v - Σ_{p ∈ J} λ_p(v) x_p`; it acts on coefficient vectors by
`projF`. The curve of `exists_curve_level` (over `kJ`) is base changed to `k̄` and written as a
ring map `Φ : k̄[X₀,…,X_r] → K'` with `Φ(ℓ_c) = Λ(c ∘ π_J)`. It passes through the points
`π_J x_σ`, `σ ∉ J`, kills `λ_p` for `p ∈ J`, has degree `≤ u + B`, and generates `K'`.
-/

namespace Castelnuovo.PtsC

open Module TauCeti MvPolynomial Castelnuovo.Sym Castelnuovo.PtsA
open scoped Classical

section Lin

variable {Ω : Type*} [Field Ω] {r : ℕ}

/-- The linear polynomial with coefficients `c`. -/
noncomputable def linPoly (c : Fin (r + 1) → Ω) : MvPolynomial (Fin (r + 1)) Ω :=
  ∑ m, C (c m) * X m

theorem eval_linPoly (c v : Fin (r + 1) → Ω) : eval v (linPoly c) = lc c v := by
  simp [linPoly, lc_apply]

theorem linPoly_add (c c' : Fin (r + 1) → Ω) : linPoly (c + c') = linPoly c + linPoly c' := by
  simp [linPoly, add_mul, Finset.sum_add_distrib]

theorem linPoly_smul (a : Ω) (c : Fin (r + 1) → Ω) : linPoly (a • c) = C a * linPoly c := by
  simp [linPoly, Finset.mul_sum, mul_assoc]

theorem linPoly_single (m : Fin (r + 1)) : linPoly (Pi.single m (1 : Ω)) = X m := by
  rw [linPoly, Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

theorem linPoly_sum {ι : Type*} (s : Finset ι) (c : ι → Fin (r + 1) → Ω) :
    linPoly (∑ i ∈ s, c i) = ∑ i ∈ s, linPoly (c i) := by
  induction s using Finset.induction_on with
  | empty => simp [linPoly]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, linPoly_add, ih]

theorem lc_single (c : Fin (r + 1) → Ω) (m : Fin (r + 1)) : lc c (Pi.single m 1) = c m := by
  rw [lc_apply, Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

theorem lc_single_left (v : Fin (r + 1) → Ω) (m : Fin (r + 1)) : lc (Pi.single m 1) v = v m := by
  rw [lc_apply, Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

theorem lc_add_left (c c' v : Fin (r + 1) → Ω) : lc (c + c') v = lc c v + lc c' v := by
  simp [lc_apply, add_mul, Finset.sum_add_distrib]

theorem lc_smul_left (a : Ω) (c v : Fin (r + 1) → Ω) : lc (a • c) v = a * lc c v := by
  simp [lc_apply, Finset.mul_sum, mul_assoc]

theorem lc_sub_left (c c' v : Fin (r + 1) → Ω) : lc (c - c') v = lc c v - lc c' v := by
  simp [lc_apply, sub_mul, Finset.sum_sub_distrib]

theorem lc_sum_left {ι : Type*} (s : Finset ι) (c : ι → Fin (r + 1) → Ω) (v : Fin (r + 1) → Ω) :
    lc (∑ i ∈ s, c i) v = ∑ i ∈ s, lc (c i) v := by
  simp only [lc_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Near of a finite sum. -/
theorem Near.sum {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K] {Q : Place k₀ K}
    {ι : Ω →+* K} {α : Type*} (s : Finset α) {f : α → K} {c : α → Ω}
    (h : ∀ i ∈ s, Near Q ι (f i) (c i)) : Near Q ι (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using near_const (Q := Q) (ι := ι) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Lin

section Proj

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k



/-- The projection from the centres `J`. -/
noncomputable def piJ (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω) (J : Finset (F →ₐ[k] Ω)) (v : Fin (r + 1) → Ω) : Fin (r + 1) → Ω :=
  v - ∑ p ∈ J, lc (lm p) v • pts k w p

/-- The projection on coefficient vectors: `c ↦ c ∘ π_J`. -/
noncomputable def projF (w : Fin (r + 1) → F) (lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω) (J : Finset (F →ₐ[k] Ω)) (c : Fin (r + 1) → Ω) : Fin (r + 1) → Ω :=
  c - ∑ p ∈ J, lc c (pts k w p) • lm p


theorem lc_projF {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    (J : Finset (F →ₐ[k] Ω)) (c v : Fin (r + 1) → Ω) :
    lc (projF w lm J c) v = lc c (piJ w lm J v) := by
  rw [projF, piJ, lc_sub_left, lc_sum_left, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lc_smul_left, map_smul, smul_eq_mul, mul_comm]

theorem projF_add {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    (J : Finset (F →ₐ[k] Ω)) (c c' : Fin (r + 1) → Ω) :
    projF w lm J (c + c') = projF w lm J c + projF w lm J c' := by
  simp only [projF, lc_add_left, add_smul, Finset.sum_add_distrib]; abel

theorem projF_smul {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    (J : Finset (F →ₐ[k] Ω)) (a : Ω) (c : Fin (r + 1) → Ω) :
    projF w lm J (a • c) = a • projF w lm J c := by
  simp only [projF, lc_smul_left, smul_sub, Finset.smul_sum, smul_smul]

theorem projF_sum {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    (J : Finset (F →ₐ[k] Ω)) {ι : Type*} (s : Finset ι) (c : ι → Fin (r + 1) → Ω) :
    projF w lm J (∑ i ∈ s, c i) = ∑ i ∈ s, projF w lm J (c i) := by
  induction s using Finset.induction_on with
  | empty => simp [projF, lc_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, projF_add, ih]


theorem piJ_pts {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) {q : F →ₐ[k] Ω} (hq : q ∈ J) :
    piJ w lm J (pts k w q) = 0 := by
  rw [piJ, Finset.sum_eq_single q]
  · rw [hlam q (hJ hq) q (hJ hq), if_pos rfl, one_smul, sub_self]
  · intro p hp hpq
    rw [hlam p (hJ hp) q (hJ hq), if_neg hpq, zero_smul]
  · intro h; exact absurd hq h

theorem projF_mem {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) (c : Fin (r + 1) → Ω) :
    projF w lm J c ∈ formsΩ w J := by
  rw [mem_formsΩ]
  intro σ hσ
  rw [evM_apply, ← lc_apply, lc_projF, piJ_pts hlam hJ hσ, map_zero]

theorem projF_lam {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    {J : Finset (F →ₐ[k] Ω)} (hJ : J ⊆ J₀) {p : F →ₐ[k] Ω} (hp : p ∈ J) :
    projF w lm J (lm p) = 0 := by
  rw [projF, Finset.sum_eq_single p]
  · rw [hlam p (hJ hp) p (hJ hp), if_pos rfl, one_smul, sub_self]
  · intro q hq hqp
    rw [hlam p (hJ hp) q (hJ hq), if_neg (Ne.symm hqp), zero_smul]
  · intro h; exact absurd hp h

theorem projF_of_mem {w : Fin (r + 1) → F} {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω}
    {J : Finset (F →ₐ[k] Ω)} {c : Fin (r + 1) → Ω} (hc : c ∈ formsΩ w J) :
    projF w lm J c = c := by
  rw [projF, Finset.sum_eq_zero, sub_zero]
  intro p hp
  have := mem_formsΩ.mp hc p hp
  rw [evM_apply, ← lc_apply] at this
  rw [this, zero_smul]

end Proj


section Level

variable {k F : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F] [CharZero k]
variable {r : ℕ}

local notation "Ω" => AlgebraicClosure k

set_option synthInstance.maxHeartbeats 200000 in
theorem linearIndependent_incl (hsym : IsSymmetric k F) {w : Fin (r + 1) → F}
    (hw : LinearIndependent k w) (J : Finset (F →ₐ[k] Ω)) :
    LinearIndependent Ω (fun i => incl J
      ((Module.finBasis (kJ J) (annK w J) i : annK w J) : Fin (r + 1) → kJ J)) := by
  let bA := Module.finBasis (kJ J) (annK w J)
  have h1 : LinearIndependent (kJ J) (fun i => ((bA i : annK w J) : Fin (r + 1) → kJ J)) :=
    bA.linearIndependent.map' (annK w J).subtype (by simp)
  have h2 := linearIndependent_algebraMap_comp_iff (S := Ω).mpr h1
  convert h2 using 1
  funext i; funext m; rfl

/-- Fraction representation of a field generated by the image of a ring map. -/
theorem frac_of_adjoin {k' K' A : Type*} [Field k'] [Field K'] [Algebra k' K'] [CommRing A]
    (Φ : A →+* K') (S : Set K') (hS : IntermediateField.adjoin k' S = ⊤)
    (hk' : ∀ c : k', ∃ a, Φ a = algebraMap k' K' c) (hSΦ : ∀ y ∈ S, ∃ a, Φ a = y) (y : K') :
    ∃ f g, Φ g ≠ 0 ∧ y = Φ f / Φ g := by
  have hy : y ∈ IntermediateField.adjoin k' S := hS ▸ IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hSΦ z hz
    exact ⟨a, 1, by simp, by simp⟩
  | algebraMap c =>
    obtain ⟨a, ha⟩ := hk' c
    exact ⟨a, 1, by simp, by simp [ha]⟩
  | add a b _ _ ha hb =>
    obtain ⟨f₁, g₁, hg₁, rfl⟩ := ha
    obtain ⟨f₂, g₂, hg₂, rfl⟩ := hb
    refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, by rw [map_mul]; exact mul_ne_zero hg₁ hg₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  | inv a _ ha =>
    obtain ⟨f, g, hg, rfl⟩ := ha
    by_cases hf : Φ f = 0
    · exact ⟨0, 1, by simp, by simp [hf]⟩
    · exact ⟨g, f, hf, by rw [inv_div]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f₁, g₁, hg₁, rfl⟩ := ha
    obtain ⟨f₂, g₂, hg₂, rfl⟩ := hb
    refine ⟨f₁ * f₂, g₁ * g₂, by rw [map_mul]; exact mul_ne_zero hg₁ hg₂, ?_⟩
    rw [map_mul, map_mul]
    field_simp

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **The level-`u` curve over `k̄`, in ambient coordinates.** -/
theorem exists_amb_level (hsym : IsSymmetric k F) (hupt : UPT.UniformPositionThm)
    {w : Fin (r + 1) → F} (hw : LinearIndependent k w) {W : Submodule k F}
    (hwW : Submodule.span k (Set.range w) = W) {γ : ℕ}
    (hW2 : finrank k ↥(W * W) = 2 * r + 1 + γ) (hd : 2 * r + 2 * γ + 3 ≤ finrank k F)
    (hr : 2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ) < r)
    {u : ℕ} (hu : γ + 1 ≤ u) (hu2 : 2 ≤ u)
    (hA : 4 * (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) < u)
    (hdu : 3 * u + 1 + (3 * (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) + 1) / 2
      ≤ finrank k F - r)
    {lm : (F →ₐ[k] Ω) → Fin (r + 1) → Ω} {J₀ : Finset (F →ₐ[k] Ω)}
    (hlam : ∀ p ∈ J₀, ∀ q ∈ J₀, lc (lm p) (pts k w q) = if p = q then 1 else 0)
    (J : Finset (F →ₐ[k] Ω)) (hJJ : J ⊆ J₀) (hJ : J.card + u = r) {τ : F →ₐ[k] Ω}
    (hτ : τ ∉ J) :
    ∃ (K' : Type) (_ : Field K') (k' : Type) (_ : Field k') (_ : Algebra k' K'),
      IsFunctionField k' K' ∧ (∀ Q : Place k' K', Q.degree = 1) ∧
      ∃ (ε : Ω →+* k') (Φ : MvPolynomial (Fin (r + 1)) Ω →+* K') (G : Divisor k' K')
        (P : (F →ₐ[k] Ω) → Place k' K') (s : (F →ₐ[k] Ω) → Ω),
        Function.Surjective ε ∧ (∀ c, Φ (C c) = algebraMap k' K' (ε c)) ∧
        Divisor.degree G ≤
          ((u + (2 * γ + (2 * γ + 1) ^ 2 / (finrank k F - 2 * r - 1 - γ)) : ℕ) : ℤ) ∧
        (∀ m, Φ (X m) ∈ riemannRochSpace G) ∧
        (∀ σ, σ ∉ J → s σ ≠ 0 ∧ ∀ m, Near (P σ) ((algebraMap k' K').comp ε) (Φ (X m))
          (s σ * piJ w lm J (pts k w σ) m)) ∧
        (∀ p ∈ J, Φ (linPoly (lm p)) = 0) ∧
        (∀ y : K', ∃ f g, Φ g ≠ 0 ∧ y = Φ f / Φ g) ∧ (∃ ν₁ : Fin (r + 1) → Ω, Φ (linPoly ν₁) = 1) := by
  obtain ⟨a, haW, ha0, h1, -, hcur⟩ :=
    exists_curve_level hsym hupt hw hwW hW2 hd hr hu hu2 hA hdu J hJ hτ
  obtain ⟨K', _, k', _, _, _, hK', hdeg, ε, L, G, P, hεs, hcomp, hL1, hdegG, hLG, hnear, hgen⟩ :=
    exists_bc (Ωb := Ω) (isSymmetric_FJ hsym J hτ) hcur
  set ι : Ω →+* K' := (algebraMap k' K').comp ε with hι
  have hJr : J.card ≤ r + 1 := by omega
  -- an `Ω`-basis of `formsΩ J` defined over `kJ`
  let bA := Module.finBasis (kJ J) (annK w J)
  have hn : finrank (kJ J) (annK w J) = u + 1 := by
    have h4 := finrank_annK hsym hw J hJr; omega
  haveI : Nonempty (Fin (finrank (kJ J) (annK w J))) := ⟨⟨0, by omega⟩⟩
  let B' : Fin (finrank (kJ J) (annK w J)) → Fin (r + 1) → Ω := fun i => incl J ((bA i : annK w J) : Fin (r + 1) → kJ J)
  have hB'li : LinearIndependent Ω B' := linearIndependent_incl hsym hw J
  have hB'mem : ∀ i, B' i ∈ formsΩ w J := by
    intro i
    rw [mem_formsΩ]
    intro σ hσ
    rw [evM_apply]
    exact mem_annK.mp (bA i).2 σ hσ
  have hcard : Fintype.card (Fin (finrank (kJ J) (annK w J))) = finrank Ω (formsΩ w J) := by
    have h4 := finrank_annK hsym hw J hJr
    have h5 := finrank_formsΩ hsym hw J hJr
    rw [Fintype.card_fin]; omega
  let bΩ : Basis (Fin (finrank (kJ J) (annK w J))) Ω (formsΩ w J) :=
    basisOfLinearIndependentOfCardEqFinrank
      (LinearIndependent.of_comp (formsΩ w J).subtype
        (show LinearIndependent Ω ((formsΩ w J).subtype ∘ fun i => (⟨B' i, hB'mem i⟩ : formsΩ w J))
          from hB'li)) hcard
  have hbΩ : ∀ i, ((bΩ i : formsΩ w J) : Fin (r + 1) → Ω) = B' i := by
    intro i; simp [bΩ]
  -- the values on the basis
  have hmemW' : ∀ c : annK w J, a⁻¹ * linJ w J τ c ∈
      (WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹) :=
    fun c => ⟨linJ w J τ c, ⟨c, c.2, rfl⟩, rfl⟩
  let Λβ : Fin (finrank (kJ J) (annK w J)) → K' := fun i => L ⟨_, hmemW' (bA i)⟩
  let Λ : formsΩ w J → K' := fun c => ∑ i, ι (bΩ.repr c i) * Λβ i
  have hΛadd : ∀ c c', Λ (c + c') = Λ c + Λ c' := by
    intro c c'
    simp only [Λ, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  have hΛsmul : ∀ (t : Ω) c, Λ (t • c) = ι t * Λ c := by
    intro t c
    simp only [Λ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hΛzero : Λ 0 = 0 := by simp [Λ]
  have hΛsum : ∀ (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → formsΩ w J),
      Λ (∑ m ∈ s, c m) = ∑ m ∈ s, Λ (c m) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simpa using hΛzero
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hΛadd, ih]
  let pf : (Fin (r + 1) → Ω) → Fin (r + 1) → Ω := fun c => projF w lm J c
  have hpf : ∀ c, pf c ∈ formsΩ w J := fun c => projF_mem hlam hJJ c
  let Φ : MvPolynomial (Fin (r + 1)) Ω →+* K' :=
    MvPolynomial.eval₂Hom ι (fun m => Λ ⟨pf (Pi.single m 1), hpf _⟩)
  have hΦC : ∀ c, Φ (C c) = ι c := fun c => by simp [Φ]
  -- `Φ(ℓ_c) = Λ(c ∘ π_J)`
  have hΦlin : ∀ c, Φ (linPoly c) = Λ ⟨pf c, hpf c⟩ := by
    intro c
    have hc : (⟨pf c, hpf c⟩ : formsΩ w J) =
        ∑ m, c m • (⟨pf (Pi.single m 1), hpf _⟩ : formsΩ w J) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, pf]
      conv_rhs => rw [Finset.sum_congr rfl (fun x _ =>
        (projF_smul (w := w) (lm := lm) J (c x) (Pi.single x 1)).symm)]
      rw [← projF_sum]
      congr 1
      ext j; simp [Pi.single_apply]
    rw [hc, hΛsum]
    simp only [linPoly, map_sum, map_mul, hΦC, hΛsmul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Φ]
  have hΛB : ∀ i, Λ ⟨B' i, hB'mem i⟩ = Λβ i := by
    intro i
    have : (⟨B' i, hB'mem i⟩ : formsΩ w J) = bΩ i := Subtype.ext (hbΩ i).symm
    rw [this]
    simp only [Λ, Basis.repr_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- the places
  let ψof : (F →ₐ[k] Ω) → (FJ J τ →ₐ[kJ J] Ω) := fun σ =>
    if hσ : σ ∈ J then (embEquiv hsym J hτ).symm ⟨τ, hτ⟩ else (embEquiv hsym J hτ).symm ⟨σ, hσ⟩
  have hψof : ∀ σ, σ ∉ J → embJ J τ (ψof σ) = σ := by
    intro σ hσ
    simp only [ψof, dif_neg hσ]
    have := congrArg Subtype.val ((embEquiv hsym J hτ).apply_symm_apply ⟨σ, hσ⟩)
    rw [embEquiv_apply] at this
    exact this
  have hLx : ∀ x : ↥((WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹)),
      ∃ ν : Fin (r + 1) → Ω, Φ (linPoly ν) = L x := by
    intro x
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ annK w J, (x : FJ J τ) = a⁻¹ * linJ w J τ c := by
      obtain ⟨_, ⟨c, hc, rfl⟩, hx⟩ := x.2
      exact ⟨c, hc, hx.symm⟩
    have hxs : x = ∑ i, bA.repr ⟨c, hc⟩ i • (⟨_, hmemW' (bA i)⟩ :
        (WJ w J τ).map (LinearMap.mulLeft (kJ J) a⁻¹)) := by
      apply Subtype.ext
      have hcs : c = ∑ i, bA.repr ⟨c, hc⟩ i • ((bA i : annK w J) : Fin (r + 1) → kJ J) := by
        have := congrArg Subtype.val (bA.sum_repr ⟨c, hc⟩)
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      rw [hcx]
      conv_lhs => rw [hcs]
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.mul_sum,
        mul_smul_comm]
    refine ⟨∑ i, algebraMap (kJ J) Ω (bA.repr ⟨c, hc⟩ i) • B' i, ?_⟩
    simp only [linPoly_sum, linPoly_smul]
    rw [hxs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_mul, hΦC, hΦlin]
    have e : (⟨pf (B' i), hpf _⟩ : formsΩ w J) = ⟨B' i, hB'mem i⟩ :=
      Subtype.ext (projF_of_mem (hB'mem i))
    rw [e, hΛB i, Algebra.smul_def, ← hcomp]
    rfl
  refine ⟨K', inferInstance, k', inferInstance, inferInstance, hK', hdeg, ε, Φ, G,
    fun σ => P (ψof σ), fun σ => (ψof σ (a : FJ J τ))⁻¹, hεs, hΦC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hdegG
  · intro m
    rw [show Φ (X m) = Λ ⟨pf (Pi.single m 1), hpf _⟩ from by simp [Φ]]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : ι (bΩ.repr ⟨pf (Pi.single m 1), hpf _⟩ i) * Λβ i =
        ε (bΩ.repr ⟨pf (Pi.single m 1), hpf _⟩ i) • Λβ i := by
      rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (hLG _)
  · intro σ hσ
    have ha' : (a : FJ J τ) ≠ 0 := ha0
    refine ⟨inv_ne_zero ((map_ne_zero _).mpr ha'), fun m => ?_⟩
    -- values on the basis
    have hβ : ∀ i, Near (P (ψof σ)) ι (Λβ i) ((ψof σ (a : FJ J τ))⁻¹ * lc (B' i) (pts k w σ)) := by
      intro i
      have := hnear (ψof σ) ⟨_, hmemW' (bA i)⟩
      convert this using 1
      show _ = ψof σ (a⁻¹ * linJ w J τ (bA i))
      rw [map_mul, map_inv₀, embJ_linJ, hψof σ hσ]
      rfl
    have hΛnear : ∀ c : formsΩ w J,
        Near (P (ψof σ)) ι (Λ c) ((ψof σ (a : FJ J τ))⁻¹ * lc (c : Fin (r + 1) → Ω) (pts k w σ)) := by
      intro c
      have hc : (c : Fin (r + 1) → Ω) = ∑ i, bΩ.repr c i • B' i := by
        have := congrArg Subtype.val (bΩ.sum_repr c)
        rw [← this, Submodule.coe_sum]
        simp only [Submodule.coe_smul, hbΩ]
      rw [hc, lc_sum_left, Finset.mul_sum]
      refine Near.sum _ fun i _ => ?_
      rw [lc_smul_left, mul_left_comm]
      exact (near_const (bΩ.repr c i)).mul (triv_algebraMap _ ε) (hβ i)
    have := hΛnear ⟨pf (Pi.single m 1), hpf _⟩
    have e : lc (pf (Pi.single m 1)) (pts k w σ) = piJ w lm J (pts k w σ) m := by
      simp only [pf]; rw [lc_projF, lc_single_left]
    rw [e] at this
    simpa [Φ] using this
  · intro p hp
    rw [hΦlin]
    have : (⟨pf (lm p), hpf _⟩ : formsΩ w J) = 0 := Subtype.ext (projF_lam hlam hJJ hp)
    rw [this, hΛzero]
  · -- generation
    refine frac_of_adjoin Φ _ hgen (fun c => ?_) ?_
    · obtain ⟨t, rfl⟩ := hεs c
      exact ⟨C t, hΦC t⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨ν, hν⟩ := hLx x
      exact ⟨_, hν⟩
  · obtain ⟨ν, hν⟩ := hLx ⟨1, h1⟩
    exact ⟨ν, by rw [hν, hL1]⟩

end Level

end Castelnuovo.PtsC
