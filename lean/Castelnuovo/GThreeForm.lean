import Castelnuovo.QTanBasic

/-!
# §4 of the genus paper (`secC_three.tex`): linear algebra for the quartic relation

* `tr f = ∑ f(p)`; `orth μ A = A^{⊥_μ}` for the form `⟨f, g⟩ = ∑ μ f g`, so `⟨f, g⟩ = tr (μ f g)`.
* `rank_count`: the counting step of Lemma `three-la`(a),(b): if a bilinear pairing `A × C → L`
  kills `A × C'`, the left kernel has codimension at most `dim C - dim C'` in `A`.
* `codim_comap`: `codim_A (A ∩ f⁻¹N) ≤ dim (f A + N) - dim N`.
* `fval W U = dim U - dim WU` (the function `m` of the paper, up to the constant `y - w`), its
  supermodularity, and a smallest maximizer on `{U | W ≤ U ≤ V}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Castelnuovo.GThree

open Module Castelnuovo.Q

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- `tr f = ∑_p f(p)`. -/
def tr (f : Γ → L) : L := ∑ q, f q

/-- `A^{⊥_μ} = μ⁻¹ A^⊥`. -/
def orth (μ : Γ → L) (A : Submodule L (Γ → L)) : Submodule L (Γ → L) :=
  (perp A).comap (LinearMap.mulLeft L μ)

theorem mem_orth {μ f : Γ → L} {A : Submodule L (Γ → L)} :
    f ∈ orth μ A ↔ ∀ a ∈ A, tr (μ * f * a) = 0 := Iff.rfl

theorem orth_anti (μ : Γ → L) {A B : Submodule L (Γ → L)} (h : A ≤ B) : orth μ B ≤ orth μ A :=
  fun _ hf a ha => hf a (h ha)

theorem finrank_orth {μ : Γ → L} (hμ : ∀ p, μ p ≠ 0) (A : Submodule L (Γ → L)) :
    finrank L (orth μ A) + finrank L A = Fintype.card Γ := by
  let e : (Γ → L) ≃ₗ[L] (Γ → L) := LinearEquiv.ofLinear (LinearMap.mulLeft L μ)
    (LinearMap.mulLeft L μ⁻¹)
    (LinearMap.ext fun f => funext fun q => by simp [hμ q])
    (LinearMap.ext fun f => funext fun q => by simp [hμ q])
  have h1 : orth μ A = (perp A).comap (e : (Γ → L) →ₗ[L] (Γ → L)) := rfl
  rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_perp]
  have := Submodule.finrank_le A
  rw [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- The pairing `u, c ↦ tr (μ (e u) c)`. -/
noncomputable def β (μ e : Γ → L) : (Γ → L) →ₗ[L] Module.Dual L (Γ → L) :=
  dotL ∘ₗ LinearMap.mulLeft L (μ * e)

theorem β_apply (μ e u c : Γ → L) : β μ e u c = tr (μ * (e * u) * c) := by
  simp only [β, LinearMap.comp_apply, LinearMap.mulLeft_apply, dotL_apply, tr, Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The left kernel `{u | tr (μ (e u) C) = 0}`. -/
noncomputable def Kx (μ e : Γ → L) (C : Submodule L (Γ → L)) : Submodule L (Γ → L) :=
  C.dualAnnihilator.comap (β μ e)

theorem mem_Kx {μ e u : Γ → L} {C : Submodule L (Γ → L)} :
    u ∈ Kx μ e C ↔ ∀ c ∈ C, tr (μ * (e * u) * c) = 0 := by
  simp only [Kx, Submodule.mem_comap, Submodule.mem_dualAnnihilator, β_apply]

/-- **Counting step** of Lemma `three-la`. -/
theorem rank_count (A C C' : Submodule L (Γ → L)) (hC' : C' ≤ C)
    (b : (Γ → L) →ₗ[L] Module.Dual L (Γ → L)) (hb : ∀ a ∈ A, ∀ c ∈ C', b a c = 0) :
    finrank L A + finrank L C' ≤ finrank L ↥(A ⊓ C.dualAnnihilator.comap b) + finrank L C := by
  let φ : A →ₗ[L] Module.Dual L C := C.subtype.dualMap ∘ₗ b ∘ₗ A.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank L (LinearMap.ker φ) ≤ finrank L ↥(A ⊓ C.dualAnnihilator.comap b) := by
    rw [← Submodule.finrank_map_subtype_eq A]
    refine Submodule.finrank_mono fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    refine ⟨v.2, Submodule.mem_comap.2 ((Submodule.mem_dualAnnihilator _).2 fun c hc => ?_)⟩
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hv) ⟨c, hc⟩
    simpa [φ] using this
  let N : Submodule L C := C'.comap C.subtype
  have h3 : LinearMap.range φ ≤ N.dualAnnihilator := by
    rintro _ ⟨a, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).2 fun c hc => ?_
    simpa [φ] using hb a a.2 c hc
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  have h5 : finrank L N = finrank L C' := (Submodule.comapSubtypeEquivOfLe hC').finrank_eq
  have h6 := Submodule.finrank_mono h3
  omega

theorem finrank_map_add_inf_ker (X : Submodule L (Γ → L)) (f : (Γ → L) →ₗ[L] (Γ → L)) :
    finrank L ↥(X.map f) + finrank L ↥(X ⊓ LinearMap.ker f) = finrank L X := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-- `codim_A (A ∩ f⁻¹ N) ≤ dim (f A + N) - dim N`. -/
theorem codim_comap (A N : Submodule L (Γ → L)) (f : (Γ → L) →ₗ[L] (Γ → L)) :
    finrank L A + finrank L N ≤ finrank L ↥(A ⊓ N.comap f) + finrank L ↥(A.map f ⊔ N) := by
  have h1 := finrank_map_add_inf_ker A f
  have h2 := finrank_map_add_inf_ker (A ⊓ N.comap f) f
  have hk : A ⊓ N.comap f ⊓ LinearMap.ker f = A ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, by rw [h']; exact N.zero_mem⟩, h'⟩
  have hm : (A ⊓ N.comap f).map f = A.map f ⊓ N := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
    constructor
    · rintro ⟨x, ⟨hx, hxN⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxN⟩
    · rintro ⟨⟨x, hx, rfl⟩, hN⟩; exact ⟨x, ⟨hx, hN⟩, rfl⟩
  rw [hk, hm] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (A.map f) N
  omega

/-! ### The function `m` and its smallest maximizer -/

/-- `fval W U = dim U - dim WU` (the paper's `m`, shifted by the constant `y - w`). -/
noncomputable def fval (W U : Submodule L (Γ → L)) : ℤ := finrank L U - finrank L ↥(W * U)

theorem supermod (W U U' : Submodule L (Γ → L)) :
    fval W U + fval W U' ≤ fval W (U ⊔ U') + fval W (U ⊓ U') := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (W * U) (W * U')
  have h3 : finrank L ↥(W * (U ⊓ U')) ≤ finrank L ↥(W * U ⊓ W * U') :=
    Submodule.finrank_mono (le_inf (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (inf_le_left (a := U) hb))
      (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (inf_le_right (b := U') hb)))
  have h4 : W * (U ⊔ U') = W * U ⊔ W * U' := Submodule.mul_sup W U U'
  simp only [fval]
  rw [h4]
  omega

theorem fval_le_card (W U : Submodule L (Γ → L)) : fval W U ≤ Fintype.card Γ := by
  have := Submodule.finrank_le U
  rw [Module.finrank_fintype_fun_eq_card] at this
  simp only [fval]; omega

theorem neg_card_le_fval (W U : Submodule L (Γ → L)) : -(Fintype.card Γ : ℤ) ≤ fval W U := by
  have := Submodule.finrank_le (W * U)
  rw [Module.finrank_fintype_fun_eq_card] at this
  simp only [fval]; omega

/-- **A smallest maximizer** of `fval W` on `{U | W ≤ U ≤ V}`. -/
theorem exists_min_max (W V : Submodule L (Γ → L)) (hWV : W ≤ V) :
    ∃ U₀ : Submodule L (Γ → L), (W ≤ U₀ ∧ U₀ ≤ V) ∧
      (∀ U, W ≤ U → U ≤ V → fval W U ≤ fval W U₀) ∧
      (∀ U, W ≤ U → U ≤ V → fval W U₀ ≤ fval W U → U₀ ≤ U) := by
  classical
  obtain ⟨M, ⟨U₁, hU₁, rfl⟩, hM⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ U, (W ≤ U ∧ U ≤ V) ∧ fval W U = z)
    ⟨Fintype.card Γ, fun z ⟨U, _, hz⟩ => hz ▸ fval_le_card W U⟩ ⟨_, W, ⟨le_rfl, hWV⟩, rfl⟩
  have hex : ∃ n, ∃ U, (W ≤ U ∧ U ≤ V) ∧ fval W U = fval W U₁ ∧ finrank L U = n :=
    ⟨_, U₁, hU₁, rfl, rfl⟩
  obtain ⟨U₀, hU₀, hf₀, hn₀⟩ := Nat.find_spec hex
  have hmin := fun n => Nat.find_min' hex (m := n)
  have hmax : ∀ U, W ≤ U → U ≤ V → fval W U ≤ fval W U₀ := fun U h1 h2 =>
    hf₀ ▸ hM _ ⟨U, ⟨h1, h2⟩, rfl⟩
  refine ⟨U₀, hU₀, hmax, fun U h1 h2 hle => ?_⟩
  have hinf : W ≤ U₀ ⊓ U ∧ U₀ ⊓ U ≤ V := ⟨le_inf hU₀.1 h1, inf_le_left.trans hU₀.2⟩
  have hsup := hmax (U₀ ⊔ U) (h1.trans le_sup_right) (sup_le hU₀.2 h2)
  have hsm := supermod W U₀ U
  have hi := hmax _ hinf.1 hinf.2
  have heq : fval W (U₀ ⊓ U) = fval W U₁ := by rw [← hf₀]; omega
  have hk := hmin _ ⟨U₀ ⊓ U, hinf, heq, rfl⟩
  rw [← hn₀] at hk
  have := Submodule.eq_of_le_of_finrank_le inf_le_left hk
  rw [← this]; exact inf_le_right

end Castelnuovo.GThree
