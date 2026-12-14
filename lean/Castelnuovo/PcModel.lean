import Mathlib

/-!
# Lemma `pc:second`: the free `k[z]`-module `M = k[z] ⊗ P`

Source: `linear_ranges.tex`, Section 2, proof of Lemma `pc:second`: "Use the free module
`M = k[z] ⊗_k P` before imposing any relations. Write `M_i` for its part of degree at most `i`.
Evaluate `z` at `x` and coefficients by `P ⊆ F`."

Model: `M = Fin l → k[z]` through a basis `b` of `P` (`l = dim P`). `M_n` is the part of degree
`≤ n`, `iota : P → M` the constants, `ev : M → F` the evaluation, which satisfies
`ev (g • m) = g(x) · ev m`.

Main tool here: `linIndep_of_top`, independence over `k[z]` from independence of the top
coefficients ("independent over `k[z]` by leading coefficients").
-/

namespace Castelnuovo

open Polynomial Module Submodule

noncomputable section

variable {k : Type*} [Field k] (l : ℕ)

/-- Coefficient arrays as vectors of polynomials of degree `< n`. -/
def degEmb (n : ℕ) : (Fin l → Fin n → k) →ₗ[k] (Fin l → k[X]) :=
  LinearMap.pi fun i =>
    (degreeLT k n).subtype ∘ₗ (degreeLTEquiv k n).symm.toLinearMap ∘ₗ LinearMap.proj i

/-- `M_n`: vectors of polynomials of degree at most `n`. -/
def Mdeg (n : ℕ) : Submodule k (Fin l → k[X]) := LinearMap.range (degEmb l (n + 1))

variable {l}

theorem mem_Mdeg {n : ℕ} {m : Fin l → k[X]} : m ∈ Mdeg l n ↔ ∀ i, (m i).natDegree ≤ n := by
  have key : ∀ f : k[X], f ∈ degreeLT k (n + 1) ↔ f.natDegree ≤ n := by
    intro f
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]
  constructor
  · rintro ⟨c, rfl⟩ i
    exact (key _).1 ((degreeLTEquiv k (n + 1)).symm (c i)).2
  · intro h
    refine ⟨fun i => degreeLTEquiv k (n + 1) ⟨m i, (key _).2 (h i)⟩, ?_⟩
    funext i
    simp [degEmb]

theorem degEmb_injective (n : ℕ) : Function.Injective (degEmb (k := k) l n) := by
  intro c c' h
  funext i
  have := congr_fun h i
  simp only [degEmb, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.proj_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at this
  exact (degreeLTEquiv k n).symm.injective (Subtype.ext this)

theorem finrank_Mdeg (n : ℕ) : finrank k (Mdeg (k := k) l n) = l * (n + 1) := by
  unfold Mdeg
  rw [LinearMap.finrank_range_of_inj (degEmb_injective (n + 1))]
  simp [Module.finrank_pi_fintype]

instance (n : ℕ) : FiniteDimensional k (Mdeg (k := k) l n) := by
  unfold Mdeg; infer_instance

theorem Mdeg_mono {n n' : ℕ} (h : n ≤ n') : Mdeg (k := k) l n ≤ Mdeg l n' := by
  intro m hm
  rw [mem_Mdeg] at hm ⊢
  exact fun i => (hm i).trans h

/-- Multiplication by `z` as a `k`-linear map. -/
def zL : (Fin l → k[X]) →ₗ[k] (Fin l → k[X]) := DistribSMul.toLinearMap k _ (X : k[X])

@[simp] theorem zL_apply (m : Fin l → k[X]) : zL m = (X : k[X]) • m := rfl

theorem X_smul_mem_Mdeg {n : ℕ} {m : Fin l → k[X]} (hm : m ∈ Mdeg l n) :
    (X : k[X]) • m ∈ Mdeg l (n + 1) := by
  rw [mem_Mdeg] at hm ⊢
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc (X * m i).natDegree ≤ (X : k[X]).natDegree + (m i).natDegree := natDegree_mul_le
    _ ≤ 1 + n := add_le_add natDegree_X_le (hm i)
    _ = n + 1 := add_comm _ _

/-- **Independence by leading coefficients.** Vectors of degree `≤ n` whose degree-`n`
coefficient vectors are `k`-independent are `k[z]`-independent. -/
theorem linIndep_of_top {ι : Type*} [Fintype ι] (n : ℕ) (w : ι → Fin l → k[X])
    (hw : ∀ a, w a ∈ Mdeg l n)
    (htop : LinearIndependent k (fun a => fun i => (w a i).coeff n)) :
    LinearIndependent k[X] w := by
  rw [Fintype.linearIndependent_iff]
  have hw' : ∀ a i, (w a i).natDegree ≤ n := fun a => mem_Mdeg.1 (hw a)
  have key : ∀ e : ℕ, ∀ g : ι → k[X], (∀ a, ∀ j, e ≤ j → (g a).coeff j = 0) →
      ∑ a, g a • w a = 0 → ∀ a, g a = 0 := by
    intro e
    induction e with
    | zero =>
      intro g hg _ a
      ext j; simpa using hg a j (Nat.zero_le j)
    | succ e ih =>
      intro g hg hsum
      have hge : ∀ a, (g a).natDegree ≤ e := fun a =>
        natDegree_le_iff_coeff_eq_zero.2 fun j hj => hg a j hj
      -- the coefficient of `z^(e+n)`
      have hrel : ∑ a, (g a).coeff e • (fun i => (w a i).coeff n) = 0 := by
        funext i
        have h1 := congr_fun hsum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
        have h2 := congr_arg (fun f : k[X] => f.coeff (e + n)) h1
        simp only [finsetSum_coeff, coeff_zero] at h2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← h2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_mul_add_eq_of_natDegree_le (hge a) (hw' a i)]
      have hc := (Fintype.linearIndependent_iff.1 htop) _ hrel
      refine ih g (fun a j hj => ?_) hsum
      rcases hj.lt_or_eq with hj | rfl
      · exact coeff_eq_zero_of_natDegree_lt ((hge a).trans_lt hj)
      · exact hc a
  intro g hsum a
  refine key ((Finset.univ.sup fun a => (g a).natDegree) + 1) g (fun a j hj => ?_) hsum a
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hj)
  exact Finset.le_sup (f := fun a => (g a).natDegree) (Finset.mem_univ a)

section Eval

variable {F : Type*} [Field F] [Algebra k F] (x : F) {P : Submodule k F} (b : Basis (Fin l) k P)

/-- The constants: `P → M`. -/
def iota : P →ₗ[k] (Fin l → k[X]) :=
  LinearMap.pi fun i => Algebra.linearMap k k[X] ∘ₗ b.coord i

@[simp] theorem iota_apply (p : P) (i : Fin l) : iota b p i = C (b.repr p i) := rfl

/-- The evaluation `M → F`, `z ↦ x`, coefficients by `P ⊆ F`. -/
def ev : (Fin l → k[X]) →ₗ[k] F :=
  ∑ i : Fin l, LinearMap.mulRight k (b i : F) ∘ₗ (aeval x).toLinearMap ∘ₗ LinearMap.proj i

theorem ev_apply (m : Fin l → k[X]) : ev x b m = ∑ i, aeval x (m i) * (b i : F) := by
  simp [ev]

theorem ev_smul (g : k[X]) (m : Fin l → k[X]) : ev x b (g • m) = aeval x g * ev x b m := by
  simp only [ev_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem ev_iota (p : P) : ev x b (iota b p) = p := by
  rw [ev_apply]
  conv_rhs => rw [← b.sum_repr p]
  simp only [iota_apply, aeval_C, Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]

theorem iota_injective (x : F) : Function.Injective (iota b) := by
  intro p q h
  have := congr_arg (ev x b) h
  rwa [ev_iota, ev_iota, SetLike.coe_eq_coe] at this

/-- The degree-`j` coefficient vector, read back in `P`. -/
def coefP (m : Fin l → k[X]) (j : ℕ) : P := b.equivFun.symm fun i => (m i).coeff j

@[simp] theorem iota_coefP (m : Fin l → k[X]) (j : ℕ) (i : Fin l) :
    iota b (coefP b m j) i = C ((m i).coeff j) := by
  rw [iota_apply, coefP, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem eq_iota_of_mem_Mdeg_zero {m : Fin l → k[X]} (hm : m ∈ Mdeg l 0) :
    m = iota b (coefP b m 0) := by
  funext i
  rw [iota_coefP]
  exact eq_C_of_natDegree_le_zero (mem_Mdeg.1 hm i)

theorem eq_of_mem_Mdeg_one {m : Fin l → k[X]} (hm : m ∈ Mdeg l 1) :
    m = iota b (coefP b m 0) + (X : k[X]) • iota b (coefP b m 1) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, iota_coefP]
  have := eq_X_add_C_of_natDegree_le_one (mem_Mdeg.1 hm i)
  rw [this]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_zero, coeff_X_zero, coeff_C,
    mul_one, mul_zero, add_zero, zero_add]
  norm_num
  ring

theorem iota_mem_Mdeg_zero (p : P) : iota b p ∈ Mdeg l 0 := by
  rw [mem_Mdeg]; intro i; simp

/-- `M_1 = P + zP`. -/
theorem Mdeg_one_le : Mdeg l 1 ≤ LinearMap.range (iota b) ⊔ (LinearMap.range (iota b)).map zL := by
  intro m hm
  rw [eq_of_mem_Mdeg_one b hm]
  exact add_mem (mem_sup_left ⟨_, rfl⟩) (mem_sup_right ⟨_, ⟨_, rfl⟩, rfl⟩)

/-- `R_n`: relations of degree at most `n`. -/
def Rel (n : ℕ) : Submodule k (Fin l → k[X]) := Mdeg l n ⊓ LinearMap.ker (ev x b)

/-- `U_n = ev(M_n) = P + xP + ⋯ + xⁿP`. -/
def Upow (n : ℕ) : Submodule k F := (Mdeg l n).map (ev x b)

theorem finrank_Rel_add (n : ℕ) :
    finrank k (Rel x b n) + finrank k (Upow x b n) = l * (n + 1) := by
  set f := (ev x b).domRestrict (Mdeg l n)
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_Mdeg] at h
  have e1 : finrank k (LinearMap.range f) = finrank k (Upow x b n) := by
    rw [LinearMap.range_domRestrict]; rfl
  have e2 : finrank k (LinearMap.ker f) = finrank k (Rel x b n) := by
    have hmap : (LinearMap.ker f).map (Mdeg l n).subtype = Rel x b n := by
      ext m
      simp only [mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply, subtype_apply, Rel,
        mem_inf]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, h1⟩, h2, rfl⟩
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

/-- No nonzero constant relation. -/
theorem Rel_inf_Mdeg_zero {m : Fin l → k[X]} (hm : m ∈ Rel x b 1) (h0 : m ∈ Mdeg l 0) :
    m = 0 := by
  have h := eq_iota_of_mem_Mdeg_zero b h0
  have hev : ev x b m = 0 := hm.2
  rw [h, ev_iota] at hev
  rw [h, (show coefP b m 0 = 0 from Subtype.ext hev), map_zero]

end Eval

end

end Castelnuovo
