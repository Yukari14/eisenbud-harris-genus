import Mathlib

/-!
# The first multiplier restriction (Lemma `pc:first`)

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Section 2, Lemma `pc:first`.

Let `A` be a finite-dimensional commutative `K`-algebra (in the paper `A = F`, a field of
degree `N` over `k`), `T ≤ A` a subspace containing `1` and `x`. Then there is `S ≤ T`
containing `1, x` such that, with `P = S T`,

  `S P = P + x P`  and  `codim_T S + dim P ≤ dim T²`.

The paper writes the second condition as `codim_T S + dim P − dim(T + xT) ≤ e` with
`e = dim T² − dim(T + xT)`; both sides differ by `dim(T + xT)`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open Submodule Module

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Left kernel of the pairing `(u, w) ↦ φ(u w)` on `S × P`. -/
def leftKer (S P : Submodule K A) (φ : A →ₗ[K] K) : Submodule K A where
  carrier := {u | u ∈ S ∧ ∀ w ∈ P, φ (u * w) = 0}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨add_mem hu hv, fun w hw => by rw [add_mul, map_add, hu' w hw, hv' w hw, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun w _ => by simp⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨smul_mem _ c hu, fun w hw => by rw [smul_mul_assoc, map_smul, hu' w hw, smul_zero]⟩

theorem mem_leftKer {S P : Submodule K A} {φ : A →ₗ[K] K} {u : A} :
    u ∈ leftKer S P φ ↔ u ∈ S ∧ ∀ w ∈ P, φ (u * w) = 0 := Iff.rfl

theorem leftKer_le (S P : Submodule K A) (φ : A →ₗ[K] K) : leftKer S P φ ≤ S :=
  fun _ hu => hu.1

/-- `φ` vanishes on a product `S P` as soon as it vanishes on all `s p`. -/
theorem vanish_on_mul {S P : Submodule K A} {φ : A →ₗ[K] K}
    (h : ∀ s ∈ S, ∀ p ∈ P, φ (s * p) = 0) {y : A} (hy : y ∈ S * P) : φ y = 0 := by
  refine Submodule.mul_induction_on (C := fun y => φ y = 0) hy h ?_
  intro x y hx hy
  show φ (x + y) = 0
  rw [map_add, hx, hy, add_zero]

section Rank

variable [FiniteDimensional K A]

/-- The pairing `S → P^∨`, `s ↦ (w ↦ φ(s w))`. -/
def pairingOn (S P : Submodule K A) (φ : A →ₗ[K] K) : S →ₗ[K] Dual K P :=
  LinearMap.mk₂ K (fun (u : S) (z : P) => φ ((u : A) * (z : A)))
    (fun u u' z => by simp [add_mul])
    (fun c u z => by simp)
    (fun u z z' => by simp [mul_add])
    (fun c u z => by simp)

/-- **Rank lemma.** If `Q ≤ P` lies in the right kernel of `(s, w) ↦ φ(s w)` on `S × P`, then
`dim Q + dim S ≤ dim P + dim S₁`, where `S₁` is the left kernel. -/
theorem pairing_rank {S P Q : Submodule K A} (φ : A →ₗ[K] K) (hQP : Q ≤ P)
    (hQ : ∀ s ∈ S, ∀ q ∈ Q, φ (s * q) = 0) :
    finrank K Q + finrank K S ≤ finrank K P + finrank K (leftKer S P φ) := by
  set β := pairingOn S P φ
  have hS : (LinearMap.ker β).map S.subtype = leftKer S P φ := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2, fun z hz => ?_⟩
      have := LinearMap.congr_fun hv ⟨z, hz⟩
      simpa [β, pairingOn] using this
    · rintro ⟨huS, hu0⟩
      refine ⟨⟨u, huS⟩, ?_, rfl⟩
      ext z
      simpa [β, pairingOn] using hu0 z z.2
  have hSrank : finrank K (leftKer S P φ) = finrank K (LinearMap.ker β) := by
    rw [← hS, Submodule.finrank_map_subtype_eq]
  have hflip : β.flip = β.dualMap ∘ₗ (Module.evalEquiv K P).toLinearMap := by
    ext z u
    rfl
  have hrange : finrank K (LinearMap.range β.flip) = finrank K (LinearMap.range β) := by
    rw [hflip, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hQker : Q ≤ (LinearMap.ker β.flip).map P.subtype := by
    intro z hz
    refine ⟨⟨z, hQP hz⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext u
    exact hQ u u.2 z hz
  have h1 := Submodule.finrank_mono hQker
  rw [Submodule.finrank_map_subtype_eq] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker β
  have h3 := LinearMap.finrank_range_add_finrank_ker β.flip
  omega

/-- `P + x P` as a subspace. -/
def addMulLeft (P : Submodule K A) (x : A) : Submodule K A :=
  P ⊔ P.map (LinearMap.mulLeft K x)

theorem addMulLeft_le_mul {S P : Submodule K A} {x : A} (h1 : (1 : A) ∈ S) (hx : x ∈ S) :
    addMulLeft P x ≤ S * P := by
  refine sup_le ?_ ?_
  · intro w hw
    simpa using mul_mem_mul h1 hw
  · rintro _ ⟨w, hw, rfl⟩
    exact mul_mem_mul hx hw

/-- One step of the iteration. -/
theorem pencil_step {T S : Submodule K A} {x : A}
    (h1 : (1 : A) ∈ S) (hx : x ∈ S) (hne : S * (S * T) ≠ addMulLeft (S * T) x) :
    ∃ S₁ : Submodule K A, S₁ < S ∧ (1 : A) ∈ S₁ ∧ x ∈ S₁ ∧
      finrank K (S₁ * T) + finrank K S ≤ finrank K (S * T) + finrank K S₁ := by
  set P := S * T
  have hlt : addMulLeft P x < S * P := lt_of_le_of_ne (addMulLeft_le_mul h1 hx) (Ne.symm hne)
  obtain ⟨v, hvSP, hvnot⟩ := SetLike.exists_of_lt hlt
  obtain ⟨φ, hφv, hφker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvnot inferInstance
  have hφ : ∀ y ∈ addMulLeft P x, φ y = 0 := by
    intro y hy
    have : φ y ∈ (addMulLeft P x).map φ := ⟨y, hy, rfl⟩
    rw [hφker, Submodule.mem_bot] at this
    exact this
  have hP : ∀ w ∈ P, φ w = 0 := fun w hw => hφ w (le_sup_left (a := P) hw)
  have hxP : ∀ w ∈ P, φ (x * w) = 0 := fun w hw =>
    hφ _ (le_sup_right (a := P) ⟨w, hw, rfl⟩)
  set S₁ := leftKer S P φ
  have h1S₁ : (1 : A) ∈ S₁ := ⟨h1, fun w hw => by rw [one_mul]; exact hP w hw⟩
  have hxS₁ : x ∈ S₁ := ⟨hx, hxP⟩
  have hS₁ne : S₁ ≠ S := by
    intro hEq
    apply hφv
    refine vanish_on_mul (fun s hs p hp => ?_) hvSP
    rw [← hEq] at hs
    exact hs.2 p hp
  have hS₁lt : S₁ < S := lt_of_le_of_ne (leftKer_le S P φ) hS₁ne
  refine ⟨S₁, hS₁lt, h1S₁, hxS₁, ?_⟩
  have hQP : S₁ * T ≤ P := mul_le_mul' (leftKer_le S P φ) le_rfl
  have hQ : ∀ s ∈ S, ∀ q ∈ S₁ * T, φ (s * q) = 0 := by
    intro s hs q hq
    refine Submodule.mul_induction_on (C := fun q => φ (s * q) = 0) hq ?_ ?_
    · intro m hm t ht
      have : s * (m * t) = m * (s * t) := by ring
      rw [this]
      exact hm.2 _ (mul_mem_mul hs ht)
    · intro y z hy hz
      show φ (s * (y + z)) = 0
      rw [mul_add, map_add, hy, hz, add_zero]
  exact pairing_rank φ hQP hQ

/-- The conclusion of Lemma `pc:first` for a given `S`. -/
def PencilClosed (T S : Submodule K A) (x : A) : Prop :=
  S ≤ T ∧ (1 : A) ∈ S ∧ x ∈ S ∧ S * (S * T) = addMulLeft (S * T) x ∧
    finrank K (S * T) + finrank K T ≤ finrank K (T * T) + finrank K S

theorem pencil_closure_aux (T : Submodule K A) (x : A) :
    ∀ n, ∀ S : Submodule K A, finrank K S = n → S ≤ T → (1 : A) ∈ S → x ∈ S →
      finrank K (S * T) + finrank K T ≤ finrank K (T * T) + finrank K S →
      ∃ S', PencilClosed T S' x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hST h1 hx hinv
    by_cases hc : S * (S * T) = addMulLeft (S * T) x
    · exact ⟨S, hST, h1, hx, hc, hinv⟩
    · obtain ⟨S₁, hlt, h1', hx', hrank⟩ := pencil_step (T := T) h1 hx hc
      have hdim : finrank K S₁ < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
      refine ih _ hdim S₁ rfl (le_trans hlt.le hST) h1' hx' ?_
      omega

/-- **Lemma `pc:first`.** For `1, x ∈ T` there is `S ≤ T` containing `1, x` with
`S (S T) = S T + x (S T)` and `codim_T S + dim(S T) ≤ dim T²`. -/
theorem pencil_closure (T : Submodule K A) {x : A} (h1 : (1 : A) ∈ T) (hx : x ∈ T) :
    ∃ S, PencilClosed T S x :=
  pencil_closure_aux T x _ T rfl le_rfl h1 hx le_rfl

end Rank

end Castelnuovo
