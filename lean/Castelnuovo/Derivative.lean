import Mathlib

/-!
# The derivative step in the Eisenbud–Harris argument

Source: an earlier draft of the paper (`paper/eh_large_ranges.tex`; section names refer to that draft), Section 4, equation (differ):

  S² ∩ (aW + bW) = aS + bS.

Setting. `A` is a commutative `K`-algebra (in the application `A = Fin d → K`, coordinatewise
product, where `K` is a purely transcendental extension carrying the generic coefficients of
`a` and `b`). `W` is a `K`-submodule of `A`, `φ` a linear functional, and
`S = {u ∈ W | φ(u · W²) = 0}`. The derivatives are additive maps `A → A` obeying the Leibniz
rule; they need not be `K`-linear (they differentiate the scalars). For every `e ∈ W` we assume
one derivative sending `a ↦ e`, `b ↦ 0`, and one sending `a ↦ 0`, `b ↦ e`, both preserving `W`.
In the application these are `K`-combinations of the partial derivatives in the coefficients
of `a` and `b`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo

open Submodule

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- An additive map satisfying the Leibniz rule. -/
def IsLeibniz (D : A →+ A) : Prop := ∀ x y : A, D (x * y) = D x * y + x * D y

/-- Derivatives of `S²` land in `S·W` when `S ≤ W` and `D` preserves `W`. -/
theorem deriv_mem_of_mem_sq {S W : Submodule K A} (hSW : S ≤ W) {D : A →+ A}
    (hD : IsLeibniz D) (hDW : ∀ w ∈ W, D w ∈ W) {x : A} (hx : x ∈ S * S) :
    D x ∈ S * W := by
  refine Submodule.mul_induction_on (C := fun y => D y ∈ S * W) hx ?_ ?_
  · intro m hm n hn
    show D (m * n) ∈ S * W
    rw [hD]
    refine add_mem ?_ (mul_mem_mul hm (hDW n (hSW hn)))
    rw [mul_comm (D m) n]
    exact mul_mem_mul hn (hDW m (hSW hm))
  · intro x y hx hy
    show D (x + y) ∈ S * W
    rw [map_add]; exact add_mem hx hy

/-- One differentiation: if `x = a p + b q ∈ S²` and `D a = e`, `D b = 0`, then `e p ∈ S W`. -/
theorem mul_mem_of_deriv {S W : Submodule K A} (hSW : S ≤ W) {a b p q e x : A}
    (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ W) (hq : q ∈ W)
    (hx : x ∈ S * S) (hxe : x = a * p + b * q)
    {D : A →+ A} (hD : IsLeibniz D) (hDW : ∀ w ∈ W, D w ∈ W) (hDa : D a = e) (hDb : D b = 0) :
    e * p ∈ S * W := by
  have h1 := deriv_mem_of_mem_sq hSW hD hDW hx
  have h2 : a * D p ∈ S * W := mul_mem_mul ha (hDW p hp)
  have h3 : b * D q ∈ S * W := mul_mem_mul hb (hDW q hq)
  have key : e * p = D x - a * D p - b * D q := by
    rw [hxe, map_add, hD, hD, hDa, hDb]; ring
  rw [key]
  exact sub_mem (sub_mem h1 h2) h3

/-- `φ` vanishes on `S · W²` when every `u ∈ S` satisfies `φ(u · W²) = 0`. -/
theorem phi_vanish {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hS : ∀ u ∈ S, ∀ z ∈ W * W, φ (u * z) = 0) {y : A} (hy : y ∈ S * (W * W)) : φ y = 0 := by
  refine Submodule.mul_induction_on (C := fun y => φ y = 0) hy ?_ ?_
  · intro m hm n hn
    exact hS m hm n hn
  · intro x y hx hy
    show φ (x + y) = 0
    rw [map_add, hx, hy, add_zero]

/-- If `e p ∈ S W` for every `e ∈ W`, then `p ∈ S`. -/
theorem mem_S_of_forall {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    {p : A} (hp : p ∈ W) (hall : ∀ e ∈ W, e * p ∈ S * W) : p ∈ S := by
  rw [hSdef]
  refine ⟨hp, fun z hz => ?_⟩
  have hS : ∀ u ∈ S, ∀ z ∈ W * W, φ (u * z) = 0 := fun u hu => ((hSdef u).1 hu).2
  refine Submodule.mul_induction_on (C := fun z => φ (p * z) = 0) hz ?_ ?_
  · intro m hm n hn
    have hm' : p * m ∈ S * W := by rw [mul_comm p m]; exact hall m hm
    have : p * (m * n) ∈ S * (W * W) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_mem_mul hm' hn
    exact phi_vanish hS this
  · intro x y hx hy
    show φ (p * (x + y)) = 0
    rw [mul_add, map_add, hx, hy, add_zero]

/-- **The derivative step.** If `x ∈ S²` and `x = a p + b q` with `p, q ∈ W`, then `p, q ∈ S`. -/
theorem derivative_step {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (hDa : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ w ∈ W, D w ∈ W) ∧ D a = e ∧ D b = 0)
    (hDb : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ w ∈ W, D w ∈ W) ∧ D a = 0 ∧ D b = e)
    {x p q : A} (hx : x ∈ S * S) (hp : p ∈ W) (hq : q ∈ W) (hxe : x = a * p + b * q) :
    p ∈ S ∧ q ∈ S := by
  have hSW : S ≤ W := fun u hu => ((hSdef u).1 hu).1
  constructor
  · refine mem_S_of_forall hSdef hp fun e he => ?_
    obtain ⟨D, hD, hDW, h1, h2⟩ := hDa e he
    exact mul_mem_of_deriv hSW ha hb hp hq hx hxe hD hDW h1 h2
  · refine mem_S_of_forall hSdef hq fun e he => ?_
    obtain ⟨D, hD, hDW, h1, h2⟩ := hDb e he
    have hxe' : x = b * q + a * p := by rw [hxe, add_comm]
    exact mul_mem_of_deriv hSW hb ha hq hp hx hxe' hD hDW h2 h1

/-- The identity `S² ∩ (aW + bW) = aS + bS`, in elementwise form: every element of `S²`
that has the shape `a p + b q` with `p, q ∈ W` already has that shape with `p, q ∈ S`. -/
theorem sq_inf_pencil {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (hDa : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ w ∈ W, D w ∈ W) ∧ D a = e ∧ D b = 0)
    (hDb : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ w ∈ W, D w ∈ W) ∧ D a = 0 ∧ D b = e)
    {x : A} (hx : x ∈ S * S) (hpen : ∃ p ∈ W, ∃ q ∈ W, x = a * p + b * q) :
    ∃ p ∈ S, ∃ q ∈ S, x = a * p + b * q := by
  obtain ⟨p, hp, q, hq, hxe⟩ := hpen
  obtain ⟨hpS, hqS⟩ := derivative_step hSdef ha hb hDa hDb hx hp hq hxe
  exact ⟨p, hpS, q, hqS, hxe⟩

/-! ## Dimension counts: the excess drops by at least the codimension

Source: the paragraph after (differ) in `linear_ranges.tex`, Section 4. With `dim W = r + 1`,
`dim W² = 2r + 1 + γ`, `c = dim W − dim S`, `dim SW = 2r + 1 + λ`, the two theorems below give
`λ ≤ γ − c` and, when the pencil has maximal rank `2 dim W − 1` on `W`,
`dim S² ≤ 2 dim S − 1 + λ`. -/

section Dimension

open Module

variable [FiniteDimensional K A]

/-- The pencil map `(x, y) ↦ a x + b y` on `V × V`. -/
def pencil (a b : A) (V : Submodule K A) : V × V →ₗ[K] A :=
  ((LinearMap.mulLeft K a).comp V.subtype).coprod ((LinearMap.mulLeft K b).comp V.subtype)

theorem pencil_apply (a b : A) (V : Submodule K A) (x y : V) :
    pencil a b V (x, y) = a * x + b * y := rfl

theorem mem_range_pencil {a b : A} {V : Submodule K A} {x : A} :
    x ∈ LinearMap.range (pencil a b V) ↔ ∃ p ∈ V, ∃ q ∈ V, x = a * p + b * q := by
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    exact ⟨p, p.2, q, q.2, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩

/-- On `S ∋ a, b` the pencil has rank at most `2 dim S − 1`: its kernel contains `(b, −a)`. -/
theorem finrank_pencil_le {S : Submodule K A} {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ 0) :
    finrank K (LinearMap.range (pencil a b S)) + 1 ≤ 2 * finrank K S := by
  set v : S × S := (⟨b, hb⟩, ⟨-a, neg_mem ha⟩)
  have hv : v ∈ LinearMap.ker (pencil a b S) := by
    rw [LinearMap.mem_ker]
    show a * b + b * (-a) = 0
    ring
  have hpos : 0 < finrank K (LinearMap.ker (pencil a b S)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have hbot := Submodule.finrank_eq_zero.mp h0
    have : v = 0 := by
      have := hv
      rw [hbot, Submodule.mem_bot] at this
      exact this
    have hsnd : (-a : A) = 0 := congrArg (fun w : S × S => ((w.2 : S) : A)) this
    exact hab (neg_eq_zero.mp hsnd)
  have hrn := LinearMap.finrank_range_add_finrank_ker (pencil a b S)
  rw [Module.finrank_prod] at hrn
  omega

/-- **Excess descent, part 1.** `dim S² + dim(aW + bW) + 1 ≤ dim SW + 2 dim S`.
With maximal pencil rank `dim(aW + bW) = 2 dim W − 1` this is `dim S² ≤ 2 dim S − 1 + λ`. -/
theorem excess_descent {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0)
    {a b : A} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ 0)
    (hDa : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ w ∈ W, D w ∈ W) ∧ D a = e ∧ D b = 0)
    (hDb : ∀ e ∈ W, ∃ D : A →+ A, IsLeibniz D ∧ (∀ w ∈ W, D w ∈ W) ∧ D a = 0 ∧ D b = e) :
    finrank K (S * S) + finrank K (LinearMap.range (pencil a b W)) + 1 ≤
      finrank K (S * W) + 2 * finrank K S := by
  have hSW : S ≤ W := fun u hu => ((hSdef u).1 hu).1
  set P := LinearMap.range (pencil a b W)
  set Q := LinearMap.range (pencil a b S)
  have hinf : S * S ⊓ P ≤ Q := by
    rintro x ⟨hx, hxP⟩
    obtain ⟨p, hp, q, hq, hxe⟩ := mem_range_pencil.1 hxP
    exact mem_range_pencil.2 (sq_inf_pencil hSdef ha hb hDa hDb hx ⟨p, hp, q, hq, hxe⟩)
  have hsup : S * S ⊔ P ≤ S * W := by
    refine sup_le (mul_le_mul' le_rfl hSW) ?_
    intro x hxP
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_range_pencil.1 hxP
    exact add_mem (mul_mem_mul ha hp) (mul_mem_mul hb hq)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S * S) P
  have h2 := Submodule.finrank_mono hsup
  have h3 := Submodule.finrank_mono hinf
  have h4 : finrank K Q + 1 ≤ 2 * finrank K S := finrank_pencil_le ha hb hab
  omega

/-- The pairing `(u, z) ↦ φ(u z)` on `W × W²`. -/
def pairing (W : Submodule K A) (φ : A →ₗ[K] K) : W →ₗ[K] Dual K ↥(W * W) :=
  LinearMap.mk₂ K (fun (u : W) (z : ↥(W * W)) => φ ((u : A) * (z : A)))
    (fun u u' z => by simp [add_mul])
    (fun c u z => by simp)
    (fun u z z' => by simp [mul_add])
    (fun c u z => by simp)

/-- **Excess descent, part 2.** `dim SW + dim W ≤ dim W² + dim S`, i.e. `λ ≤ γ − c`.
The space `SW` lies in the right kernel of the pairing, whose codimension in `W²` equals the
rank of the pairing, which is `dim W − dim S`. -/
theorem codim_bound {S W : Submodule K A} {φ : A →ₗ[K] K}
    (hSdef : ∀ u, u ∈ S ↔ u ∈ W ∧ ∀ z ∈ W * W, φ (u * z) = 0) :
    finrank K (S * W) + finrank K W ≤ finrank K (W * W) + finrank K S := by
  have hSW : S ≤ W := fun u hu => ((hSdef u).1 hu).1
  set β := pairing W φ
  -- `S` is the image of the left kernel.
  have hS : (LinearMap.ker β).map W.subtype = S := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine (hSdef _).2 ⟨v.2, fun z hz => ?_⟩
      have := LinearMap.congr_fun hv ⟨z, hz⟩
      simpa [β, pairing] using this
    · intro hu
      obtain ⟨huW, hu0⟩ := (hSdef u).1 hu
      refine ⟨⟨u, huW⟩, ?_, rfl⟩
      ext z
      simpa [β, pairing] using hu0 z z.2
  have hSrank : finrank K S = finrank K (LinearMap.ker β) := by
    rw [← hS, Submodule.finrank_map_subtype_eq]
  -- the flip has the same rank as `β`.
  have hflip : β.flip = β.dualMap ∘ₗ (Module.evalEquiv K ↥(W * W)).toLinearMap := by
    ext z u
    rfl
  have hrange : finrank K (LinearMap.range β.flip) = finrank K (LinearMap.range β) := by
    rw [hflip, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  -- `SW` lies in the image of the right kernel.
  have hSWker : S * W ≤ (LinearMap.ker β.flip).map (W * W).subtype := by
    intro z hz
    have hzW : z ∈ W * W := mul_le_mul' hSW le_rfl hz
    refine ⟨⟨z, hzW⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext u
    show φ ((u : A) * z) = 0
    refine Submodule.mul_induction_on (C := fun y => φ ((u : A) * y) = 0) hz ?_ ?_
    · intro m hm n hn
      have : (u : A) * (m * n) = m * ((u : A) * n) := by ring
      rw [this]
      exact ((hSdef m).1 hm).2 _ (mul_mem_mul u.2 hn)
    · intro x y hx hy
      show φ ((u : A) * (x + y)) = 0
      rw [mul_add, map_add, hx, hy, add_zero]
  have h1 := Submodule.finrank_mono hSWker
  rw [Submodule.finrank_map_subtype_eq] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker β
  have h3 := LinearMap.finrank_range_add_finrank_ker β.flip
  omega

end Dimension

end Castelnuovo
