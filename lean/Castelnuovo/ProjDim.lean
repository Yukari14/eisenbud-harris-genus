import Mathlib

/-!
# The projective dimension theorem for bilinear maps

Source: `linear_ranges.tex`, Section 4, proof of Lemma `enlarge`: a bilinear map
`S × (W/A) → SW/SA` without nontrivial zero has image spanning at least `s + dim W − dim A − 1`
dimensions, "the projective dimension theorem applied to the kernel and the Segre variety".

Statement here: over an algebraically closed field, `p` bilinear forms on `k^m × k^n` with
`p ≤ m + n − 2` have a common zero `(x, y)` with `x ≠ 0`, `y ≠ 0`.

Proof. In the Segre ring `S = k[z_ij]/ker(z_ij ↦ x_i y_j)` the irrelevant ideal `M` has height at
least `m + n − 1`: killing the variables one at a time gives a chain of primes
(`chain_strictMono`). If the forms had no common zero off the axes, `M` would be minimal over
the `p` linear forms (Nullstellensatz and the Jacobson property, `minimal_last`), so Krull's
height theorem gives height `≤ p`.
-/

namespace Castelnuovo.ProjDim

open MvPolynomial

variable {k : Type*} [Field k] {m n : ℕ}

/-- The Segre map `z_ij ↦ x_i y_j`. -/
noncomputable def segre (k : Type*) [Field k] (m n : ℕ) :
    MvPolynomial (Fin m × Fin n) k →ₐ[k] MvPolynomial (Fin m ⊕ Fin n) k :=
  aeval fun q => X (Sum.inl q.1) * X (Sum.inr q.2)

/-- Kill the variables `x_i` for `i ∉ A` and `y_j` for `j ∉ B`. -/
noncomputable def keep (k : Type*) [Field k] (A : Finset (Fin m)) (B : Finset (Fin n)) :
    MvPolynomial (Fin m ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin m ⊕ Fin n) k :=
  aeval (Sum.elim (fun i => if i ∈ A then X (Sum.inl i) else 0)
    (fun j => if j ∈ B then X (Sum.inr j) else 0))

theorem keep_segre_X (A : Finset (Fin m)) (B : Finset (Fin n)) (i : Fin m) (j : Fin n) :
    keep k A B (segre k m n (X (i, j))) =
      if i ∈ A ∧ j ∈ B then X (Sum.inl i) * X (Sum.inr j) else 0 := by
  simp only [segre, keep, aeval_X, map_mul, Sum.elim_inl, Sum.elim_inr]
  by_cases h1 : i ∈ A <;> by_cases h2 : j ∈ B <;> simp [h1, h2]

theorem keep_keep {A A' : Finset (Fin m)} {B B' : Finset (Fin n)} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    (keep k A' B').comp (keep k A B) = keep k A' B' := by
  apply MvPolynomial.algHom_ext
  intro v
  cases v with
  | inl i =>
    simp only [AlgHom.comp_apply, keep, aeval_X, Sum.elim_inl]
    by_cases h : i ∈ A
    · simp [h]
    · have h' : i ∉ A' := fun h' => h (hA h')
      simp [h, h']
  | inr j =>
    simp only [AlgHom.comp_apply, keep, aeval_X, Sum.elim_inr]
    by_cases h : j ∈ B
    · simp [h]
    · have h' : j ∉ B' := fun h' => h (hB h')
      simp [h, h']

/-- The Segre ring. -/
abbrev Seg (k : Type*) [Field k] (m n : ℕ) :=
  MvPolynomial (Fin m × Fin n) k ⧸ RingHom.ker (segre k m n)

/-- The Segre ring maps to the polynomial ring with the variables outside `A`, `B` killed. -/
noncomputable def psi (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Seg k m n →+* MvPolynomial (Fin m ⊕ Fin n) k :=
  Ideal.Quotient.lift _ ((keep k A B).comp (segre k m n)).toRingHom fun a ha => by
    have h : segre k m n a = 0 := RingHom.mem_ker.mp ha
    show keep k A B (segre k m n a) = 0
    rw [h, map_zero]

theorem psi_mk (A : Finset (Fin m)) (B : Finset (Fin n)) (a : MvPolynomial (Fin m × Fin n) k) :
    psi A B (Ideal.Quotient.mk _ a) = keep k A B (segre k m n a) :=
  Ideal.Quotient.lift_mk _ _ _

/-- The prime of the Segre ring attached to the kept variables. -/
noncomputable def P (k : Type*) [Field k] (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Ideal (Seg k m n) :=
  RingHom.ker (psi (k := k) A B)

instance (A : Finset (Fin m)) (B : Finset (Fin n)) : (P k A B).IsPrime :=
  RingHom.ker_isPrime _

theorem P_mono {A A' : Finset (Fin m)} {B B' : Finset (Fin n)} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    P k A B ≤ P k A' B' := by
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [P, RingHom.mem_ker, psi_mk] at hz ⊢
  rw [← keep_keep hA hB, AlgHom.comp_apply, hz, map_zero]

theorem P_lt {A A' : Finset (Fin m)} {B B' : Finset (Fin n)} (hA : A' ⊆ A) (hB : B' ⊆ B)
    {i : Fin m} {j : Fin n} (hi : i ∈ A) (hj : j ∈ B) (h : i ∉ A' ∨ j ∉ B') :
    P k A B < P k A' B' := by
  refine lt_of_le_of_ne (P_mono hA hB) fun heq => ?_
  have h1 : Ideal.Quotient.mk (RingHom.ker (segre k m n)) (X (i, j)) ∈ P k A' B' := by
    rw [P, RingHom.mem_ker, psi_mk, keep_segre_X, if_neg (by tauto)]
  rw [← heq, P, RingHom.mem_ker, psi_mk, keep_segre_X, if_pos ⟨hi, hj⟩] at h1
  exact mul_ne_zero (X_ne_zero _) (X_ne_zero _) h1

/-! ### A chain of length `m + n − 1` -/

/-- Kept `x`-variables at step `t`: `m, m − 1, …, 1` of them, then one. -/
def Aset (m t : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => i.val + min t (m - 1) < m

/-- Kept `y`-variables at step `t`: all of them, then `n − 1, …, 0`. -/
def Bset (m n t : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => j.val + (t - (m - 1)) < n

/-- The chain `t ↦ P(A_t, B_t)` in the prime spectrum. -/
noncomputable def chain (k : Type*) [Field k] (m n : ℕ) (t : Fin (m + n - 1 + 1)) :
    PrimeSpectrum (Seg k m n) :=
  ⟨P k (Aset m t) (Bset m n t), inferInstance⟩

theorem chain_strictMono (hm : 1 ≤ m) (hn : 1 ≤ n) : StrictMono (chain k m n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro t
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  simp only [chain, Fin.coe_castSucc, Fin.val_succ]
  have ht := t.2
  have hA : Aset m (t.val + 1) ⊆ Aset m t.val := by
    intro i; simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hB : Bset m n (t.val + 1) ⊆ Bset m n t.val := by
    intro j; simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  by_cases hs : t.val < m - 1
  · refine P_lt hA hB (i := ⟨m - 1 - t.val, by omega⟩) (j := ⟨0, hn⟩) ?_ ?_ (Or.inl ?_)
    · simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · refine P_lt hA hB (i := ⟨0, hm⟩) (j := ⟨n - 1 - (t.val - (m - 1)), by omega⟩) ?_ ?_
      (Or.inr ?_)
    · simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- The last prime of the chain kills every `y`. -/
theorem psi_last_X (q : Fin m × Fin n) :
    keep k (Aset m (m + n - 1)) (Bset m n (m + n - 1)) (segre k m n (X q)) = 0 := by
  obtain ⟨i, j⟩ := q
  have hi := i.2
  rw [keep_segre_X, if_neg]
  rintro ⟨-, hj⟩
  simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  omega

theorem keep_segre_last (hm : 1 ≤ m) :
    (keep k (Aset m (m + n - 1)) (Bset m n (m + n - 1))).comp (segre k m n) =
      (Algebra.ofId k _).comp (aeval (0 : Fin m × Fin n → k)) := by
  apply MvPolynomial.algHom_ext
  intro q
  rw [AlgHom.comp_apply, psi_last_X, AlgHom.comp_apply, aeval_X]
  simp

/-! ### The theorem -/

/-- **Projective dimension theorem for bilinear forms.** Over an algebraically closed field,
`p ≤ m + n − 2` bilinear forms on `k^m × k^n` have a common zero `(x, y)` with `x ≠ 0`,
`y ≠ 0`. -/
theorem exists_common_zero [IsAlgClosed k] (hm : 1 ≤ m) (hn : 1 ≤ n) {p : ℕ}
    (hp : p + 2 ≤ m + n) (c : Fin p → Fin m → Fin n → k) :
    ∃ x : Fin m → k, x ≠ 0 ∧ ∃ y : Fin n → k, y ≠ 0 ∧
      ∀ l, ∑ i, ∑ j, c l i j * x i * y j = 0 := by
  classical
  by_contra hno
  push Not at hno
  -- the linear forms
  set K := RingHom.ker (segre k m n) with hK
  let lin : Fin p → MvPolynomial (Fin m × Fin n) k := fun l =>
    ∑ q : Fin m × Fin n, C (c l q.1 q.2) * X q
  have hlin : ∀ (pt : Fin m × Fin n → k) l,
      aeval pt (lin l) = ∑ i, ∑ j, c l i j * pt (i, j) := by
    intro pt l
    simp only [lin, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [Fintype.sum_prod_type]
  let s : Finset (Seg k m n) := Finset.univ.image fun l => Ideal.Quotient.mk K (lin l)
  -- the last prime is minimal over the forms
  set N := m + n - 1 with hN
  set Ml := P k (Aset m N) (Bset m n N) with hMl
  have hmin : Ml ∈ (Ideal.span (s : Set (Seg k m n))).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
      obtain ⟨l, rfl⟩ := hz
      rw [hMl, P, SetLike.mem_coe, RingHom.mem_ker, psi_mk]
      simp only [lin, map_sum, map_mul, hN, psi_last_X, mul_zero, Finset.sum_const_zero]
    · rintro Q ⟨hQ, hsQ⟩ hQle
      by_contra hne
      set QT := Q.comap (Ideal.Quotient.mk K) with hQT
      set MT := Ml.comap (Ideal.Quotient.mk K) with hMT
      have hQTprime : QT.IsPrime := Ideal.IsPrime.comap _
      have hMTprime : MT.IsPrime := Ideal.IsPrime.comap _
      have hQTle : QT ≤ MT := Ideal.comap_mono hQle
      have hQTne : QT ≠ MT := by
        intro h
        apply hne
        have := Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h
        rw [this]
      have hJac := IsJacobsonRing.out' QT hQTprime.isRadical
      obtain ⟨J, ⟨hQJ, hJmax⟩, hJne⟩ : ∃ J, (QT ≤ J ∧ J.IsMaximal) ∧ J ≠ MT := by
        by_contra hcon
        push Not at hcon
        apply hQTne
        apply le_antisymm hQTle
        rw [← hJac, Ideal.jacobson]
        exact le_sInf fun J hJ' => (hcon J hJ').ge
      obtain ⟨pt, hpt⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hJmax
      have hev : ∀ f, Ideal.Quotient.mk K f ∈ Q → aeval pt f = 0 := by
        intro f hf
        have : f ∈ J := hQJ (Ideal.mem_comap.mpr hf)
        rw [hpt, mem_vanishingIdeal_singleton_iff] at this
        exact this
      -- `pt` has rank one
      have hminor : ∀ i j i' j', pt (i, j) * pt (i', j') = pt (i, j') * pt (i', j) := by
        intro i j i' j'
        have hf : X (i, j) * X (i', j') - X (i, j') * X (i', j) ∈ K := by
          rw [hK, RingHom.mem_ker]
          simp only [segre, map_sub, map_mul, aeval_X]
          ring
        have := hev _ (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact Q.zero_mem)
        simp only [map_sub, map_mul, aeval_X] at this
        linear_combination this
      have hforms : ∀ l, ∑ i, ∑ j, c l i j * pt (i, j) = 0 := by
        intro l
        rw [← hlin]
        apply hev
        apply hsQ
        apply Ideal.subset_span
        simp [s]
      -- `pt ≠ 0`
      have hpt0 : pt ≠ 0 := by
        rintro rfl
        apply hJne
        apply hJmax.eq_of_le hMTprime.ne_top
        intro f hf
        rw [hpt, mem_vanishingIdeal_singleton_iff] at hf
        rw [hMT, Ideal.mem_comap, hMl, P, RingHom.mem_ker, psi_mk, ← AlgHom.comp_apply,
          keep_segre_last hm, AlgHom.comp_apply, hf, map_zero]
      obtain ⟨⟨i₀, j₀⟩, h0⟩ := Function.ne_iff.mp hpt0
      simp only [Pi.zero_apply] at h0
      obtain ⟨l, hl⟩ := hno (fun i => pt (i, j₀)) (fun h => h0 (congrFun h i₀))
        (fun j => pt (i₀, j) / pt (i₀, j₀)) (fun h => by
          have := congrFun h j₀
          simp only [Pi.zero_apply, div_self h0] at this
          exact one_ne_zero this)
      apply hl
      rw [← hforms l]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := hminor i j i₀ j₀
      rw [show pt (i, j) = pt (i, j₀) * pt (i₀, j) / pt (i₀, j₀) by
        rw [eq_div_iff h0]; exact this]
      ring
  -- heights
  have hlen := Order.length_le_height_last
    (p := LTSeries.mk N (chain k m n) (chain_strictMono hm hn))
  have hlast : (LTSeries.mk N (chain k m n) (chain_strictMono hm hn)).last =
      chain k m n (Fin.last N) := rfl
  rw [hlast, ← PrimeSpectrum.height_eq_orderHeight] at hlen
  have hkrull := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : s.card ≤ p := by
    calc s.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := by simp
  have h1 : ((N : ℕ) : ℕ∞) ≤ (s.card : ℕ∞) := by
    have e : (LTSeries.mk N (chain k m n) (chain_strictMono hm hn)).length = N := rfl
    rw [e] at hlen
    exact hlen.trans hkrull
  have h2 : N ≤ s.card := by exact_mod_cast h1
  omega

/-- **Abstract form.** Over an algebraically closed field a bilinear map `U × V → Y` with
`dim Y + 2 ≤ dim U + dim V` (both factors nonzero) has a zero `(u, v)` with `u ≠ 0`, `v ≠ 0`. -/
theorem exists_bilin_zero {K U V Y : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K Y]
    (β : U →ₗ[K] V →ₗ[K] Y) (hU : 1 ≤ Module.finrank K U) (hV : 1 ≤ Module.finrank K V)
    (h : Module.finrank K Y + 2 ≤ Module.finrank K U + Module.finrank K V) :
    ∃ u : U, u ≠ 0 ∧ ∃ v : V, v ≠ 0 ∧ β u v = 0 := by
  classical
  let bU := Module.finBasis K U
  let bV := Module.finBasis K V
  let bY := Module.finBasis K Y
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_common_zero (k := K) hU hV h
    (fun l i j => bY.repr (β (bU i) (bV j)) l)
  refine ⟨∑ i, x i • bU i, ?_, ∑ j, y j • bV j, ?_, ?_⟩
  · intro h0
    apply hx
    funext i
    exact Fintype.linearIndependent_iff.mp bU.linearIndependent x h0 i
  · intro h0
    apply hy
    funext j
    exact Fintype.linearIndependent_iff.mp bV.linearIndependent y h0 j
  · apply bY.ext_elem
    intro l
    rw [map_zero, Finsupp.zero_apply, ← hxy l]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Castelnuovo.ProjDim
