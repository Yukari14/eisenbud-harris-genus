import Mathlib

/-!
# Theorem `pts`, case (C): the kernel of a curve at a point of embedding dimension one

Source: `eh_large_ranges.tex`, Corollary `cor:unique` ("the local ring of the base scheme then
has dimension one and embedding dimension at most one, so it is regular").

Function-field form used here. Let `A` be a Noetherian ring, `𝔪` a prime ideal, `I ≤ 𝔪` (the
equations), and `t ∈ 𝔪` with `𝔪 ≤ (t) + 𝔪² + I` (the cotangent space of `A/I` at `𝔪` is spanned by
`t`). Let `φ : A → K` be a ring map to a field killing `I`, nonzero off `𝔪` (the curve passes
through the point) and with `φ t ≠ 0` (the curve is not contained in `t = 0`). Then
`ker φ = {f : ∃ s ∉ 𝔪, s f ∈ I}`: the kernel is determined by `I` and `𝔪` alone
(`ker_eq_saturation`). In particular two such maps have the same kernel (`ker_eq_ker`).

Proof: Nakayama gives `r ∉ 𝔪` with `r 𝔪 ⊆ (t) + I`; then `r · ker φ ⊆ t · ker φ + I` because
`φ t ≠ 0`, and Cayley–Hamilton on the finitely generated module `ker φ / I` gives a polynomial
`p(r) ∉ 𝔪` killing it.
-/

namespace Castelnuovo.PtsC

open Polynomial

variable {A K : Type*} [CommRing A] [IsNoetherianRing A] [Field K]

/-- **Nakayama step**: `r 𝔪 ⊆ (t) + I` for some `r ≡ 1 mod 𝔪`. -/
theorem exists_unit_mul_le (m I : Ideal A) (t : A) (hcot : m ≤ Ideal.span {t} ⊔ m ^ 2 ⊔ I) :
    ∃ r : A, r - 1 ∈ m ∧ ∀ x ∈ m, r * x ∈ Ideal.span {t} ⊔ I := by
  set S : Submodule A A := Ideal.span {t} ⊔ I
  set N : Submodule A (A ⧸ S) := Submodule.map S.mkQ m
  have hN : N.FG := (IsNoetherian.noetherian m).map _
  have hle : N ≤ m • N := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hcot hx
    rw [sup_right_comm, Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    have ha0 : S.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ha
    rw [map_add, ha0, zero_add]
    have : S.mkQ b ∈ Submodule.map S.mkQ (m • m : Submodule A A) :=
      ⟨b, by rw [Ideal.smul_eq_mul, ← pow_two]; exact hb, rfl⟩
    rwa [Submodule.map_smul''] at this
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m N hN hle
  refine ⟨r, hr1, fun x hx => ?_⟩
  have := hr (S.mkQ x) ⟨x, hx, rfl⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at this
  exact this

/-- **The kernel of a curve through a point of embedding dimension one.** -/
theorem ker_eq_saturation (m : Ideal A) [hm : m.IsPrime] (I : Ideal A) (t : A) (htm : t ∈ m)
    (hcot : m ≤ Ideal.span {t} ⊔ m ^ 2 ⊔ I) (φ : A →+* K) (hI : I ≤ RingHom.ker φ)
    (hunit : ∀ s, s ∉ m → φ s ≠ 0) (ht : φ t ≠ 0) (f : A) (hf : φ f = 0) :
    ∃ s, s ∉ m ∧ s * f ∈ I := by
  obtain ⟨r, hr1, hr⟩ := exists_unit_mul_le m I t hcot
  have hrm : r ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr
    (by simpa using m.sub_mem h hr1))
  have hQm : ∀ x, φ x = 0 → x ∈ m := fun x hx => by_contra fun h => hunit x h hx
  have hIm : I ≤ m := fun x hx => hQm x (hI hx)
  -- `r · ker φ ⊆ t · ker φ + I`
  have hstep : ∀ x, φ x = 0 → ∃ y, φ y = 0 ∧ r * x - t * y ∈ I := by
    intro x hx
    have h := hr x (hQm x hx)
    rw [Submodule.mem_sup] at h
    obtain ⟨a, ha, i, hi, hai⟩ := h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    refine ⟨y, ?_, ?_⟩
    · have h1 : φ (r * x) = φ (y * t) + φ i := by rw [← map_add, hai]
      rw [map_mul, hx, mul_zero, map_mul, hI hi, add_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right ht
    · have : r * x - t * y = i := by rw [← hai]; ring
      rw [this]; exact hi
  -- pass to `A / I`
  set π := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  set Q : Ideal (A ⧸ I) := (RingHom.ker φ).map π
  have hQ : ∀ q ∈ Q, ∃ x, φ x = 0 ∧ π x = q := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hq
    exact ⟨x, hx, rfl⟩
  have hQmem : ∀ x, φ x = 0 → π x ∈ Q := fun x hx => Ideal.mem_map_of_mem π hx
  haveI : Module.Finite (A ⧸ I) Q := Module.Finite.of_fg (IsNoetherian.noetherian Q)
  let J : Ideal (A ⧸ I) := Ideal.span {π t}
  let fQ : Module.End (A ⧸ I) Q := algebraMap (A ⧸ I) (Module.End (A ⧸ I) Q) (π r)
  have hrange : LinearMap.range fQ ≤ J • ⊤ := by
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hQ q hq
    obtain ⟨y, hy, hxy⟩ := hstep x hx
    have h1 : fQ ⟨π x, hq⟩ = π t • (⟨π y, hQmem y hy⟩ : Q) := by
      apply Subtype.ext
      simp only [fQ, Module.algebraMap_end_apply, SetLike.val_smul, smul_eq_mul]
      rw [← map_mul, ← map_mul]
      exact (Ideal.Quotient.eq).mpr hxy
    rw [h1]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  obtain ⟨p, hpm, -, hpc, hp0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero (A ⧸ I) fQ J hrange
  rw [Polynomial.aeval_algebraMap_apply] at hp0
  set sbar := Polynomial.aeval (π r) p
  have hkill : ∀ q ∈ Q, sbar * q = 0 := by
    intro q hq
    have := congrArg (fun g : Module.End (A ⧸ I) Q => (g ⟨q, hq⟩ : A ⧸ I)) hp0
    simpa [Module.algebraMap_end_apply] using this
  obtain ⟨s, hs⟩ := hπ sbar
  refine ⟨s, ?_, ?_⟩
  · -- `s ∉ 𝔪`: modulo `𝔪`, `p(r) ≡ r^n`
    intro hsm
    set n := p.natDegree
    have hJm : ∀ k < n, p.coeff k ∈ m.map π := by
      intro k hk
      have h1 := hpc k
      have h2 : J ^ (n - k) ≤ J := Ideal.pow_le_self (by omega)
      have h3 : J ≤ m.map π := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_map_of_mem π htm
      exact h3 (h2 h1)
    have hev : sbar = π r ^ n + ∑ k ∈ Finset.range n, p.coeff k * π r ^ k := by
      simp only [sbar, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hpm.coeff_natDegree, Algebra.algebraMap_self, RingHom.id_apply, one_mul]
      ring
    have hsum : ∑ k ∈ Finset.range n, p.coeff k * π r ^ k ∈ m.map π :=
      Ideal.sum_mem _ fun k hk => Ideal.mul_mem_right _ _ (hJm k (Finset.mem_range.mp hk))
    have hsb : sbar ∈ m.map π := by rw [← hs]; exact Ideal.mem_map_of_mem π hsm
    have hpow : π r ^ n ∈ m.map π := by
      have := (m.map π).sub_mem hsb hsum
      rwa [hev, add_sub_cancel_right] at this
    have hprime : (m.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ
      (by rw [Ideal.mk_ker]; exact hIm)
    have hrm' : π r ∈ m.map π := hprime.mem_of_pow_mem n hpow
    have : r ∈ (m.map π).comap π := hrm'
    rw [Ideal.comap_map_of_surjective _ hπ] at this
    rcases Submodule.mem_sup.mp this with ⟨a, ha, b, hb, hab⟩
    have hb' : b ∈ m := by
      have : b ∈ I := by
        have := (Ideal.mem_comap.mp hb)
        rwa [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
      exact hIm this
    exact hrm (hab ▸ m.add_mem ha hb')
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hs]
    exact hkill _ (hQmem f hf)

/-- Two maps through the same point with the same equations have the same kernel. -/
theorem ker_eq_ker (m : Ideal A) [m.IsPrime] (I : Ideal A) (t : A) (htm : t ∈ m)
    (hcot : m ≤ Ideal.span {t} ⊔ m ^ 2 ⊔ I) {K' : Type*} [Field K'] (φ : A →+* K)
    (ψ : A →+* K') (hIφ : I ≤ RingHom.ker φ) (hIψ : I ≤ RingHom.ker ψ)
    (hφ : ∀ s, s ∉ m → φ s ≠ 0) (hψ : ∀ s, s ∉ m → ψ s ≠ 0) (hφt : φ t ≠ 0) :
    RingHom.ker φ ≤ RingHom.ker ψ := by
  intro f hf
  obtain ⟨s, hs, hsf⟩ := ker_eq_saturation m I t htm hcot φ hIφ hφ hφt f hf
  have h1 : ψ (s * f) = 0 := hIψ hsf
  rw [map_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hψ s hs)

end Castelnuovo.PtsC
