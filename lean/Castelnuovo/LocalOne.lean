import Castelnuovo.LocalE

/-!
# Section 3: one minimal prime under `𝔪`, length one, and the map `Φ`

Source: `linear_ranges.tex`, §3 "Localizing at evaluation": "every minimal prime under `𝔪`
gives `b ≥ s - 1`; the ranks add up to at most `D < 2(s-1)`. Hence there is exactly one minimal
prime `𝔭` under `𝔪`, and `𝓜_𝔭` has length one."

We record the consequence in the form used afterwards (`exists_local_gen`): with `q₀` an element
of annihilator `𝔭`, every `q ∈ 𝓜` satisfies `g c q = r q₀` for some `g ∈ k[z] ∖ 0`, `c ∈ 𝒜` with
`χ(c) ≠ 0` and `r ∈ 𝒜`. If this failed for `q`, a prime `𝔮` maximal away from the products `g c`
would be a minimal prime under `𝔪` with `𝒜 q₀ ⊕ 𝒜 q` (modulo `𝒜 q₀`) of rank `≥ b_𝔭 + b_𝔮 ≥
2(s-1) > D`. From it we build `Φ : 𝓜 → K`, `𝒜`-linear, `Φ(𝟏) = 1`, `ker Φ ⊆ ker ev`.
-/

namespace Castelnuovo.LocalAlg

open Module Polynomial TauCeti IntermediateField Castelnuovo.Sym
open scoped nonZeroDivisors

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {x : F} {P : Submodule k F} {l : ℕ} {b : Basis (Fin l) k P}
variable {V : Submodule k[X] (Fin l → k[X])} {S' : Submodule k F}

variable (A : S' →ₗ[k] Module.End k[X] (Fin l → k[X])) (hAV : ∀ y, ∀ m ∈ V, A y m ∈ V)
  [IsMulCommutative (opAlg A hAV)]
  (hsat : ∀ g : k[X], g ≠ 0 → ∀ m, g • m ∈ V → m ∈ V)

/-- `θ` on `CA`: `𝒜 → 𝒜/𝔭 → K`. -/
noncomputable abbrev thetaCA (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime] :
    CA A hAV →+* FractionRing (CA A hAV ⧸ 𝔭) :=
  (algebraMap (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))).comp (Ideal.Quotient.mk 𝔭)

theorem thetaCA_eq_zero_iff (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime] (a : CA A hAV) :
    thetaCA A hAV 𝔭 a = 0 ↔ a ∈ 𝔭 := by
  rw [RingHom.comp_apply, ← Ideal.Quotient.eq_zero_iff_mem (I := 𝔭)]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (CA A hAV ⧸ 𝔭) _))

theorem thetaCA_algebraMap (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime] (g : k[X]) :
    thetaCA A hAV 𝔭 (algebraMap k[X] (CA A hAV) g) = algebraMap k[X] _ g := by
  rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap,
    ← IsScalarTower.algebraMap_apply k[X] (CA A hAV ⧸ 𝔭) (FractionRing (CA A hAV ⧸ 𝔭))]

include hsat in
/-- A family of `b_𝔮 = [K_𝔮 : k(z)]` elements of `𝒜`, independent over `k[z]` modulo `𝔮`. -/
theorem exists_family (𝔮 : Ideal (CA A hAV)) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes (CA A hAV)) :
    ∃ r' : Fin (finrank k⟮zK A hAV 𝔮⟯ (FractionRing (CA A hAV ⧸ 𝔮))) → CA A hAV,
      ∀ p : Fin (finrank k⟮zK A hAV 𝔮⟯ (FractionRing (CA A hAV ⧸ 𝔮))) → k[X],
        (∑ j, algebraMap k[X] (CA A hAV) (p j) * r' j) ∈ 𝔮 → ∀ j, p j = 0 := by
  classical
  have hK := isFunctionField_K A hAV hsat 𝔮 h𝔮
  have htr := transcendental_zK A hAV hsat 𝔮 h𝔮
  haveI : FiniteDimensional k⟮zK A hAV 𝔮⟯ (FractionRing (CA A hAV ⧸ 𝔮)) :=
    hK.finiteDimensional_adjoin htr
  haveI : Module.Free k⟮zK A hAV 𝔮⟯ (FractionRing (CA A hAV ⧸ 𝔮)) :=
    Module.Free.of_divisionRing _ _
  set n := finrank k⟮zK A hAV 𝔮⟯ (FractionRing (CA A hAV ⧸ 𝔮))
  let g := Module.finBasis k⟮zK A hAV 𝔮⟯ (FractionRing (CA A hAV ⧸ 𝔮))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (CA A hAV ⧸ 𝔮)⁰
    (Finset.univ : Finset (Fin n)) (fun i => (g i : FractionRing (CA A hAV ⧸ 𝔮)))
  choose r hr using fun i => hd i (Finset.mem_univ i)
  choose r' hr' using fun i => Ideal.Quotient.mk_surjective (I := 𝔮) (r i)
  have hdK : algebraMap (CA A hAV ⧸ 𝔮) (FractionRing (CA A hAV ⧸ 𝔮)) (d : CA A hAV ⧸ 𝔮) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  refine ⟨r', fun p h2 => ?_⟩
  have h3 : ∑ j, algebraMap k[X] (CA A hAV ⧸ 𝔮) (p j) * r j = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem (I := 𝔮)).mpr h2
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hr' j, Ideal.Quotient.mk_algebraMap]
  have h4 : algebraMap (CA A hAV ⧸ 𝔮) (FractionRing (CA A hAV ⧸ 𝔮)) (d : CA A hAV ⧸ 𝔮) *
      ∑ j, algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔮)) (p j) * (g j : _) = 0 := by
    have := congrArg (algebraMap (CA A hAV ⧸ 𝔮) (FractionRing (CA A hAV ⧸ 𝔮))) h3
    rw [map_sum, map_zero] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hr j, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply k[X] (CA A hAV ⧸ 𝔮) (FractionRing (CA A hAV ⧸ 𝔮))]
    ring
  have h5 := (mul_eq_zero.mp h4).resolve_left hdK
  have h6 : ∑ j, (⟨algebraMap k[X] _ (p j), algebraMap_mem_adjoin_zK A hAV 𝔮 (p j)⟩ :
      k⟮zK A hAV 𝔮⟯) • g j = 0 := by
    rw [← h5]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
  intro j
  have h7 := congrArg Subtype.val (Fintype.linearIndependent_iff.mp g.linearIndependent _ h6 j)
  exact algebraMap_K_injective A hAV hsat 𝔮 h𝔮 (h7.trans (map_zero _).symm)

include hsat in
/-- A prime of `𝒜` meeting `k[z]` only in `0` is minimal (`𝒜` is finite over `k[z]`). -/
theorem mem_minimalPrimes_of_under (𝔮 : Ideal (CA A hAV)) [𝔮.IsPrime]
    (h𝔮 : ∀ g : k[X], algebraMap k[X] (CA A hAV) g ∈ 𝔮 → g = 0) :
    𝔮 ∈ minimalPrimes (CA A hAV) := by
  haveI := CA.finite A hAV hsat
  haveI : Algebra.IsIntegral k[X] (CA A hAV) := Algebra.IsIntegral.of_finite k[X] (CA A hAV)
  obtain ⟨𝔮₀, h𝔮₀, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (CA A hAV))) (J := 𝔮)
    bot_le
  haveI : 𝔮₀.IsPrime := h𝔮₀.1.1
  rcases eq_or_lt_of_le hle with h | hlt
  · rw [← h]; exact h𝔮₀
  · exfalso
    have hlt' := Ideal.IsIntegral.under_lt_under (R := k[X]) hlt
    have hbot : 𝔮.under k[X] = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [Ideal.mem_bot]
      exact h𝔮 g (Ideal.mem_comap.mp hg)
    rw [hbot] at hlt'
    exact not_lt_bot hlt'

section Gen

variable (hV : ∀ m ∈ V, ev x b m = 0) (hev : ∀ y m, ev x b (A y m) = y * ev x b m)
  (h1P : (1 : F) ∈ P)

/-- `ev(a q) = χ(a) ev(q)`. -/
theorem evQ_smul_CA (a : CA A hAV) (q : (Fin l → k[X]) ⧸ V) :
    evQ hV (a • q) = chiCA A hAV hV hev h1P a * evQ hV q :=
  evQ_apply_eq hV A hAV hev h1P (show opAlg A hAV from a).2 q

variable (𝔭 : Ideal (CA A hAV)) [𝔭.IsPrime] (h𝔭m : ∀ a ∈ 𝔭, chiCA A hAV hV hev h1P a = 0)

set_option maxHeartbeats 1000000 in
include hsat hV hev h1P h𝔭m in
/-- **One minimal prime under `𝔪`, length one** (§3): every `q ∈ 𝓜` satisfies `g c q = r q₀`
with `g ≠ 0`, `χ(c) ≠ 0`. -/
theorem exists_local_gen [CharZero k] [FiniteDimensional k F] (hsym : IsSymmetric k F)
    (hxF : IntermediateField.adjoin k {x} = ⊤)
    (hAio : ∀ y (p : P), A y (iota b p) ∈ Mdeg l 1)
    (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV))
    (hD : finrank k[X] ((Fin l → k[X]) ⧸ V) + 2 < 2 * finrank k S')
    (hN : 2 * finrank k S' ≤ finrank k F)
    (q₀ : (Fin l → k[X]) ⧸ V) (hq₀ : ∀ a : CA A hAV, a ∈ 𝔭 ↔ a • q₀ = 0)
    (q : (Fin l → k[X]) ⧸ V) :
    ∃ g : k[X], g ≠ 0 ∧ ∃ c : CA A hAV, chiCA A hAV hV hev h1P c ≠ 0 ∧ ∃ r : CA A hAV,
      (algebraMap k[X] (CA A hAV) g * c) • q = r • q₀ := by
  classical
  by_contra hcon
  push_neg at hcon
  -- the ideal `(𝒜 q₀ : q)`
  let J : Ideal (CA A hAV) :=
    { carrier := {a | ∃ r : CA A hAV, a • q = r • q₀}
      add_mem' := by
        rintro a a' ⟨r, hr⟩ ⟨r', hr'⟩
        exact ⟨r + r', by rw [add_smul, add_smul, hr, hr']⟩
      zero_mem' := ⟨0, by rw [zero_smul, zero_smul]⟩
      smul_mem' := by
        rintro c a ⟨r, hr⟩
        exact ⟨c * r, by rw [smul_eq_mul, mul_smul, hr, mul_smul]⟩ }
  -- the products `g c`
  let T : Submonoid (CA A hAV) :=
    { carrier := {s | ∃ g : k[X], g ≠ 0 ∧ ∃ c : CA A hAV, chiCA A hAV hV hev h1P c ≠ 0 ∧
        s = algebraMap k[X] (CA A hAV) g * c}
      one_mem' := ⟨1, one_ne_zero, 1, by rw [map_one]; exact one_ne_zero,
        by rw [map_one, one_mul]⟩
      mul_mem' := by
        rintro s s' ⟨g, hg, c, hc, rfl⟩ ⟨g', hg', c', hc', rfl⟩
        refine ⟨g * g', mul_ne_zero hg hg', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul]; ring }
  have hdisj : Disjoint (J : Set (CA A hAV)) (T : Set (CA A hAV)) := by
    rw [Set.disjoint_left]
    rintro s ⟨r, hr⟩ ⟨g, hg, c, hc, rfl⟩
    exact hcon g hg c hc r hr
  obtain ⟨𝔮, h𝔮p, hJ𝔮, h𝔮T⟩ := Ideal.exists_le_prime_disjoint J T hdisj
  haveI := h𝔮p
  have h𝔮m : ∀ a ∈ 𝔮, chiCA A hAV hV hev h1P a = 0 := by
    intro a ha
    by_contra hne
    exact Set.disjoint_left.mp h𝔮T ha ⟨1, one_ne_zero, a, hne, by rw [map_one, one_mul]⟩
  have h𝔮0 : ∀ g : k[X], algebraMap k[X] (CA A hAV) g ∈ 𝔮 → g = 0 := by
    intro g hg
    by_contra hne
    exact Set.disjoint_left.mp h𝔮T hg
      ⟨g, hne, 1, by rw [map_one]; exact one_ne_zero, by rw [mul_one]⟩
  have h𝔮min := mem_minimalPrimes_of_under A hAV hsat 𝔮 h𝔮0
  have hb𝔭 := (constField_eq_and_le A hAV hsat 𝔭 hV hev h1P h𝔭m hsym hxF hAio h𝔭 hD hN).2
  have hb𝔮 := (constField_eq_and_le A hAV hsat 𝔮 hV hev h1P h𝔮m hsym hxF hAio h𝔮min hD hN).2
  obtain ⟨r₁, hr₁⟩ := exists_family A hAV hsat 𝔭 h𝔭
  obtain ⟨r₂, hr₂⟩ := exists_family A hAV hsat 𝔮 h𝔮min
  let e := Sum.elim (fun i => r₁ i • q₀) (fun j => r₂ j • q)
  have hli : LinearIndependent k[X] e := by
    rw [Fintype.linearIndependent_iff]
    intro p hp
    rw [Fintype.sum_sum_type] at hp
    simp only [e, Sum.elim_inl, Sum.elim_inr] at hp
    have hX1 : (∑ i, algebraMap k[X] (CA A hAV) (p (Sum.inl i)) * r₁ i) • q₀ =
        ∑ i, p (Sum.inl i) • r₁ i • q₀ := by
      rw [Finset.sum_smul]; simp only [mul_smul, algebraMap_smul]
    have hX2 : (∑ j, algebraMap k[X] (CA A hAV) (p (Sum.inr j)) * r₂ j) • q =
        ∑ j, p (Sum.inr j) • r₂ j • q := by
      rw [Finset.sum_smul]; simp only [mul_smul, algebraMap_smul]
    have h2 : (∑ j, algebraMap k[X] (CA A hAV) (p (Sum.inr j)) * r₂ j) ∈ J :=
      show ∃ r : CA A hAV, _ • q = r • q₀ from
        ⟨-(∑ i, algebraMap k[X] (CA A hAV) (p (Sum.inl i)) * r₁ i), by
          rw [hX2, neg_smul, hX1, eq_neg_iff_add_eq_zero, add_comm]; exact hp⟩
    have hp2 : ∀ j, p (Sum.inr j) = 0 := hr₂ _ (hJ𝔮 h2)
    have h1 : (∑ i, algebraMap k[X] (CA A hAV) (p (Sum.inl i)) * r₁ i) • q₀ = 0 := by
      rw [hX1]
      have h0 : ∑ j, p (Sum.inr j) • r₂ j • q = 0 := by
        simp only [hp2, zero_smul, Finset.sum_const_zero]
      rw [h0, add_zero] at hp
      exact hp
    have hp1 : ∀ i, p (Sum.inl i) = 0 := hr₁ _ ((hq₀ _).mpr h1)
    rintro (i | j)
    · exact hp1 i
    · exact hp2 j
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

set_option maxHeartbeats 1000000 in
include hsat h𝔭m in
/-- **The map `Φ`** (§3): from `g c q = r q₀`, `Φ(q) = θ(r) / (θ(c) g(z))`. It is `𝒜`-linear,
and `Φ(q) = 0` forces `c q = 0` for some `c` with `χ(c) ≠ 0`. -/
theorem exists_Phi (h𝔭 : 𝔭 ∈ minimalPrimes (CA A hAV))
    (q₀ : (Fin l → k[X]) ⧸ V) (hq₀ : ∀ a : CA A hAV, a ∈ 𝔭 ↔ a • q₀ = 0)
    (hgen : ∀ q : (Fin l → k[X]) ⧸ V, ∃ g : k[X], g ≠ 0 ∧ ∃ c : CA A hAV,
      chiCA A hAV hV hev h1P c ≠ 0 ∧ ∃ r : CA A hAV,
        (algebraMap k[X] (CA A hAV) g * c) • q = r • q₀) :
    ∃ Φ : ((Fin l → k[X]) ⧸ V) →+ FractionRing (CA A hAV ⧸ 𝔭),
      (∀ (a : CA A hAV) q, Φ (a • q) = thetaCA A hAV 𝔭 a * Φ q) ∧
      (∀ q, Φ q = 0 → ∃ c : CA A hAV, chiCA A hAV hV hev h1P c ≠ 0 ∧ c • q = 0) := by
  classical
  choose g hg c hc r hr using hgen
  set θ := thetaCA A hAV 𝔭
  have hθc : ∀ c' : CA A hAV, chiCA A hAV hV hev h1P c' ≠ 0 → θ c' ≠ 0 := by
    intro c' hc' h0
    exact hc' (h𝔭m c' ((thetaCA_eq_zero_iff A hAV 𝔭 c').mp h0))
  have hθg : ∀ g' : k[X], g' ≠ 0 → algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) g' ≠ 0 :=
    fun g' hg' h0 => hg' (algebraMap_K_injective A hAV hsat 𝔭 h𝔭 (h0.trans (map_zero _).symm))
  have hθalg : ∀ g' : k[X], θ (algebraMap k[X] (CA A hAV) g') =
      algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) g' := thetaCA_algebraMap A hAV 𝔭
  let f : (Fin l → k[X]) ⧸ V → FractionRing (CA A hAV ⧸ 𝔭) := fun q =>
    θ (r q) / (θ (c q) * algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) (g q))
  have key : ∀ q (g' : k[X]) (c' r' : CA A hAV), g' ≠ 0 → chiCA A hAV hV hev h1P c' ≠ 0 →
      (algebraMap k[X] (CA A hAV) g' * c') • q = r' • q₀ →
      f q = θ r' / (θ c' * algebraMap k[X] (FractionRing (CA A hAV ⧸ 𝔭)) g') := by
    intro q g' c' r' hg' hc' hr'
    have h1 : (algebraMap k[X] (CA A hAV) g' * c' * r q) • q₀ =
        (algebraMap k[X] (CA A hAV) (g q) * c q * r') • q₀ := by
      calc (algebraMap k[X] (CA A hAV) g' * c' * r q) • q₀
          = (algebraMap k[X] (CA A hAV) g' * c') • (r q • q₀) := mul_smul _ _ _
        _ = (algebraMap k[X] (CA A hAV) g' * c') •
              ((algebraMap k[X] (CA A hAV) (g q) * c q) • q) := by rw [hr q]
        _ = (algebraMap k[X] (CA A hAV) (g q) * c q) •
              ((algebraMap k[X] (CA A hAV) g' * c') • q) := by
          rw [← mul_smul, ← mul_smul, mul_comm]
        _ = (algebraMap k[X] (CA A hAV) (g q) * c q) • (r' • q₀) := by rw [hr']
        _ = (algebraMap k[X] (CA A hAV) (g q) * c q * r') • q₀ := (mul_smul _ _ _).symm
    have h2 : algebraMap k[X] (CA A hAV) g' * c' * r q -
        algebraMap k[X] (CA A hAV) (g q) * c q * r' ∈ 𝔭 :=
      (hq₀ _).mpr (by rw [sub_smul, h1, sub_self])
    have h3 := (thetaCA_eq_zero_iff A hAV 𝔭 _).mpr h2
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, hθalg, hθalg, sub_eq_zero] at h3
    simp only [f]
    rw [div_eq_div_iff (mul_ne_zero (hθc _ (hc q)) (hθg _ (hg q)))
      (mul_ne_zero (hθc _ hc') (hθg _ hg'))]
    linear_combination h3
  have hadd : ∀ q q', f (q + q') = f q + f q' := by
    intro q q'
    have hrep : (algebraMap k[X] (CA A hAV) (g q * g q') * (c q * c q')) • (q + q') =
        (algebraMap k[X] (CA A hAV) (g q') * c q' * r q +
          algebraMap k[X] (CA A hAV) (g q) * c q * r q') • q₀ := by
      rw [smul_add, add_smul, map_mul]
      congr 1
      · calc (algebraMap k[X] (CA A hAV) (g q) * algebraMap k[X] (CA A hAV) (g q') *
              (c q * c q')) • q
            = (algebraMap k[X] (CA A hAV) (g q') * c q') •
                ((algebraMap k[X] (CA A hAV) (g q) * c q) • q) := by
              rw [← mul_smul]; congr 1; ring
          _ = (algebraMap k[X] (CA A hAV) (g q') * c q' * r q) • q₀ := by
              rw [hr q, ← mul_smul]
      · calc (algebraMap k[X] (CA A hAV) (g q) * algebraMap k[X] (CA A hAV) (g q') *
              (c q * c q')) • q'
            = (algebraMap k[X] (CA A hAV) (g q) * c q) •
                ((algebraMap k[X] (CA A hAV) (g q') * c q') • q') := by
              rw [← mul_smul]; congr 1; ring
          _ = (algebraMap k[X] (CA A hAV) (g q) * c q * r q') • q₀ := by
              rw [hr q', ← mul_smul]
    rw [key (q + q') _ _ _ (mul_ne_zero (hg q) (hg q'))
      (by rw [map_mul]; exact mul_ne_zero (hc q) (hc q')) hrep]
    have hd1 := hθc _ (hc q)
    have hd2 := hθc _ (hc q')
    have hd3 := hθg _ (hg q)
    have hd4 := hθg _ (hg q')
    simp only [f, map_add, map_mul, hθalg]
    field_simp
  have hsmul : ∀ (a : CA A hAV) q, f (a • q) = θ a * f q := by
    intro a q
    have hrep : (algebraMap k[X] (CA A hAV) (g q) * c q) • (a • q) = (a * r q) • q₀ := by
      rw [← mul_smul, mul_comm (algebraMap k[X] (CA A hAV) (g q) * c q) a, mul_smul, hr q,
        ← mul_smul]
    rw [key (a • q) _ _ _ (hg q) (hc q) hrep]
    simp only [f, map_mul]
    ring
  have hker : ∀ q, f q = 0 → ∃ c' : CA A hAV, chiCA A hAV hV hev h1P c' ≠ 0 ∧ c' • q = 0 := by
    intro q hq
    have hθr : θ (r q) = 0 := by
      rcases div_eq_zero_iff.mp hq with h | h
      · exact h
      · exact absurd h (mul_ne_zero (hθc _ (hc q)) (hθg _ (hg q)))
    have hr𝔭 : r q ∈ 𝔭 := (thetaCA_eq_zero_iff A hAV 𝔭 _).mp hθr
    have h0 : g q • (c q • q) = 0 := by
      rw [← algebraMap_smul (CA A hAV) (g q) (c q • q), ← mul_smul, hr q]
      exact (hq₀ _).mp hr𝔭
    have := isTorsionFree_quot hsat
    exact ⟨c q, hc q, (smul_eq_zero.mp h0).resolve_left (hg q)⟩
  exact ⟨AddMonoidHom.mk' f hadd, hsmul, hker⟩

end Gen

end Castelnuovo.LocalAlg
