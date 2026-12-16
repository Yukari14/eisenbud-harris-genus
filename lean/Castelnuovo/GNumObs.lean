import Castelnuovo.GNumObsG

/-!
# Genus paper, §8: the numerical invariants of an obstruction

Source: `secG_obstruction.tex` of the genus manuscript. Every statement here is the arithmetic
step of a result of §8; its hypotheses are the numerical facts that the geometry supplies, as
listed in each docstring. Notation `(eq:obs-TcA)`: `d = 6r + T`, `g = 9r + 3T + c`,
`h⁰(2H) = 4r + 2 + A`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

theorem kappa_cases (T : ℤ) : (T = 0 ∧ kappa T = 2) ∨ (T < 0 ∧ kappa T = (1 - T) / 2) ∨
    (0 < T ∧ kappa T = (T + 1) / 2) := by
  unfold kappa
  rcases lt_trichotomy T 0 with h | h | h
  · right; left; rw [if_neg (by omega), abs_of_neg h]; exact ⟨h, by ring_nf⟩
  · left; simp [h]
  · right; right; rw [if_neg (by omega), abs_of_pos h]; exact ⟨h, rfl⟩

theorem abs_le_two_kappa (T : ℤ) : |T| ≤ 2 * kappa T := by
  unfold kappa; split_ifs with h
  · subst h; simp
  · rcases abs_cases T with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

/-- **`prop:obs-reduce`, degree bookkeeping.** `d ≥ 2r + 2α + 1 ≥ 2r + 3`, and a first drop at
`j = 2` with `d ≥ j(s+1) + 1` has `d ≥ 2s + 3`. -/
theorem obs_reduce_num {r α d s : ℤ} (hα : 1 ≤ α) (hd : 2 * r + 2 * α + 1 ≤ d)
    (hdj : 2 * (s + 1) + 1 ≤ d) : 2 * r + 3 ≤ d ∧ 2 * s + 3 ≤ d := by omega

/-- **`prop:obs-first`, the case `h₂ < 3r`.** With `h₂ = 2r + 1 + γ < 3r`, `s = r + η`,
`z ≥ η + 2`, `η ≥ 0`, `d = h₂ + s + z`: `γ ≤ r − 2`, `d ≥ 2r + 2γ + 3`, `d ≥ 4r + 1` if
`γ = r − 2` (the hypotheses of Theorem Q), and `r + γ ≤ 2r − 2`. -/
theorem obs_first_h2 {r γ η z d : ℤ} (hγ0 : 0 ≤ γ) (hγ : 2 * r + 1 + γ < 3 * r) (hη : 0 ≤ η)
    (hz : η + 2 ≤ z) (hd : d = (2 * r + 1 + γ) + (r + η) + z) :
    γ ≤ r - 2 ∧ 2 * r + 2 * γ + 3 ≤ d ∧ (γ = r - 2 → 4 * r + 1 ≤ d) ∧ r + γ ≤ 2 * r - 2 := by
  omega

/-- **`prop:obs-first`, numerical part.** Hypotheses supplied by the geometry:
`g > G(d, r+1)` (obstruction), first drop at `j = 3` with `h₂ ≥ 3r`, `s = h₃ − h₂ = r + η`,
`η ≥ 0`, `z = d − h₃ ≥ η + 2` (Lemma `lem:setup-drop`), `A ≥ 0`, the upper bound
`h₃ ≤ h⁰(3H) − h⁰(2H)` with `h⁰(3H) = 3d + 1 − g` (`H¹(3H) = 0`, Riemann–Roch), and
Proposition `prop:three-eta` in the form `η ≤ r − 2 → 2η ≥ r`.
Conclusions: `(eq:obs-h)`, `(eq:obs-h3)`, `(eq:obs-c)` and the final line. -/
theorem obs_first {r T c A η h2 h3 : ℤ} (hr : 2 ≤ r)
    (hG : piLastOf r (6 * r + T) < 9 * r + 3 * T + c) (hd3 : 2 * r + 3 ≤ 6 * r + T)
    (hh2 : 3 * r ≤ h2) (hs : h3 - h2 = r + η) (hη : 0 ≤ η) (hz : η + 2 ≤ 6 * r + T - h3)
    (hA : 0 ≤ A)
    (hh3 : h3 ≤ (3 * (6 * r + T) + 1 - (9 * r + 3 * T + c)) - (4 * r + 2 + A))
    (heta : η ≤ r - 2 → r ≤ 2 * η) :
    4 * r + η ≤ h3 ∧ h3 ≤ 5 * r - 1 - c - A ∧ r ≤ 2 * η ∧
      2 * c ≤ r - 2 - 2 * A ∧ |T| ≤ 2 * c ∧ kappa T ≤ c ∧
      1 ≤ c ∧ 2 * A ≤ r - 4 ∧ 5 * r + 2 ≤ 6 * r + T ∧ 6 * r + T ≤ 7 * r - 2 ∧ 4 ≤ r := by
  have h3a : 4 * r + η ≤ h3 := by omega
  have h3b : h3 ≤ 5 * r - 1 - c - A := by omega
  -- `d ≤ 8r − 2`, by Lemma `lem:obs-G`(b)
  have hd8 : 6 * r + T ≤ 8 * r - 2 := by
    by_contra hcon
    have := obsG_b (r := r) (d := 6 * r + T) hr (by omega)
    omega
  have hT : |T| ≤ 2 * r - 2 := by rw [abs_le]; constructor <;> omega
  have hk : kappa T ≤ c := by
    rw [obsG_a hr hT] at hG; omega
  have hk1 : 1 ≤ kappa T := by
    unfold kappa; split_ifs with h
    · norm_num
    · rcases abs_cases T with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  have hTk := abs_le_two_kappa T
  have heta' := heta (by omega)
  have hTa : |T| ≤ 2 * c := by omega
  rw [abs_le] at hTa
  refine ⟨h3a, h3b, heta', by omega, abs_le.2 hTa, hk, by omega, by omega, by omega, by omega,
    by omega⟩

/-! ### The residual model (§8.3) -/

/-- **`(eq:obs-pd)`.** From `h⁰(K−2H) = h⁰(2H) − (2d + 1 − g)` (Riemann–Roch and Serre
duality), `deg(K−2H) = 2g − 2 − 2d`, `h⁰(M) = h⁰(K−2H)`, `d' = deg(K−2H) − b`,
`p = h⁰(M) − 1`: `p = r + T + c + A`, `d' = 6r + 4T + 2c − 2 − b`,
`d' − 2p = 4r + 2T − 2 − 2A − b`. -/
theorem obs_pd {r T c A b p d' hK : ℤ}
    (hhK : hK = (4 * r + 2 + A) - (2 * (6 * r + T) + 1 - (9 * r + 3 * T + c)))
    (hp : p = hK - 1) (hd' : d' = 2 * (9 * r + 3 * T + c) - 2 - 2 * (6 * r + T) - b) :
    p = r + T + c + A ∧ d' = 6 * r + 4 * T + 2 * c - 2 - b ∧
      d' - 2 * p = 4 * r + 2 * T - 2 - 2 * A - b := by
  omega

/-- **`(eq:obs-lambda)`** and the side computations of the residual model. With
`h¹(H) = h⁰(H) − (d + 1 − g) = 4r + 1 + 2T + c` (`h⁰(H) = r + 2`), `dim W_C V ≤ h¹(H)` and
`λ = dim W_C V − (r + 2) − 2p`, and the constraints `(eq:obs-c)`:
`λ ≤ r − 1 − c − 2A ≤ min(r − 2, p − 1)`, `g − p = 8r + 2T − A > 0`, and
`(d' − 2p)/2 ≤ 2p − 1`. -/
theorem obs_lambda {r T c A b p d' WV : ℤ} (hr : 4 ≤ r) (hA : 0 ≤ A) (hc : 1 ≤ c)
    (hc2 : 2 * c ≤ r - 2 - 2 * A) (hT : |T| ≤ 2 * c) (hb : 0 ≤ b)
    (hp : p = r + T + c + A) (hd' : d' = 6 * r + 4 * T + 2 * c - 2 - b)
    (hWV : WV ≤ (r + 2) - (6 * r + T + 1 - (9 * r + 3 * T + c))) :
    WV - (r + 2) - 2 * p ≤ r - 1 - c - 2 * A ∧ r - 1 - c - 2 * A ≤ r - 2 ∧
      r - 1 - c - 2 * A ≤ p - 1 ∧ (9 * r + 3 * T + c) - p = 8 * r + 2 * T - A ∧
      0 < 8 * r + 2 * T - A ∧ d' - 2 * p ≤ 2 * (2 * p - 1) := by
  rw [abs_le] at hT
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **`(eq:obs-ey)` and the case `T ≤ 0`.** From `2y₀ ≤ d' − 2p`, `b ≥ 0`:
`y₀ ≤ 2r + T − 1 − A`; if moreover `deg S₀ ≥ 2r` and `deg S₀ ≤ e₀ ≤ y₀`, then `T > 0`. -/
theorem obs_ey {r T A b p d' y0 e0 degS : ℤ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hdp : d' - 2 * p = 4 * r + 2 * T - 2 - 2 * A - b) (hy : 2 * y0 ≤ d' - 2 * p)
    (hS : 2 * r ≤ degS) (hSe : degS ≤ e0) (he : e0 ≤ y0) :
    y0 ≤ 2 * r + T - 1 - A ∧ 0 < T := by omega

/-- **Lemma `lem:obs-irreg`, arithmetic.** `e₀ + 1 − p₀ ≤ h⁰ ≤ r + 1 + p₀` gives `2p₀ ≥ e₀ − r`. -/
theorem obs_irreg {r e0 p0 h0 : ℤ} (h1 : e0 + 1 - p0 ≤ h0) (h2 : h0 ≤ r + 1 + p0) :
    e0 - r ≤ 2 * p0 := by omega

/-- Castelnuovo's bound for degree `4r − 3` in `ℙ^r`: `π_0(4r−3, r) = 6r − 6`. -/
theorem pi0_four {r : ℤ} (hr : 2 ≤ r) : piOf (r - 1) 0 (4 * r - 3) = 6 * r - 6 := by
  rw [piOf_formula (m := 4) (ε := 0) le_rfl (by omega) le_rfl (by omega) (by ring)]
  norm_num
  rw [max_eq_left (by omega)]; ring

/-- `π_0(e, r)` is non-decreasing in `e`. -/
theorem pi0_mono {r e e' : ℤ} (hr : 2 ≤ r) (he : 1 ≤ e) (hee : e ≤ e') :
    piOf (r - 1) 0 e ≤ piOf (r - 1) 0 e' := by
  rw [← castSum_eq (r := r - 1) (by omega) he e'.toNat (by omega),
    ← castSum_eq (r := r - 1) (by omega) (by omega) e'.toNat (by omega)]
  exact Finset.sum_le_sum fun i _ => by omega

/-- **The case `T > 0` (§8.3), numerical part.** Let `T > 0`, `e₀ = 2r + x` with
`0 ≤ x ≤ T − 1 − A`, `T ≤ r − 2`. Then `x ≤ r − 3`, `d > 2e₀`, and
`π_0(e₀, r) ≤ π_0(4r − 3, r) = 6r − 6 < d` (so the points of `Γ` are smooth on `D₀`). -/
theorem obs_Tpos {r T A x : ℤ} (hr : 4 ≤ r) (hT : 0 < T) (hTr : T ≤ r - 2) (hA : 0 ≤ A)
    (hx0 : 0 ≤ x) (hx : x ≤ T - 1 - A) :
    x ≤ r - 3 ∧ 2 * (2 * r + x) < 6 * r + T ∧ 2 * r + x ≤ 4 * r - 3 ∧
      piOf (r - 1) 0 (2 * r + x) ≤ 6 * r - 6 ∧ 6 * r - 6 < 6 * r + T := by
  refine ⟨by omega, by omega, by omega, ?_, by omega⟩
  rw [← pi0_four (by omega)]
  exact pi0_mono (by omega) (by omega) (by omega)

/-- **The end of §8.3 (`T > 0`).** With `h⁰(3P|_{P₀}(−Γ)) ≥ h_{D₀}(3) − h₃`,
`h_{D₀}(3) ≥ h₂ + e₀`, `h₂ ≥ 3r`, `h₃ ≤ 5r − 1 − c − A`, the line bundle has
`h⁰ ≥ 1 + c + A + x` and degree `3e₀ − d = 3x − T`. Clifford (`2(h⁰ − 1) ≤ deg`, special case)
and Riemann–Roch (`h⁰ = deg + 1 − p₀`, non-special case) together with `2p₀ ≥ e₀ − r` are
contradictory. -/
theorem obs_Tpos_contra {r T c A x h2 h3 hD3 hL p0 : ℤ} (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hx0 : 0 ≤ x) (hx : x ≤ T - 1 - A) (hxr : x ≤ r - 3) (hh2 : 3 * r ≤ h2)
    (hh3 : h3 ≤ 5 * r - 1 - c - A) (hD : h2 + (2 * r + x) ≤ hD3) (hLb : hD3 - h3 ≤ hL)
    (hcase : 2 * (hL - 1) ≤ 3 * x - T ∨ hL = (3 * x - T) + 1 - p0)
    (hirr : (2 * r + x) - r ≤ 2 * p0) : False := by
  omega

/-! ### Comparison of the two models (§8.4) -/

/-- **`(eq:obs-prime)`.** With `R = p − 1`, `d' = 6R + T'`, `g = 9R + 3T' + c'`:
`T' = 4 − 2T − 4c − 6A − b`, `c' = 4c + 9A + 3b − 3`. -/
theorem obs_prime {r T c A b R T' c' : ℤ} (hR : R = r + T + c + A - 1)
    (hT' : 6 * r + 4 * T + 2 * c - 2 - b = 6 * R + T')
    (hc' : 9 * r + 3 * T + c = 9 * R + 3 * T' + c') :
    T' = 4 - 2 * T - 4 * c - 6 * A - b ∧ c' = 4 * c + 9 * A + 3 * b - 3 := by
  constructor <;> linarith

/-- **Lemma `lem:obs-ineq`.** Let `r ≥ 4`, `A ≥ 0`, `b ≥ 0`, with `(eq:obs-c)`:
`2c ≤ r − 2 − 2A`, `|T| ≤ 2c`, `c ≥ κ(T)`, and `(r, T, c) ≠ (4, −2, 1)`. Let
`R = r + T + c + A − 1`, `d' = 6r + 4T + 2c − 2 − b`, and assume `(X, M)` is a model:
`d' ≥ 2R + 3`. Then `g = 9r + 3T + c ≥ G(d', R + 1)`, with equality iff `A = b = 0` and
(`T = 2c` or `(T, c) = (−2, 1)`). -/
theorem obs_ineq {r T c A b : ℤ} (hr : 4 ≤ r) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hc2 : 2 * c ≤ r - 2 - 2 * A) (hT : |T| ≤ 2 * c) (hk : kappa T ≤ c)
    (hex : ¬ (r = 4 ∧ T = -2 ∧ c = 1))
    (hmodel : 2 * (r + T + c + A - 1) + 3 ≤ 6 * r + 4 * T + 2 * c - 2 - b) :
    piLastOf (r + T + c + A - 1) (6 * r + 4 * T + 2 * c - 2 - b) ≤ 9 * r + 3 * T + c ∧
      (piLastOf (r + T + c + A - 1) (6 * r + 4 * T + 2 * c - 2 - b) = 9 * r + 3 * T + c ↔
        A = 0 ∧ b = 0 ∧ (T = 2 * c ∨ (T = -2 ∧ c = 1))) := by
  have hT' := hT
  rw [abs_le] at hT'
  have hk1 : 1 ≤ c := by
    have := abs_le_two_kappa T
    unfold kappa at hk; split_ifs at hk with h
    · omega
    · rcases abs_cases T with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hk <;> omega
  set R0 := r + T + c - 1 with hR0
  set z0 := 4 * r + 2 * T with hz0
  have hR03 : 3 ≤ R0 := by omega
  -- `G(d', R+1) = 𝓑_{R0+A}(z0 − 2A − b) + R + 1`
  have hGd : piLastOf (r + T + c + A - 1) (6 * r + 4 * T + 2 * c - 2 - b) =
      obsB (R0 + A) (z0 - 2 * A - b) + (R0 + A + 1) := by
    rw [piLastOf_eq_obsB]
    congr 2 <;> omega
  -- the two monotonicity steps
  have hm1 : obsB (R0 + A) (z0 - 2 * A - b) ≤ obsB R0 (z0 - 2 * A - b) := by
    have := obsB_mono_r' (r := R0) (z := z0 - 2 * A - b) (by omega) (by omega) A.toNat
    rwa [Int.toNat_of_nonneg hA] at this
  have hm2 : obsB R0 (z0 - 2 * A - b) + (2 * A + b) ≤ obsB R0 z0 := by
    have := obsB_succ_z' (r := R0) (z := z0 - 2 * A - b) (by omega) (by omega) (2 * A + b).toNat
    rwa [Int.toNat_of_nonneg (by omega), show z0 - 2 * A - b + (2 * A + b) = z0 by ring] at this
  -- `Δ₀ = 8r + 2T − 𝓑_{R0}(z0) = c'₀ + 1 − κ(T'₀)` by Lemma `lem:obs-G`(a) in dimension `R0`
  set T0 := 4 - 2 * T - 4 * c with hT0
  have hT0R : |T0| ≤ 2 * R0 - 2 := by rw [abs_le]; constructor <;> omega
  have hB0 : obsB R0 z0 = 9 * R0 + 3 * T0 - 1 + kappa T0 - (R0 + 1) := by
    have := obsG_a (r := R0) (T := T0) (by omega) hT0R
    unfold obsB
    rw [show 2 * R0 + z0 = 6 * R0 + T0 by omega, this]
  -- the value of `κ(T'₀)` and of `Δ₀`
  have hΔ : 0 ≤ 8 * r + 2 * T - obsB R0 z0 ∧
      (8 * r + 2 * T - obsB R0 z0 = 0 ↔ (T = 2 * c ∨ (T = -2 ∧ c = 1))) := by
    rw [hB0]
    rcases kappa_cases T with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases kappa_cases T0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h2] at hk <;> rw [h4] <;> constructor <;> (try constructor) <;> omega
  rw [hGd]
  obtain ⟨hΔ0, hΔe⟩ := hΔ
  constructor
  · omega
  · constructor
    · intro heq
      have hA0 : A = 0 := by omega
      have hb0 : b = 0 := by omega
      exact ⟨hA0, hb0, hΔe.1 (by omega)⟩
    · rintro ⟨rfl, rfl, h⟩
      have := hΔe.2 h
      simp only [add_zero, sub_zero, mul_zero] at hm1 hm2 ⊢
      omega

/-! ### Theorem `thm:obs-shape`, numerical steps -/

/-- **`thm:obs-shape`, the case `c ≥ 2`.** With `(eq:obs-prime)` and `T ≥ −2c`:
`c' > c` and `2c' − T' = 12c + 2T + 24A + 7b − 10 ≥ 8c − 10 > 0`. -/
theorem obs_shape_c2 {T c A b : ℤ} (hc : 2 ≤ c) (hT : -(2 * c) ≤ T) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    c < 4 * c + 9 * A + 3 * b - 3 ∧
      2 * (4 * c + 9 * A + 3 * b - 3) - (4 - 2 * T - 4 * c - 6 * A - b) =
        12 * c + 2 * T + 24 * A + 7 * b - 10 ∧
      8 * c - 10 ≤ 12 * c + 2 * T + 24 * A + 7 * b - 10 ∧ 0 < 8 * c - 10 := by
  omega

/-- **`thm:obs-shape`: the invariant `c` is bounded.** For an obstruction, `T ≥ 2 − 2r`
(`d ≥ 4r + 2`), so `g = 9r + 3T + c ≥ 3r + 6 + c > c`. -/
theorem obs_shape_bound {r T c : ℤ} (hr : 2 ≤ r) (hT : 2 - 2 * r ≤ T) :
    3 * r + 6 + c ≤ 9 * r + 3 * T + c ∧ c < 9 * r + 3 * T + c := by omega

/-- **`thm:obs-shape`, the exceptional case `(r, T, c) = (4, −2, 1)`.** Here `d = 22`,
`g = 31`, `A = 0`, `R = 2`, `d' = 16 − b`; if `b ≥ 1` then `G(d', 3) ≤ G(15, 3) = 28 < g`
for every `d' ≥ 2R + 3 = 7`. (For `b = 0`, `G(16, 3) = 33 > g`.) -/
theorem obs_shape_exc {A b : ℤ} (hA : 0 ≤ A) (hc2 : 2 * 1 ≤ 4 - 2 - 2 * A) (hb : 1 ≤ b)
    (hmodel : 2 * 2 + 3 ≤ 16 - b) :
    A = 0 ∧ 6 * 4 + (-2) = 22 ∧ 9 * 4 + 3 * (-2) + 1 = 31 ∧ 4 + (-2) + 1 + A - 1 = 2 ∧
      piLastOf 2 15 = 28 ∧ piLastOf 2 (16 - b) < 31 ∧ piLastOf 2 16 = 33 := by
  refine ⟨by omega, by norm_num, by norm_num, by omega, by decide, ?_, by decide⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = 16 - b := ⟨(16 - b).toNat, by omega⟩
  rw [← hn]
  have : n ≤ 15 := by omega
  have : 7 ≤ n := by omega
  interval_cases n <;> decide

/-- **`thm:obs-shape`, the case `c = 1`, `A + b > 0`.** Then `c' = 1 + 9A + 3b ≥ 2` and
`2c' > T'` (using `T ≥ −2`). -/
theorem obs_shape_c1 {T A b : ℤ} (hT : -2 ≤ T) (hA : 0 ≤ A) (hb : 0 ≤ b) (hAb : 0 < A + b) :
    2 ≤ 4 * 1 + 9 * A + 3 * b - 3 ∧
      (4 - 2 * T - 4 * 1 - 6 * A - b) < 2 * (4 * 1 + 9 * A + 3 * b - 3) := by omega

/-- **`thm:obs-shape`, `T = ±1`.** With `c = 1`, `A = b = 0`: `(T', c') = (∓2, 1)`. -/
theorem obs_shape_pm1 {T : ℤ} (hT : T = 1 ∨ T = -1) :
    4 - 2 * T - 4 * 1 - 6 * 0 - 0 = -(2 * T) ∧ 4 * 1 + 9 * 0 + 3 * 0 - 3 = 1 := by omega

/-- **`thm:obs-shape`, the final list.** Under `(eq:obs-c)` (`r ≥ 4`, `2c ≤ r − 2`,
`|T| ≤ 2c`, `c ≥ κ(T)`) and the outcome of the descent (`c ≥ 2 → T = 2c`): either `T = 2c` with
`1 ≤ c ≤ (r−2)/2`, or `c = 1` and `T ∈ {−2, −1, 1}`; in all cases `g = G(d, r+1) + 1`. -/
theorem obs_shape_final {r T c : ℤ} (hr : 4 ≤ r) (hc2 : 2 * c ≤ r - 2) (hT : |T| ≤ 2 * c)
    (hk : kappa T ≤ c) (hdesc : 2 ≤ c → T = 2 * c) :
    ((T = 2 * c ∧ 1 ≤ c ∧ 2 * c ≤ r - 2) ∨ (c = 1 ∧ (T = -2 ∨ T = -1 ∨ T = 1))) ∧
      9 * r + 3 * T + c = piLastOf r (6 * r + T) + 1 := by
  have hT2 : |T| ≤ 2 * r - 2 := by omega
  rw [obsG_a (by omega) hT2]
  unfold kappa at hk ⊢
  rw [abs_le] at hT
  split_ifs at hk ⊢ with h
  · omega
  · rcases abs_cases T with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hk ⊢ <;>
      rcases le_or_gt 2 c with hc | hc
    · have := hdesc hc; constructor <;> omega
    · constructor <;> omega
    · have := hdesc hc; omega
    · constructor <;> omega

/-! ### The introduction: the single inequality does not suffice -/

/-- **Introduction, `α = r − 1`, `d ∈ {4r − 1, 4r}`.** Here `d ≥ 2r + 2α + 1`, and
`π_{r−1}(d, r+1) < G(d, r+1)`: `π_{r−1}(4r−1) = 4r − 3 < 4r − 2 = G(4r−1)` and
`π_{r−1}(4r) = 4r − 1 < 4r + 1 = G(4r)`. So a curve of genus `G(d, r+1)` satisfies
`g > π_α` but not `(H_α)`. (The existence of such curves lying on no surface of degree
`≤ 2r − 2` is geometric, cited from [D].) -/
theorem intro_single {r : ℤ} (hr : 2 ≤ r) :
    2 * r + 2 * (r - 1) + 1 ≤ 4 * r - 1 ∧
      piOf r (r - 1) (4 * r - 1) = 4 * r - 3 ∧ piLastOf r (4 * r - 1) = 4 * r - 2 ∧
      piOf r (r - 1) (4 * r) = 4 * r - 1 ∧ piLastOf r (4 * r) = 4 * r + 1 := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [piOf_formula (m := 2) (ε := 0) (by omega) (by omega) le_rfl (by omega) (by ring)]
    norm_num; first | omega | (rw [max_eq_left (by omega)]; omega)
  · rw [piLastOf_formula (m := 1) (ε := 2 * r - 2) (by omega) (by omega) (by omega) (by ring)]
    norm_num; first | omega | (split_ifs <;> omega)
  · rw [piOf_formula (m := 2) (ε := 1) (by omega) (by omega) (by omega) (by omega) (by ring)]
    norm_num; first | omega | (rw [max_eq_left (by omega)]; omega)
  · rw [piLastOf_formula (m := 1) (ε := 2 * r - 1) (by omega) (by omega) (by omega) (by ring)]
    norm_num; first | omega | (split_ifs <;> omega)

end Castelnuovo.GNum
