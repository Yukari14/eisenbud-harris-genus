import Castelnuovo.GNumSetup

/-!
# Genus paper, §8: the bound `G` near degree `6r` (Lemma `lem:obs-G`) and `β_*`

Source: `secG_obstruction.tex` of the genus manuscript, Lemmas `lem:obs-G`, `lem:obs-betastar`.

* `obsB r z = G(2r+z, r+1) − (r+1)` is `𝓑_r(z)`.
* `obsG_c_formula`, `obsG_c_max`: the closed formula of (c), with the maximum over all integers
  attained at `i₀ = ⌊(z−1)/2r⌋`.
* `obsB_mono_r`, `obsB_succ_z`: the two monotonicity properties of (c).
* `obsG_a`, `obsG_b`: parts (a), (b).
* `obs_betastar`: Lemma `lem:obs-betastar`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.header false

namespace Castelnuovo.GNum

/-- `κ(T) = ⌈|T|/2⌉` for `T ≠ 0`, `κ(0) = 2`. -/
def kappa (T : ℤ) : ℤ := if T = 0 then 2 else (|T| + 1) / 2

/-- `𝓑_r(z) = G(2r + z, r + 1) − (r + 1)`. -/
def obsB (r z : ℤ) : ℤ := piLastOf r (2 * r + z) - (r + 1)

/-- `f(i) = iz − r i (i+1)`. -/
def fq (r z i : ℤ) : ℤ := i * z - r * i * (i + 1)

/-- The maximizer `i₀ = ⌊(z − 1)/2r⌋`. -/
def i0 (r z : ℤ) : ℤ := (z - 1) / (2 * r)

theorem i0_spec {r z : ℤ} (hr : 1 ≤ r) :
    2 * r * i0 r z ≤ z - 1 ∧ z - 1 < 2 * r * i0 r z + 2 * r := by
  have hE : 0 < 2 * r := by omega
  have h1 := Int.emod_nonneg (z - 1) hE.ne'
  have h2 := Int.emod_lt_of_pos (z - 1) hE
  have h3 := Int.mul_ediv_add_emod (z - 1) (2 * r)
  unfold i0; constructor <;> linarith

theorem i0_nonneg {r z : ℤ} (hr : 1 ≤ r) (hz : 1 ≤ z) : 0 ≤ i0 r z :=
  Int.ediv_nonneg (by omega) (by omega)

/-- **`lem:obs-G`(c), the maximum.** `f(i) ≤ f(i₀)` for every integer `i`. -/
theorem obsG_c_max {r z : ℤ} (hr : 1 ≤ r) (i : ℤ) : fq r z i ≤ fq r z (i0 r z) := by
  obtain ⟨h1, h2⟩ := i0_spec (z := z) hr
  set a := i0 r z
  have key : fq r z a - fq r z i = (a - i) * (z - r * (a + i + 1)) := by unfold fq; ring
  rcases lt_trichotomy i a with h | h | h
  · have : r * (a + i + 1) ≤ r * (2 * a) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have : 0 ≤ (a - i) * (z - r * (a + i + 1)) := mul_nonneg (by omega) (by nlinarith)
    linarith
  · rw [h]
  · have : r * (2 * a + 2) ≤ r * (a + i + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have : 0 ≤ (a - i) * (z - r * (a + i + 1)) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)
    linarith

/-- `2r ∣ z` iff the remainder of `z − 1` is `2r − 1`. -/
theorem dvd_iff_eps {r z : ℤ} (hr : 1 ≤ r) :
    z % (2 * r) = 0 ↔ z - 1 - 2 * r * i0 r z = 2 * r - 1 := by
  obtain ⟨h1, h2⟩ := i0_spec (z := z) hr
  have e : z = (z - 1 - 2 * r * i0 r z + 1) + 2 * r * i0 r z := by ring
  constructor
  · intro h
    rw [e, Int.add_mul_emod_self_left] at h
    by_contra hne
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  · intro h
    rw [e, Int.add_mul_emod_self_left, h]
    simp

/-- **`lem:obs-G`(c), the formula.** For `r ≥ 1`, `z ≥ 1`:
`𝓑_r(z) = z − 1 + ⌊(z−1)/2⌋ + f(i₀) + 2·[2r ∣ z]`, and `f(i₀) = max_i f(i)` by `obsG_c_max`. -/
theorem obsG_c_formula {r z : ℤ} (hr : 1 ≤ r) (hz : 1 ≤ z) :
    obsB r z = z - 1 + (z - 1) / 2 + fq r z (i0 r z) +
      2 * (if z % (2 * r) = 0 then 1 else 0) := by
  obtain ⟨h1, h2⟩ := i0_spec (z := z) hr
  have h0 := i0_nonneg hr hz
  unfold obsB
  rw [piLastOf_formula (m := i0 r z + 1) (ε := z - 1 - 2 * r * i0 r z) hr (by omega) (by omega)
    (by ring)]
  have hc := two_mul_choose_two (i0 r z + 1)
  have hif : (if z - 1 - 2 * r * i0 r z = 2 * r - 1 then (1 : ℤ) else 0) =
      (if z % (2 * r) = 0 then 1 else 0) := by
    simp only [dvd_iff_eps hr]
  rw [hif]
  unfold fq
  set a := i0 r z
  have e1 : (a + 1) * (a + 1 - 1) / 2 * (2 * r) = r * ((a + 1) * a) := by
    have : (a + 1) * (a + 1 - 1) / 2 * (2 * r) = r * (2 * ((a + 1) * (a + 1 - 1) / 2)) := by ring
    rw [this, hc]; ring
  rw [e1]
  have e2 : (z - 1 - 2 * r * a + 2) / 2 = (z - 1) / 2 + 1 - r * a := by
    rw [show 2 * r * a = 2 * (r * a) by ring]; omega
  rw [e2]
  ring

/-- The other maximizer: if `2r ∣ z` then `f(i₀ + 1) = f(i₀)`. -/
theorem fq_tie {r z : ℤ} (hr : 1 ≤ r) (hdvd : z % (2 * r) = 0) :
    fq r z (i0 r z + 1) = fq r z (i0 r z) := by
  have := (dvd_iff_eps hr).1 hdvd
  unfold fq
  generalize i0 r z = a at this ⊢
  have hz : z = 2 * r * (a + 1) := by linarith
  subst hz; ring

/-- **`lem:obs-G`(c): `r ↦ 𝓑_r(z)` is non-increasing.** -/
theorem obsB_mono_r {r z : ℤ} (hr : 1 ≤ r) (hz : 1 ≤ z) : obsB (r + 1) z ≤ obsB r z := by
  rw [obsG_c_formula (by omega) hz, obsG_c_formula hr hz]
  set i1 := i0 (r + 1) z
  have hi1 : 0 ≤ i1 := i0_nonneg (by omega) hz
  have hmax := obsG_c_max (z := z) hr (i1 + 1)
  have hmax' := obsG_c_max (z := z) hr i1
  split_ifs with ha hb hb
  · have : fq (r + 1) z i1 ≤ fq r z i1 := by unfold fq; nlinarith
    linarith
  · -- the new indicator: use the other maximizer `i₁ + 1`
    have ht := fq_tie (r := r + 1) (z := z) (by omega) ha
    have : fq (r + 1) z (i1 + 1) + 2 ≤ fq r z (i1 + 1) := by unfold fq; nlinarith
    linarith
  · have : fq (r + 1) z i1 ≤ fq r z i1 := by unfold fq; nlinarith
    linarith
  · have : fq (r + 1) z i1 ≤ fq r z i1 := by unfold fq; nlinarith
    linarith

/-- **`lem:obs-G`(c): `𝓑_r(z + 1) ≥ 𝓑_r(z) + 1`.** -/
theorem obsB_succ_z {r z : ℤ} (hr : 1 ≤ r) (hz : 1 ≤ z) : obsB r z + 1 ≤ obsB r (z + 1) := by
  rw [obsG_c_formula hr hz, obsG_c_formula hr (by omega)]
  obtain ⟨h1, h2⟩ := i0_spec (z := z) hr
  have h0 := i0_nonneg hr hz
  have hm := obsG_c_max (z := z + 1) hr (i0 r z)
  have hm' := obsG_c_max (z := z + 1) hr (i0 r z + 1)
  have hshift : fq r (z + 1) (i0 r z) = fq r z (i0 r z) + i0 r z := by unfold fq; ring
  have hshift' : fq r (z + 1) (i0 r z + 1) = fq r z (i0 r z + 1) + (i0 r z + 1) := by
    unfold fq; ring
  have hz1 : (z + 1 - 1) / 2 ≥ (z - 1) / 2 := by omega
  split_ifs with ha hb hb
  · -- `2r` divides both `z` and `z + 1`: impossible
    exfalso
    have := (dvd_iff_eps hr).1 ha
    have e : (z + 1) % (2 * r) = 1 := by
      rw [show z + 1 = 1 + 2 * r * (i0 r z + 1) by linarith, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · -- `2r ∣ z`: use the other maximizer `i₀ + 1`, and `z` is even
    have ht := fq_tie (z := z) hr ha
    have := (dvd_iff_eps hr).1 ha
    have hev : (z + 1 - 1) / 2 = (z - 1) / 2 + 1 := by
      have : z = 2 * (r * (i0 r z + 1)) := by linarith
      omega
    linarith
  · linarith
  · linarith

/-- Iterating: `𝓑_{r+n}(z) ≤ 𝓑_r(z)`. -/
theorem obsB_mono_r' {r z : ℤ} (hr : 1 ≤ r) (hz : 1 ≤ z) :
    ∀ n : ℕ, obsB (r + n) z ≤ obsB r z
  | 0 => by simp
  | n + 1 => by
    have := obsB_mono_r (r := r + n) (by omega) hz
    push_cast; rw [← add_assoc]
    exact this.trans (obsB_mono_r' hr hz n)

/-- Iterating: `𝓑_r(z) + n ≤ 𝓑_r(z + n)`. -/
theorem obsB_succ_z' {r z : ℤ} (hr : 1 ≤ r) (hz : 1 ≤ z) :
    ∀ n : ℕ, obsB r z + n ≤ obsB r (z + n)
  | 0 => by simp
  | n + 1 => by
    have := obsB_succ_z (r := r) (z := z + n) hr (by omega)
    have := obsB_succ_z' hr hz n
    have e : z + ((n + 1 : ℕ) : ℤ) = z + n + 1 := by push_cast; ring
    rw [e]; push_cast; linarith

/-- `G` in terms of `𝓑`. -/
theorem piLastOf_eq_obsB (r d : ℤ) : piLastOf r d = obsB r (d - 2 * r) + (r + 1) := by
  unfold obsB; ring_nf

/-- **`lem:obs-G`(a).** For `r ≥ 2` and `|T| ≤ 2r − 2`, `G(6r + T, r + 1) = 9r + 3T − 1 + κ(T)`. -/
theorem obsG_a {r T : ℤ} (hr : 2 ≤ r) (hT : |T| ≤ 2 * r - 2) :
    piLastOf r (6 * r + T) = 9 * r + 3 * T - 1 + kappa T := by
  unfold kappa
  rcases abs_cases T with ⟨hTa, hT0⟩ | ⟨hTa, hT0⟩ <;> rw [hTa] at hT ⊢
  · rcases eq_or_lt_of_le hT0 with h | h
    · subst h
      rw [piLastOf_formula (m := 2) (ε := 2 * r - 1) (by omega) (by omega) (by omega) (by ring)]
      norm_num; omega
    · rw [piLastOf_formula (m := 3) (ε := T - 1) (by omega) (by omega) (by omega) (by ring)]
      rw [ite_cond_eq_false _ _ <| eq_false (by omega), ite_cond_eq_false _ _ <| eq_false (by omega)]
      norm_num; omega
  · rw [piLastOf_formula (m := 2) (ε := 2 * r + T - 1) (by omega) (by omega) (by omega)
      (by ring)]
    rw [ite_cond_eq_false _ _ <| eq_false (by omega), ite_cond_eq_false _ _ <| eq_false (by omega)]
    norm_num; omega

/-- **`lem:obs-G`(b).** For `d ≥ 8r − 1`, `G(d, r + 1) ≥ 3d − 8r − 1`. -/
theorem obsG_b {r d : ℤ} (hr : 2 ≤ r) (hd : 8 * r - 1 ≤ d) : 3 * d - 8 * r - 1 ≤ piLastOf r d := by
  rw [piLastOf_eq_obsB, obsG_c_formula (by omega) (by omega)]
  have := obsG_c_max (z := d - 2 * r) (by omega : 1 ≤ r) 2
  unfold fq at this ⊢
  have h2 : 0 ≤ 2 * (if (d - 2 * r) % (2 * r) = 0 then (1 : ℤ) else 0) := by split_ifs <;> norm_num
  have h3 : 3 * r - 1 ≤ (d - 2 * r - 1) / 2 := by omega
  linarith

/-! ### Lemma `lem:obs-betastar` -/

/-- `β_* = min(r, ⌊(d − 2r − 1)/2⌋)`. -/
def betaStar (r d : ℤ) : ℤ := min r ((d - 2 * r - 1) / 2)

/-- **Lemma `lem:obs-betastar`.** For `d ≥ 2r + 3`: `1 ≤ β_* ≤ r`, `d ≥ 2r + 2β_* + 1`, and
`π_β(d, r+1) ≤ G(d, r+1)` for `β_* ≤ β ≤ r`. -/
theorem obs_betastar {r d : ℤ} (hr : 2 ≤ r) (hd : 2 * r + 3 ≤ d) :
    1 ≤ betaStar r d ∧ betaStar r d ≤ r ∧ 2 * r + 2 * betaStar r d + 1 ≤ d ∧
      ∀ β, betaStar r d ≤ β → β ≤ r → piAt r β d ≤ piLastOf r d := by
  unfold betaStar
  refine ⟨by omega, by omega, by omega, fun β h1 h2 => ?_⟩
  unfold piAt
  split_ifs with hβ
  · exact le_rfl
  have hβr : β < r := lt_of_le_of_ne h2 hβ
  -- here `d ≤ 4r`; write `d = 2r + 1 + E`, `2 ≤ E ≤ 2r − 1`
  have hd4 : d ≤ 4 * r := by omega
  have hG : d - r + (d - 2 * r - 1) / 2 ≤ piLastOf r d := by
    rw [piLastOf_formula (m := 1) (ε := d - 1 - 2 * r) (by omega) (by omega) (by omega)
      (by ring)]
    norm_num; split_ifs <;> omega
  rcases eq_or_lt_of_le (show (d - 2 * r - 1) / 2 ≤ β by omega) with hb | hb
  · -- `β = ⌊E/2⌋`: `m_β = 2`, `ε_β = E − 2β ∈ {0, 1}`
    rw [piOf_formula (m := 2) (ε := d - 1 - 2 * (r + β)) (by omega) hβr (by omega) (by omega)
      (by ring)]
    norm_num
    have : (β - r + 1 + (d - 1 - 2 * (r + β))) / 2 ≤ 0 := by omega
    rw [max_eq_left this]
    omega
  · -- `E/2 < β < r`: `m_β = 1`, `ε_β = r + E − β`
    rw [piOf_formula (m := 1) (ε := d - 1 - (r + β)) (by omega) hβr (by omega) (by omega)
      (by ring)]
    norm_num
    omega

end Castelnuovo.GNum
