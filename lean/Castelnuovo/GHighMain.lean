import Castelnuovo.GHighProd
import Castelnuovo.GNumHigh

/-!
# Genus paper, §3 (`secD_high.tex`): the Veronese re-embedding and the input of Theorem Q

Let `W ⊆ L^Γ` (with `1 ∈ W`, `dim W = r + 1`) be in symmetric position (`AltSym`), and let the
first drop for the index `α` occur at `j ≥ 4`. The space `W' = W^a` is the space of linear forms
of the Veronese image `Γ^{(a)} ⊂ ℙ^R`, `R = h_a − 1`, with `dim W'² = h_{2a}`.

* `high_ordinary_Q` (Proposition `prop:high-ordinary`, `α < r`, `a = ⌊j/2⌋`): `W^a` satisfies the
  hypotheses of Theorem Q (`QInput`), with `γ ≤ R − 3` and `R + γ = h_{2a} − h_a`.
* `high_last_Q` (Proposition `prop:high-last`, `α = r ≥ 4`, `a = 2`): either `Γ` is in the
  exceptional family `(eq:high-family)`, or `W²` satisfies `QInput` with `R + γ = h₄ − h₂`.

The numerical part is `GNum.high_ordinary` / `GNum.high_last`; here the product bound, the bound
`h_i ≤ d`, and the consequences of the first drop are supplied from the linear algebra.
Outside inputs: the genus inequality `hgen`; for `α = r` the rational normal curve lemma
(`lem:high-rnc`) in numerical form `hrnc`. The curves (Theorem Q itself, the pullback lemma
`lem:high-pullback`, the degree lemma `lem:high-degree`) are not part of this file.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.GHigh

open Module Castelnuovo.Q

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- The hypotheses of Theorem Q for a space of linear forms `W'` on `Γ`: `dim W' = R + 1`,
`dim W'² = 2R + 1 + γ`, `γ ≤ R − 2`, symmetric position, and
`d ≥ 2R + 2γ + 3 + 2ε` with `ε = [γ = R − 2]`. -/
structure QInput (W' : Submodule L (Γ → L)) (R γ : ℕ) : Prop where
  one_mem : (1 : Γ → L) ∈ W'
  finrank_W : finrank L W' = R + 1
  finrank_W2 : finrank L ↥(W' ^ 2) = 2 * R + 1 + γ
  hγ : γ + 2 ≤ R
  sym : AltSym W'
  card : 2 * R + 2 * γ + 3 + 2 * (if γ + 2 = R then 1 else 0) ≤ Fintype.card Γ

/-- A `QInput` is a `Setting` of Theorem Q (together with the point count `card`). -/
def QInput.toSetting {W' : Submodule L (Γ → L)} {R γ : ℕ} (h : QInput W' R γ) : Setting L Γ where
  W := W'
  r := R
  γ := γ
  one_mem := h.one_mem
  finrank_W := h.finrank_W
  finrank_W2 := h.finrank_W2
  hγ := h.hγ
  full := fun π hπ => h.sym π (by convert hπ)

@[simp] theorem QInput.toSetting_W {W' : Submodule L (Γ → L)} {R γ : ℕ} (h : QInput W' R γ) :
    h.toSetting.W = W' := rfl

/-- The point count of `QInput`, in the notation of `Setting` (`d ≥ 2r + 2γ + 3 + 2ε`). -/
theorem QInput.card_setting {W' : Submodule L (Γ → L)} {R γ : ℕ} (h : QInput W' R γ) :
    2 * h.toSetting.r + 2 * h.toSetting.γ + 3 + 2 * h.toSetting.ε ≤ Fintype.card Γ := by
  have := h.card
  simp only [Setting.ε]
  exact this

/-- `QInput` for `W^a` from the integer inequalities on the Hilbert function. -/
theorem qinput_of {W : Submodule L (Γ → L)} (h1 : (1 : Γ → L) ∈ W) (hs : AltSym W) {a : ℕ}
    (ha : 1 ≤ a) (hγ0 : 0 ≤ hilb W (2 * a) - 2 * hilb W a + 1)
    (hγR : hilb W (2 * a) - 2 * hilb W a + 1 + 2 ≤ hilb W a - 1)
    (hcard : 2 * (hilb W a - 1) + 2 * (hilb W (2 * a) - 2 * hilb W a + 1) + 3 +
      2 * (if hilb W (2 * a) - 2 * hilb W a + 1 = (hilb W a - 1) - 2 then 1 else 0) ≤
        (Fintype.card Γ : ℤ)) :
    ∃ R γ : ℕ, QInput (W ^ a) R γ ∧ (R : ℤ) = hilb W a - 1 ∧
      (γ : ℤ) = hilb W (2 * a) - 2 * hilb W a + 1 := by
  obtain ⟨γ, hγ⟩ := Int.eq_ofNat_of_zero_le hγ0
  have hne : 0 < Fintype.card Γ := by
    have : 0 ≤ hilb W a := by unfold hilb; positivity
    split_ifs at hcard <;> omega
  haveI : Nonempty Γ := Fintype.card_pos_iff.1 hne
  have hfa := one_le_finrank (one_mem_pow h1 a)
  have hsq : (W ^ a) ^ 2 = W ^ (2 * a) := by rw [← pow_mul, Nat.mul_comm a 2]
  have hRz : ((finrank L ↥(W ^ a) - 1 : ℕ) : ℤ) = hilb W a - 1 := by unfold hilb; omega
  refine ⟨finrank L ↥(W ^ a) - 1, γ, ⟨one_mem_pow h1 a, by omega, ?_, by omega, hs.pow ha, ?_⟩,
    hRz, hγ.symm⟩
  · rw [hsq]
    have : hilb W (2 * a) = (finrank L ↥(W ^ (2 * a)) : ℤ) := rfl
    have : hilb W a = (finrank L ↥(W ^ a) : ℤ) := rfl
    omega
  · split_ifs at hcard ⊢ <;> omega

/-- **Proposition `prop:high-ordinary`, the input of Theorem Q.** -/
theorem high_ordinary_Q {W : Submodule L (Γ → L)} {r α j : ℕ} (h1 : (1 : Γ → L) ∈ W)
    (hW : finrank L W = r + 1) (hs : AltSym W) (hr : 2 ≤ r) (hα : 1 ≤ α) (hαr : α < r)
    (J : ℕ) (hJ : (Fintype.card Γ : ℤ) ≤ J)
    (hgen : piOf r α (Fintype.card Γ) <
      ∑ i ∈ Finset.Icc 1 J, ((Fintype.card Γ : ℤ) - hilb W i))
    (hj : 4 ≤ j) (hdrop : GNum.IsFirstDrop r α (hilb W) j)
    (hjd : hilb W j < Fintype.card Γ) :
    ∃ R γ : ℕ, QInput (W ^ (j / 2)) R γ ∧ γ + 3 ≤ R ∧
      (R + γ : ℤ) = hilb W (2 * (j / 2)) - hilb W (j / 2) := by
  have hh1 : hilb W 1 = r + 1 := hilb_one hW
  have hd : 3 ≤ Fintype.card Γ := by
    have := hilb_mono h1 (show 1 ≤ j by omega); omega
  have hprod := hilb_prod h1 hs hd
  have hαr' : (α : ℤ) < r := by exact_mod_cast hαr
  unfold GNum.IsFirstDrop at hdrop
  rw [if_pos hαr'] at hdrop
  obtain ⟨-, hbefore, hs'⟩ := hdrop
  have hsj : (r : ℤ) ≤ hilb W j - hilb W (j - 1) := by
    have := hprod (j - 1) 1 (by omega) le_rfl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j), hh1] at this
    omega
  obtain ⟨hγ0, hγR, hcount⟩ := GNum.high_ordinary (h := hilb W) (d := Fintype.card Γ)
    (by exact_mod_cast hr) (by exact_mod_cast hα) (by exact_mod_cast hαr) (by omega) hh1
    hprod hilb_le J hJ hgen hj hbefore hsj hs' hjd
  obtain ⟨R, γ, hQ, hR, hγ⟩ := qinput_of h1 hs (a := j / 2) (by omega) hγ0 (by omega)
    (by split_ifs <;> omega)
  exact ⟨R, γ, hQ, by omega, by omega⟩

/-- **Proposition `prop:high-last`, the input of Theorem Q.** -/
theorem high_last_Q {W : Submodule L (Γ → L)} {r j : ℕ} (h1 : (1 : Γ → L) ∈ W)
    (hW : finrank L W = r + 1) (hs : AltSym W) (hr : 4 ≤ r)
    (J : ℕ) (hJ : (Fintype.card Γ : ℤ) + 1 ≤ J)
    (hgen : piLastOf r (Fintype.card Γ) <
      ∑ i ∈ Finset.Icc 1 J, ((Fintype.card Γ : ℤ) - hilb W i))
    (hj : 4 ≤ j) (hdrop : GNum.IsFirstDrop r r (hilb W) j)
    (hjd : hilb W j < Fintype.card Γ)
    (hrnc : hilb W 5 ≤ hilb W 4 + r → hilb W 5 ≤ (Fintype.card Γ : ℤ) - 2 →
      hilb W 2 = min (Fintype.card Γ : ℤ) (2 * r + 1)) :
    (∃ u : ℤ, 1 ≤ u ∧ u ≤ (r : ℤ) - 1 ∧ (Fintype.card Γ : ℤ) = 6 * r + 2 * u ∧
        hilb W 2 = 3 * r ∧ hilb W 3 = 5 * r ∧ hilb W 4 = 6 * r - 1 + u) ∨
      ∃ R γ : ℕ, QInput (W ^ 2) R γ ∧ (R + γ : ℤ) = hilb W 4 - hilb W 2 := by
  have hh1 : hilb W 1 = r + 1 := hilb_one hW
  have hd : 3 ≤ Fintype.card Γ := by
    have := hilb_mono h1 (show 1 ≤ j by omega); omega
  have hprod := hilb_prod h1 hs hd
  unfold GNum.IsFirstDrop at hdrop
  rw [if_neg (lt_irrefl _)] at hdrop
  rcases hdrop with ⟨rfl, -⟩ | ⟨-, h21, hmid, -⟩
  · omega
  have h2 : 3 * (r : ℤ) ≤ hilb W 2 := by omega
  have h3 : 5 * (r : ℤ) ≤ hilb W 3 := by
    have := hmid 3 le_rfl (by omega)
    rw [show (3 : ℕ) - 1 = 2 from rfl] at this
    omega
  have h4d : hilb W 4 < Fintype.card Γ := lt_of_le_of_lt (hilb_mono h1 hj) hjd
  rcases GNum.high_last (h := hilb W) (d := Fintype.card Γ) (by exact_mod_cast hr) hh1 hprod
    hilb_le J hJ hgen h2 h3 h4d hrnc with hfam | ⟨hγ0, hγR, hcount⟩
  · exact Or.inl hfam
  · right
    obtain ⟨R, γ, hQ, hR, hγ⟩ := qinput_of h1 hs (a := 2) (by norm_num)
      (by rw [show 2 * 2 = 4 from rfl]; omega) (by rw [show 2 * 2 = 4 from rfl]; omega)
      (by rw [show 2 * 2 = 4 from rfl]; exact hcount)
    rw [show 2 * 2 = 4 from rfl] at hγ
    exact ⟨R, γ, hQ, by omega⟩

end Castelnuovo.GHigh
