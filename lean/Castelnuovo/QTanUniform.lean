import Castelnuovo.QTanBasic

/-!
# Theorem Q, §§2–4: uniform columns of `W`, `W²`, `Z` in the standing setting

Source: `sec1.tex`, Corollary `s1-uniform` and §1.3.  The symmetries given by `Setting.full` (all even permutations)
preserve `W`, hence `W²`, `W³` and `Z = (W²)^⊥`; so these spaces have uniform columns.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Symm

variable (g : Symm L Γ)

theorem inv_inv : g.inv.inv = g := by
  cases g; rfl

end Symm

namespace Setting

variable (S : Setting L Γ)

/-- A symmetry preserving `W` together with its inverse. -/
def Good (g : Symm L Γ) : Prop := g.Stab S.W ∧ g.inv.Stab S.W

theorem exists_good (π : Equiv.Perm Γ) (hπ' : π ∈ alternatingGroup Γ) :
    ∃ g : Symm L Γ, g.π = π ∧ S.Good g := by
  obtain ⟨g, hπ, hW⟩ := S.full' π hπ'
  refine ⟨g, hπ, fun u hu => ?_, fun u hu => ?_⟩
  · rw [← hW]; exact ⟨u, hu, rfl⟩
  · rw [← hW] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    show g.inv.act (g.act w) ∈ S.W
    rw [g.inv_act_act]; exact hw

theorem Good.inv {S : Setting L Γ} {g : Symm L Γ} (hg : S.Good g) : S.Good g.inv := by
  refine ⟨hg.2, ?_⟩
  rw [g.inv_inv]; exact hg.1

theorem Good.W2 {g : Symm L Γ} (hg : S.Good g) : g.Stab (S.W ^ 2) := g.stab_sq hg.1

theorem Good.Z {g : Symm L Γ} (hg : S.Good g) : g.Stab S.Z :=
  g.stab_perp (g.inv.stab_sq hg.2)

theorem Good.W3 {g : Symm L Γ} (hg : S.Good g) : g.Stab (S.W ^ 3) := by
  rw [pow_succ]; exact g.stab_mul (g.stab_sq hg.1) hg.1

theorem alt_W : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.Stab S.W := fun π hπ => by
  obtain ⟨g, h1, h2⟩ := S.exists_good π hπ; exact ⟨g, h1, h2.1⟩

theorem alt_W2 : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.Stab (S.W ^ 2) :=
    fun π hπ => by
  obtain ⟨g, h1, h2⟩ := S.exists_good π hπ; exact ⟨g, h1, Good.W2 S h2⟩

theorem alt_Z : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.Stab S.Z := fun π hπ => by
  obtain ⟨g, h1, h2⟩ := S.exists_good π hπ; exact ⟨g, h1, Good.Z S h2⟩

/-- `z = dim Z = d - h`. -/
def z : ℕ := Fintype.card Γ - S.h

theorem finrank_W2_h : finrank L ↥(S.W ^ 2) = S.h := S.finrank_W2

theorem finrank_Z : finrank L S.Z = S.z := by
  unfold Z z; rw [finrank_perp, S.finrank_W2_h]

theorem finrank_van_W (Q : Finset Γ) : finrank L (van S.W Q) = S.r + 1 - Q.card := by
  rw [finrank_van_of_alt _ S.alt_W (by have := S.five_le_card; omega), S.finrank_W]

theorem finrank_van_W2 (Q : Finset Γ) : finrank L (van (S.W ^ 2) Q) = S.h - Q.card := by
  rw [finrank_van_of_alt _ S.alt_W2 (by have := S.five_le_card; omega), S.finrank_W2_h]

theorem finrank_van_Z (Q : Finset Γ) : finrank L (van S.Z Q) = S.z - Q.card := by
  rw [finrank_van_of_alt _ S.alt_Z (by have := S.five_le_card; omega), S.finrank_Z]

theorem one_mem_W : (1 : Γ → L) ∈ S.W := S.one_mem

theorem mul_mem_W2 {v w : Γ → L} (hv : v ∈ S.W) (hw : w ∈ S.W) : v * w ∈ S.W ^ 2 := by
  rw [sq]; exact Submodule.mul_mem_mul hv hw

theorem W_le_W2 : S.W ≤ S.W ^ 2 := fun w hw => by
  have := S.mul_mem_W2 S.one_mem_W hw
  rwa [one_mul] at this

/-- `⟨w w', y⟩ = 0` for `y ∈ Z`. -/
theorem pair_Z {v w y : Γ → L} (hv : v ∈ S.W) (hw : w ∈ S.W) (hy : y ∈ S.Z) :
    ∑ q, v q * w q * y q = 0 := by
  have := hy _ (S.mul_mem_W2 hv hw)
  rw [← this]
  exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring

/-- `WZ ⊆ W^⊥`. -/
theorem WZ_perp {v w y : Γ → L} (hv : v ∈ S.W) (hw : w ∈ S.W) (hy : y ∈ S.Z) :
    ∑ q, (v * y) q * w q = 0 := by
  rw [← S.pair_Z hv hw hy]
  exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring

/-! ### Numerics of the standing assumptions -/

variable {S}

theorem Standing.card_eq (hS : S.Standing) :
    Fintype.card Γ = 2 * S.r + 2 * S.γ + 3 + 2 * S.ε := hS.card

theorem ε_eq : S.ε = if S.γ + 2 = S.r then 1 else 0 := rfl

theorem ε_le_one : S.ε ≤ 1 := by unfold ε; split_ifs <;> omega

theorem z_eq (hS : S.Standing) : S.z = S.γ + 2 + 2 * S.ε := by
  unfold z h; rw [hS.card]; omega

theorem h_eq : S.h = 2 * S.r + 1 + S.γ := rfl

end Setting

end Castelnuovo.Q
