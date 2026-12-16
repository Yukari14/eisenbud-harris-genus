import Castelnuovo.QTanFrame

/-!
# Theorem Q, §2.1–§2.2: partners, the kernels `M_i`, `N_i`, and the ratio `θ_p`

Source: `sec2.tex`: Lemma `s2-kernels` (eq:6), Lemma `s2-pencil`, Lemma `s2-theta`
(eq:s2-cross, eq:s2-ratio), Lemma `s2-ZHN`.

`part U i` is the space of `x ∈ U(-i)` having a partner `x̃ ∈ U` with `b_i x = a x̃`.
`M_i = part W i = ker B_i` and `N_i = part Z i = ker C_i` (`mem_N_iff`: this is where the
perfectness of the pairing of Lemma `s2-E` is used).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Frame

variable (F : Frame L Γ)

/-- Elements of `U(-i)` with a partner in `U`. -/
def part (U : Submodule L (Γ → L)) (i : Γ) : Submodule L (Γ → L) where
  carrier := {x | x ∈ van U {i} ∧ ∃ x' ∈ U, F.b i * x = F.a * x'}
  add_mem' := by
    rintro x y ⟨hx, x', hx', ex⟩ ⟨hy, y', hy', ey⟩
    exact ⟨Submodule.add_mem _ hx hy, x' + y', U.add_mem hx' hy', by rw [mul_add, mul_add, ex, ey]⟩
  zero_mem' := ⟨Submodule.zero_mem _, 0, U.zero_mem, by simp⟩
  smul_mem' := by
    rintro c x ⟨hx, x', hx', ex⟩
    exact ⟨Submodule.smul_mem _ c hx, c • x', U.smul_mem c hx', by
      rw [mul_smul_comm, mul_smul_comm, ex]⟩

theorem mem_part {U : Submodule L (Γ → L)} {i : Γ} {x : Γ → L} :
    x ∈ F.part U i ↔ x ∈ van U {i} ∧ ∃ x' ∈ U, F.b i * x = F.a * x' := Iff.rfl

/-- `M_i`. -/
def M (i : Γ) : Submodule L (Γ → L) := F.part F.S.W i

/-- `N_i`. -/
def N (i : Γ) : Submodule L (Γ → L) := F.part F.S.Z i

theorem part_le (U : Submodule L (Γ → L)) (i : Γ) : F.part U i ≤ van U {i} := fun _ h => h.1

theorem part_self {U : Submodule L (Γ → L)} {i : Γ} {x : Γ → L} (hx : x ∈ F.part U i) :
    x i = 0 := (mem_van.1 hx.1).2 i (Finset.mem_singleton_self i)

theorem part_mem {U : Submodule L (Γ → L)} {i : Γ} {x : Γ → L} (hx : x ∈ F.part U i) :
    x ∈ U := (mem_van.1 hx.1).1

/-! ### `M_i = ker B_i`, `N_i = ker C_i` and their dimensions (eq:6) -/

theorem M_eq_map (i : Γ) : F.M i = (LinearMap.ker (F.B i)).map (van F.S.W {i}).subtype := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
  constructor
  · rintro ⟨hx, x', hx', e⟩
    exact ⟨⟨x, hx⟩, (F.B_eq_zero_iff i ⟨x, hx⟩).2 ⟨x', hx', e⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.2, (F.B_eq_zero_iff i v).1 hv⟩

theorem finrank_M (i : Γ) : finrank L (F.M i) + F.β i = F.S.r := by
  have h := LinearMap.finrank_range_add_finrank_ker (F.B i)
  rw [F.M_eq_map, Submodule.finrank_map_subtype_eq]
  unfold β
  rw [F.S.finrank_van_W, Finset.card_singleton] at h
  omega

/-- **Perfectness of the pairing** (Lemma `s2-E`, in the form needed): if `y ∈ Z(-i)` and
`C_i y = 0`, then `y` has a partner in `Z`. -/
theorem partner_of_C {i : Γ} (y : ↥(van F.S.Z {i})) (hC : F.C i y = 0) :
    ∃ y' ∈ F.S.Z, F.b i * (y : Γ → L) = F.a * y' := by
  set t : Γ → L := F.b i * (y : Γ → L) with ht
  have hyi : (y : Γ → L) i = 0 := (mem_van.1 y.2).2 i (Finset.mem_singleton_self i)
  have htH : ∀ q ∈ F.H, t q = 0 := fun q hq => F.b_mul_H hyi hq
  have h0 : ∀ s ∈ F.W2H, F.prB s t = 0 := by
    intro s hs
    have := LinearMap.congr_fun hC (Submodule.Quotient.mk ⟨s, hs⟩)
    rwa [C_mk] at this
  set f : Γ → L := (fun q => t q * (F.a q)⁻¹) +
    ∑ l ∈ F.H, (-(F.prB (F.b l * F.b l) t)) • Pi.single l (1 : L) with hf
  refine ⟨f, fun s hs => ?_, ?_⟩
  · -- `⟨f, s⟩ = (s, t) - ∑ s(l) (b_l², t) = (s₀, t) = 0`
    set s0 := s - ∑ l ∈ F.H, s l • (F.b l * F.b l) with hs0
    have hs0m : s0 ∈ F.W2H := by
      refine mem_van.2 ⟨Submodule.sub_mem _ hs (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (F.S.mul_mem_W2 (F.b_W l) (F.b_W l))), fun j hj => ?_⟩
      rw [hs0, Pi.sub_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [F.b_self hj]; ring
      · intro l hl hlj; rw [F.b_ne hl hj (Ne.symm hlj)]; ring
      · intro h; exact absurd hj h
    have e1 : F.prB s t = F.prB s0 t + ∑ l ∈ F.H, s l * F.prB (F.b l * F.b l) t := by
      rw [hs0, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have e2 : ∑ q, f q * s q = F.prB s t - ∑ l ∈ F.H, s l * F.prB (F.b l * F.b l) t := by
      rw [hf]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul, prB_apply]
      rw [Finset.sum_comm]
      simp only [mul_assoc, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun q _ => by ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [e2, e1, h0 s0 hs0m]
    ring
  · ext q
    by_cases hq : q ∈ F.H
    · simp only [Pi.mul_apply]
      rw [F.a_H hq, zero_mul]
      exact htH q hq
    · rw [hf]
      simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have : ∑ l ∈ F.H, -F.prB (F.b l * F.b l) t * (Pi.single l (1 : L) : Γ → L) q = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlq : q ≠ l := fun e => hq (e ▸ hl)
        simp [Pi.single_apply, hlq]
      rw [this, add_zero]
      field_simp [F.a_ne hq]

theorem C_of_partner {i : Γ} (y : ↥(van F.S.Z {i})) (y' : Γ → L) (hy' : y' ∈ F.S.Z)
    (e : F.b i * (y : Γ → L) = F.a * y') : F.C i y = 0 := by
  apply Submodule.linearMap_qext
  ext s
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, C_mk,
    LinearMap.zero_comp, LinearMap.zero_apply]
  rw [e, F.prB_comm, F.prB_a_left y' _ (mem_van.1 s.2).2]
  have := hy' _ (mem_van.1 s.2).1
  rw [← this]

theorem N_eq_map (i : Γ) : F.N i = (LinearMap.ker (F.C i)).map (van F.S.Z {i}).subtype := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
  constructor
  · rintro ⟨hx, x', hx', e⟩
    exact ⟨⟨x, hx⟩, F.C_of_partner ⟨x, hx⟩ x' hx' e, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.2, F.partner_of_C v hv⟩

theorem finrank_N (i : Γ) : finrank L (F.N i) + F.κ i = F.S.z - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (F.C i)
  rw [F.N_eq_map, Submodule.finrank_map_subtype_eq]
  unfold κ
  rw [F.S.finrank_van_Z, Finset.card_singleton] at h
  omega

theorem z_eq : F.S.z = F.S.γ + 2 + 2 * F.S.ε := Setting.z_eq F.hS

theorem two_le_finrank_M (i : Γ) : 2 ≤ finrank L (F.M i) := by
  have h1 := F.finrank_M i
  have h2 := F.β_le i
  have h3 := F.hγ
  omega

theorem finrank_N_ge (i : Γ) : 1 + 2 * F.S.ε ≤ finrank L (F.N i) := by
  have h1 := F.finrank_N i
  have h2 := F.κ_le i
  have h3 := F.z_eq
  omega

theorem finrank_vanZH : finrank L (van F.S.Z F.H) = F.S.z - F.S.r := by
  rw [F.S.finrank_van_Z, F.card_H]

theorem finrank_vanZH_le : finrank L (van F.S.Z F.H) ≤ 2 * F.S.ε := by
  rw [F.finrank_vanZH, F.z_eq]
  have := F.hγ
  omega

/-! ### Equivariance -/

/-- A permutation preserving `H`. -/
def PresH (π : Equiv.Perm Γ) : Prop := ∀ q, q ∈ F.H ↔ π q ∈ F.H

theorem presH_swap {x y : Γ} (hx : x ∈ F.H) (hy : y ∈ F.H) : F.PresH (Equiv.swap x y) := by
  intro q
  by_cases hqx : q = x
  · subst hqx; simp [hx, hy]
  by_cases hqy : q = y
  · subst hqy; simp [hx, hy]
  rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]

theorem presH_symm {π : Equiv.Perm Γ} (h : F.PresH π) : F.PresH π.symm := by
  intro q
  rw [h (π.symm q), Equiv.apply_symm_apply]

/-- A good symmetry acting on `H` as a given `H`-preserving permutation (the parity is corrected
by a transposition of two points outside `H`). -/
theorem exists_good_onH (σ : Equiv.Perm Γ) (hσ : F.PresH σ) :
    ∃ g : Symm L Γ, F.S.Good g ∧ F.PresH g.π ∧ ∀ q ∈ F.H, g.π q = σ q := by
  have hcard : F.H.card + 2 ≤ Fintype.card Γ := by
    rw [F.card_H, F.card_Γ]; have := F.three_le_r; omega
  obtain ⟨c, hc, hA⟩ := exists_even_outside F.H hcard σ
  obtain ⟨g, hgπ, hg⟩ := F.S.exists_good _ hA
  refine ⟨g, hg, fun q => ?_, fun q hq => ?_⟩
  · rw [hgπ, Equiv.Perm.mul_apply, ← hσ (c q), fix_mem_iff hc subset_rfl]
  · rw [hgπ, Equiv.Perm.mul_apply, hc q hq]

theorem act_vanH {g : Symm L Γ} (hH : F.PresH g.π) {U : Submodule L (Γ → L)} (hU : g.Stab U)
    {x : Γ → L} (hx : x ∈ van U F.H) : g.act x ∈ van U F.H := by
  refine mem_van.2 ⟨hU x (mem_van.1 hx).1, fun q hq => ?_⟩
  rw [Symm.act_apply, (mem_van.1 hx).2 _ ((F.presH_symm hH q).1 hq), map_zero]

theorem act_a {g : Symm L Γ} (hg : F.S.Good g) (hH : F.PresH g.π) :
    ∃ c : L, c ≠ 0 ∧ g.act F.a = c • F.a := by
  obtain ⟨c, hc⟩ := F.vanH_eq (F.act_vanH hH hg.1 F.a_mem_vanH)
  refine ⟨c, fun h0 => F.a_ne_zero ?_, hc⟩
  rw [h0, zero_smul] at hc
  have := congrArg g.inv.act hc
  rwa [g.inv_act_act, Symm.act_zero] at this

theorem act_b {g : Symm L Γ} (hg : F.S.Good g) (hH : F.PresH g.π) {i : Γ} (hi : i ∈ F.H) :
    ∃ t : L, g.act (F.b i) = F.b (g.π i) + t • F.a := by
  have hmem : g.act (F.b i) - F.b (g.π i) ∈ van F.S.W F.H := by
    refine mem_van.2 ⟨F.S.W.sub_mem (hg.1 _ (F.b_W i)) (F.b_W _), fun q hq => ?_⟩
    have hq' : g.π.symm q ∈ F.H := (F.presH_symm hH q).1 hq
    have hπi : g.π i ∈ F.H := (hH i).1 hi
    rw [Pi.sub_apply, Symm.act_apply, F.b_apply hi hq', F.b_apply hπi hq]
    by_cases h : q = g.π i
    · subst h; simp
    · have h' : g.π.symm q ≠ i := fun e => h (by rw [← e, Equiv.apply_symm_apply])
      simp [h, h']
  obtain ⟨t, ht⟩ := F.vanH_eq hmem
  exact ⟨t, by rw [← ht, add_sub_cancel]⟩

theorem act_part {g : Symm L Γ} (hg : F.S.Good g) (hH : F.PresH g.π) {U : Submodule L (Γ → L)}
    (hU : g.Stab U) {i : Γ} (hi : i ∈ F.H) {x : Γ → L} (hx : x ∈ F.part U i) :
    g.act x ∈ F.part U (g.π i) := by
  obtain ⟨hxv, x', hx', e⟩ := hx
  obtain ⟨c, -, hc⟩ := F.act_a hg hH
  obtain ⟨t, ht⟩ := F.act_b hg hH hi
  refine ⟨mem_van.2 ⟨hU x (mem_van.1 hxv).1, fun q hq => ?_⟩, c • g.act x' - t • g.act x,
    U.sub_mem (U.smul_mem _ (hU x' hx')) (U.smul_mem _ (hU x (mem_van.1 hxv).1)), ?_⟩
  · rw [Finset.mem_singleton] at hq
    subst hq
    rw [Symm.act_apply_π, (mem_van.1 hxv).2 i (Finset.mem_singleton_self i), map_zero]
  · have h1 := congrArg g.act e
    rw [Symm.act_mul, Symm.act_mul, ht, hc] at h1
    rw [mul_sub, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, ← h1, add_mul, smul_mul_assoc]
    ring

/-! ### Nonvanishing (Lemma `s2-kernels`) -/

/-- Transport of a nonzero value inside a stable subspace by a transposition of `H`. -/
theorem nz_swap {U : Submodule L (Γ → L)} {i p p' : Γ} (hi : i ∈ F.H) (hp : p ∈ F.H)
    (hp' : p' ∈ F.H) (hpi : p ≠ i) (hp'i : p' ≠ i)
    (hstab : ∀ g : Symm L Γ, F.S.Good g → F.PresH g.π → g.Stab U)
    {x : Γ → L} (hx : x ∈ F.part U i) (hx0 : x p' ≠ 0) : ∃ y ∈ F.part U i, y p ≠ 0 := by
  obtain ⟨g, hg, hH, hon⟩ := F.exists_good_onH _ (F.presH_swap hp' hp)
  have h1 := F.act_part hg hH (hstab g hg hH) hi hx
  have hgi : g.π i = i := by rw [hon i hi]; exact Equiv.swap_apply_of_ne_of_ne hp'i.symm hpi.symm
  rw [hgi] at h1
  refine ⟨_, h1, ?_⟩
  have hgp : g.π.symm p = p' := by rw [Equiv.symm_apply_eq, hon p' hp', Equiv.swap_apply_left]
  rw [Symm.act_apply, hgp]
  exact (map_ne_zero _).2 hx0

theorem exists_nz_of_not_le {U : Submodule L (Γ → L)} {i : Γ} (hi : i ∈ F.H)
    (h : ¬ F.part U i ≤ van U F.H) : ∃ x ∈ F.part U i, ∃ p' ∈ F.H, p' ≠ i ∧ x p' ≠ 0 := by
  rw [SetLike.not_le_iff_exists] at h
  obtain ⟨x, hx, hxn⟩ := h
  by_contra hc
  push_neg at hc
  refine hxn (mem_van.2 ⟨F.part_mem hx, fun q hq => ?_⟩)
  by_cases hqi : q = i
  · subst hqi; exact F.part_self hx
  · exact hc x hx q hq hqi

theorem M_nz {i p : Γ} (hi : i ∈ F.H) (hp : p ∈ F.H) (hpi : p ≠ i) :
    ∃ x ∈ F.M i, x p ≠ 0 := by
  have hnle : ¬ F.M i ≤ van F.S.W F.H := fun hle => by
    have := Submodule.finrank_mono hle
    have := F.two_le_finrank_M i
    rw [F.finrank_vanH] at *
    omega
  obtain ⟨x, hx, p', hp', hp'i, hx0⟩ := F.exists_nz_of_not_le hi hnle
  exact F.nz_swap hi hp hp' hpi hp'i (fun g hg _ => hg.1) hx hx0

theorem N_nz {i p : Γ} (hi : i ∈ F.H) (hp : p ∈ F.H) (hpi : p ≠ i) :
    ∃ y ∈ F.N i, y p ≠ 0 := by
  have hnle : ¬ F.N i ≤ van F.S.Z F.H := fun hle => by
    have := Submodule.finrank_mono hle
    have := F.finrank_N_ge i
    have := F.finrank_vanZH_le
    omega
  obtain ⟨x, hx, p', hp', hp'i, hx0⟩ := F.exists_nz_of_not_le hi hnle
  exact F.nz_swap hi hp hp' hpi hp'i (fun g hg _ => Setting.Good.Z F.S hg) hx hx0

/-! ### The cross relation (eq:s2-cross) and the ratio `θ_p` (eq:s2-ratio) -/

theorem cross {i p : Γ} (hp : p ∈ F.H) {x x' y y' : Γ → L} (hx : x ∈ F.S.W) (hx' : x' ∈ F.S.W)
    (hy : y ∈ F.S.Z) (hy' : y' ∈ F.S.Z) (ex : F.b i * x = F.a * x')
    (ey : F.b i * y = F.a * y') : x' p * y p = x p * y' p := by
  have hf : x' * y - x * y' = 0 := by
    apply F.perpW_supp
    · intro w hw
      have h1 := F.S.WZ_perp hx' hw hy
      have h2 := F.S.WZ_perp hx hw hy'
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2, sub_zero]
    · intro q hq
      have h1 := congrFun ex q
      have h2 := congrFun ey q
      simp only [Pi.mul_apply] at h1 h2
      have ha := F.a_ne hq
      simp only [Pi.sub_apply, Pi.mul_apply]
      have : F.a q * (x' q * y q - x q * y' q) = 0 := by
        linear_combination (-(y q)) * h1 + (x q) * h2
      exact (mul_eq_zero.1 this).resolve_left ha
  have := congrFun hf p
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

theorem exists_ratio {i p : Γ} (hi : i ∈ F.H) (hp : p ∈ F.H) (hpi : p ≠ i) :
    ∃ ρ : L, (∀ x ∈ F.M i, ∀ x' ∈ F.S.W, F.b i * x = F.a * x' → x' p = ρ * x p) ∧
      (∀ y ∈ F.N i, ∀ y' ∈ F.S.Z, F.b i * y = F.a * y' → y' p = ρ * y p) := by
  obtain ⟨v0, hv0, hv0p⟩ := F.M_nz hi hp hpi
  obtain ⟨y0, hy0, hy0p⟩ := F.N_nz hi hp hpi
  obtain ⟨v0', hv0', ev0⟩ := hv0.2
  obtain ⟨y0', hy0', ey0⟩ := hy0.2
  have hv0W := F.part_mem hv0
  have hy0Z := F.part_mem hy0
  refine ⟨y0' p / y0 p, ?_, ?_⟩
  · intro x hx x' hx' ex
    have := F.cross hp (F.part_mem hx) hx' hy0Z hy0' ex ey0
    rw [div_mul_eq_mul_div, eq_div_iff hy0p]
    linear_combination this
  · intro y hy y' hy' ey
    have h1 := F.cross hp hv0W hv0' (F.part_mem hy) hy' ev0 ey
    have h2 := F.cross hp hv0W hv0' hy0Z hy0' ev0 ey0
    have h3 : v0 p * (y' p * y0 p - y0' p * y p) = 0 := by
      linear_combination (-(y0 p)) * h1 + (y p) * h2
    rw [div_mul_eq_mul_div, eq_div_iff hy0p]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hv0p)

open Classical in
/-- The ratio `ξ_p(b_i)/ξ_p(a)` of `θ_p` on the pencil spanned by `a`, `b_i` (eq:s2-ratio). -/
noncomputable def ρ (p i : Γ) : L :=
  if h : i ∈ F.H ∧ p ∈ F.H ∧ p ≠ i then (F.exists_ratio h.1 h.2.1 h.2.2).choose else 0

theorem ratio_M {i p : Γ} (hi : i ∈ F.H) (hp : p ∈ F.H) (hpi : p ≠ i) {x x' : Γ → L}
    (hx : x ∈ F.M i) (hx' : x' ∈ F.S.W) (e : F.b i * x = F.a * x') : x' p = F.ρ p i * x p := by
  have h : i ∈ F.H ∧ p ∈ F.H ∧ p ≠ i := ⟨hi, hp, hpi⟩
  unfold ρ; rw [dif_pos h]
  exact (F.exists_ratio h.1 h.2.1 h.2.2).choose_spec.1 x hx x' hx' e

theorem ratio_N {i p : Γ} (hi : i ∈ F.H) (hp : p ∈ F.H) (hpi : p ≠ i) {y y' : Γ → L}
    (hy : y ∈ F.N i) (hy' : y' ∈ F.S.Z) (e : F.b i * y = F.a * y') : y' p = F.ρ p i * y p := by
  have h : i ∈ F.H ∧ p ∈ F.H ∧ p ≠ i := ⟨hi, hp, hpi⟩
  unfold ρ; rw [dif_pos h]
  exact (F.exists_ratio h.1 h.2.1 h.2.2).choose_spec.2 y hy y' hy' e

/-! ### Lemma `s2-ZHN` -/

theorem perp_W3 {φ : Γ → L} (hφ : ∀ w ∈ F.S.W, φ * w ∈ F.S.Z) : φ = 0 := by
  have hall : ∀ s ∈ F.S.W ^ 3, ∑ q, φ q * s q = 0 := by
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs (fun u hu w hw => ?_) (fun x y hx hy => ?_)
    · have := hφ w hw u hu
      rw [← this]
      exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  ext q
  have := hall (Pi.single q 1) (by rw [F.hS.cube]; trivial)
  simpa [Pi.single_apply] using this

/-- **Lemma `s2-ZHN`**: `Z(-H) ⊄ N_o` (when `Z(-H) ≠ 0`). Uses `W³ = L^Γ` (eq:4). -/
theorem ZH_not_le_N {o : Γ} (ho : o ∈ F.H) (hne : van F.S.Z F.H ≠ ⊥) :
    ¬ van F.S.Z F.H ≤ F.N o := by
  intro hle
  -- `Z(-H) ⊆ N_l` for every `l ∈ H`
  have hall : ∀ l ∈ F.H, van F.S.Z F.H ≤ F.N l := by
    intro l hl y hy
    obtain ⟨g, hg, hH, hon⟩ := F.exists_good_onH _ (F.presH_swap ho hl)
    have hy1 : g.inv.act y ∈ van F.S.Z F.H :=
      F.act_vanH (F.presH_symm hH) (Setting.Good.Z F.S hg.inv) hy
    have h2 := F.act_part hg hH (Setting.Good.Z F.S hg) ho (hle hy1)
    rwa [g.act_inv_act, hon o ho, Equiv.swap_apply_left] at h2
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpart : ∀ l ∈ F.H, ∃ y' ∈ F.S.Z, F.b l * y = F.a * y' := fun l hl => (hall l hl hy).2
  classical
  let qf : Γ → Γ → L := fun l => if hl : l ∈ F.H then (hpart l hl).choose else 0
  have qf_Z : ∀ l ∈ F.H, qf l ∈ F.S.Z := fun l hl => by
    simp only [qf, dif_pos hl]; exact (hpart l hl).choose_spec.1
  have qf_e : ∀ l ∈ F.H, F.b l * y = F.a * qf l := fun l hl => by
    simp only [qf, dif_pos hl]; exact (hpart l hl).choose_spec.2
  have hyH : ∀ q ∈ F.H, y q = 0 := (mem_van.1 hy).2
  have hyZ : y ∈ F.S.Z := (mem_van.1 hy).1
  -- `q_m` vanishes on `H - m`
  have hqv : ∀ l ∈ F.H, ∀ m ∈ F.H, l ≠ m → qf m l = 0 := by
    intro l hl m hm hlm
    have hf : F.b l * qf m - F.b m * qf l = 0 := by
      apply F.perpW_supp
      · intro w hw
        have h1 := F.S.WZ_perp (F.b_W l) hw (qf_Z m hm)
        have h2 := F.S.WZ_perp (F.b_W m) hw (qf_Z l hl)
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [h1, h2, sub_zero]
      · intro q hq
        have h1 := congrFun (qf_e l hl) q
        have h2 := congrFun (qf_e m hm) q
        simp only [Pi.mul_apply] at h1 h2
        simp only [Pi.sub_apply, Pi.mul_apply]
        have : F.a q * (F.b l q * qf m q - F.b m q * qf l q) = 0 := by
          linear_combination (F.b m q) * h1 - (F.b l q) * h2
        exact (mul_eq_zero.1 this).resolve_left (F.a_ne hq)
    have := congrFun hf l
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, F.b_self hl,
      F.b_ne hm hl hlm, one_mul, zero_mul, sub_zero] at this
    exact this
  set φ : Γ → L := fun q => if q ∈ F.H then qf q q else y q * (F.a q)⁻¹ with hφ
  have hφa : φ * F.a = y := by
    ext q
    simp only [Pi.mul_apply, hφ]
    split_ifs with hq
    · rw [F.a_H hq, mul_zero, hyH q hq]
    · field_simp [F.a_ne hq]
  have hφb : ∀ l ∈ F.H, φ * F.b l = qf l := by
    intro l hl
    ext q
    simp only [Pi.mul_apply, hφ]
    split_ifs with hq
    · by_cases hql : q = l
      · subst hql; rw [F.b_self hl, mul_one]
      · rw [F.b_ne hl hq hql, mul_zero, hqv q hq l hl hql]
    · have h1 := congrFun (qf_e l hl) q
      simp only [Pi.mul_apply] at h1
      field_simp [F.a_ne hq]
      linear_combination h1
  have hφW : ∀ w ∈ F.S.W, φ * w ∈ F.S.Z := by
    intro w hw
    rw [F.expand hw, mul_add, mul_smul_comm, hφa, Finset.mul_sum]
    refine F.S.Z.add_mem (F.S.Z.smul_mem _ hyZ) (Submodule.sum_mem _ fun l hl => ?_)
    rw [mul_smul_comm, hφb l hl]
    exact F.S.Z.smul_mem _ (qf_Z l hl)
  have := F.perp_W3 hφW
  rw [this, zero_mul] at hφa
  exact hy0 hφa.symm

end Frame

end Castelnuovo.Q
