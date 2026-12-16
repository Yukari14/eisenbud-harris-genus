import Castelnuovo.QSkeleton
import Castelnuovo.QAlt
import Castelnuovo.PartialOrth

/-!
# Theorem Q, §§2–4: basic facts on symmetries, vanishing subspaces and uniform columns

Source: `sec1.tex` of the quadratic manuscript, §1.0 and §1.u (uniform columns, Lemma `s1-stab`,
Corollary `s1-uniform`).

* `Symm.act` is multiplicative, unital, and transforms the pairing by `σ`.
* `Stab g U`: `g` maps `U` into `U`.  Products and orthogonal complements of stable spaces are
  stable.
* `finrank_van_of_alt`: a subspace of `L^Γ` that is stable under symmetries over all even
  permutations has uniform columns: `dim U(-Q) = dim U - |Q|` (truncated), for `d ≥ 4`.
* `finrank_perp`: `dim U^⊥ = |Γ| - dim U`.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Module

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

namespace Symm

variable (g : Symm L Γ)

@[simp] theorem act_apply (f : Γ → L) (q : Γ) : g.act f q = g.σ (f (g.π.symm q)) := rfl

theorem act_apply_π (f : Γ → L) (x : Γ) : g.act f (g.π x) = g.σ (f x) := by simp

theorem act_mul (f f' : Γ → L) : g.act (f * f') = g.act f * g.act f' := by
  ext q; simp

theorem act_one : g.act (1 : Γ → L) = 1 := by ext q; simp

theorem act_add (f f' : Γ → L) : g.act (f + f') = g.act f + g.act f' := by ext q; simp

theorem act_sub (f f' : Γ → L) : g.act (f - f') = g.act f - g.act f' := by ext q; simp

theorem act_zero : g.act (0 : Γ → L) = 0 := by ext q; simp

theorem act_smul (c : L) (f : Γ → L) : g.act (c • f) = g.σ c • g.act f := by ext q; simp

theorem act_sum (f : Γ → L) : ∑ q, g.act f q = g.σ (∑ q, f q) := by
  rw [map_sum]
  exact (Equiv.sum_comp g.π.symm (fun x => g.σ (f x)))

theorem act_pair (f f' : Γ → L) : ∑ q, g.act f q * g.act f' q = g.σ (∑ q, f q * f' q) := by
  rw [← act_sum]
  simp

/-- The inverse symmetry. -/
def inv : Symm L Γ := ⟨g.σ.symm, g.π.symm⟩

@[simp] theorem inv_σ : g.inv.σ = g.σ.symm := rfl
@[simp] theorem inv_π : g.inv.π = g.π.symm := rfl

theorem inv_act_act (f : Γ → L) : g.inv.act (g.act f) = f := by ext q; simp [inv]

theorem act_inv_act (f : Γ → L) : g.act (g.inv.act f) = f := by ext q; simp [inv]

theorem act_injective : Function.Injective g.act := fun f f' h => by
  rw [← g.inv_act_act f, ← g.inv_act_act f', h]

/-- `g` maps `U` into itself. -/
def Stab (U : Submodule L (Γ → L)) : Prop := ∀ u ∈ U, g.act u ∈ U

theorem stab_mul {U U' : Submodule L (Γ → L)} (hU : g.Stab U) (hU' : g.Stab U') :
    g.Stab (U * U') := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun u hu u' hu' => ?_) (fun x y hx hy => ?_)
  · rw [act_mul]; exact Submodule.mul_mem_mul (hU u hu) (hU' u' hu')
  · rw [act_add]; exact Submodule.add_mem _ hx hy

theorem stab_sq {U : Submodule L (Γ → L)} (hU : g.Stab U) : g.Stab (U ^ 2) := by
  rw [sq]; exact g.stab_mul hU hU

theorem stab_inf {U U' : Submodule L (Γ → L)} (hU : g.Stab U) (hU' : g.Stab U') :
    g.Stab (U ⊓ U') := fun u hu =>
  Submodule.mem_inf.2 ⟨hU u (Submodule.mem_inf.1 hu).1, hU' u (Submodule.mem_inf.1 hu).2⟩

theorem stab_sup {U U' : Submodule L (Γ → L)} (hU : g.Stab U) (hU' : g.Stab U') :
    g.Stab (U ⊔ U') := by
  intro x hx
  obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hx
  rw [act_add]
  exact Submodule.add_mem_sup (hU u hu) (hU' u' hu')

/-- Orthogonal complements: if `g⁻¹` preserves `U` then `g` preserves `U^⊥`. -/
theorem stab_perp {U : Submodule L (Γ → L)} (hU : g.inv.Stab U) : g.Stab (perp U) := by
  intro f hf u hu
  have h := g.act_pair f (g.inv.act u)
  rw [g.act_inv_act] at h
  rw [h, hf _ (hU u hu), map_zero]

end Symm

/-! ### Vanishing subspaces -/

theorem mem_van {U : Submodule L (Γ → L)} {P : Finset Γ} {f : Γ → L} :
    f ∈ van U P ↔ f ∈ U ∧ ∀ q ∈ P, f q = 0 := by
  simp [van, Submodule.mem_iInf]

theorem van_le (U : Submodule L (Γ → L)) (P : Finset Γ) : van U P ≤ U := inf_le_left

theorem van_anti (U : Submodule L (Γ → L)) {P P' : Finset Γ} (h : P ⊆ P') :
    van U P' ≤ van U P := fun f hf =>
  mem_van.2 ⟨(mem_van.1 hf).1, fun q hq => (mem_van.1 hf).2 q (h hq)⟩

theorem van_mono {U U' : Submodule L (Γ → L)} (h : U ≤ U') (P : Finset Γ) :
    van U P ≤ van U' P := fun f hf =>
  mem_van.2 ⟨h (mem_van.1 hf).1, (mem_van.1 hf).2⟩

theorem van_insert (U : Submodule L (Γ → L)) (P : Finset Γ) (q : Γ) :
    van U (insert q P) = van U P ⊓ LinearMap.ker (LinearMap.proj q : (Γ → L) →ₗ[L] L) := by
  ext f
  simp only [mem_van, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply,
    Finset.mem_insert, forall_eq_or_imp]
  tauto

theorem van_empty (U : Submodule L (Γ → L)) : van U ∅ = U := by
  ext f; simp [mem_van]

theorem van_van (U : Submodule L (Γ → L)) (P P' : Finset Γ) :
    van (van U P) P' = van U (P ∪ P') := by
  ext f
  simp only [mem_van, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun q hq => hq.elim (h2 q) (h3 q)⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun q hq => h2 q (Or.inl hq)⟩, fun q hq => h2 q (Or.inr hq)⟩

/-- Rank–nullity for one functional. -/
theorem finrank_inf_ker_proj (V : Submodule L (Γ → L)) (q : Γ) {v : Γ → L} (hv : v ∈ V)
    (hq : v q ≠ 0) :
    finrank L ↥(V ⊓ LinearMap.ker (LinearMap.proj q : (Γ → L) →ₗ[L] L)) + 1 = finrank L V := by
  have h := Castelnuovo.Partial.Data.finrank_map_add_inf_ker
    (LinearMap.proj q : (Γ → L) →ₗ[L] L) V
  have h1 : V.map (LinearMap.proj q : (Γ → L) →ₗ[L] L) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    refine ⟨(c / v q) • v, V.smul_mem _ hv, ?_⟩
    simp [div_mul_cancel₀ c hq]
  rw [h1, finrank_top, finrank_self] at h
  omega

theorem finrank_inf_ker_proj_le (V : Submodule L (Γ → L)) (q : Γ) :
    finrank L V ≤ finrank L ↥(V ⊓ LinearMap.ker (LinearMap.proj q : (Γ → L) →ₗ[L] L)) + 1 :=
  Castelnuovo.Partial.finrank_le_inf_ker_add_one _ V

/-- At most `|P|` conditions. -/
theorem finrank_van_ge (U : Submodule L (Γ → L)) (P : Finset Γ) :
    finrank L U ≤ finrank L (van U P) + P.card := by
  induction P using Finset.induction_on with
  | empty => rw [van_empty]; simp
  | insert q P hq ih =>
    rw [van_insert, Finset.card_insert_of_notMem hq]
    have := finrank_inf_ker_proj_le (van U P) q
    omega

/-- A subspace of `L^Γ` that vanishes everywhere is zero. -/
theorem van_univ (U : Submodule L (Γ → L)) : van U Finset.univ = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [Submodule.mem_bot]
  ext q
  exact (mem_van.1 hf).2 q (Finset.mem_univ q)

/-- **Uniform columns** (Corollary `s1-uniform`): if every even permutation is the permutation of
a symmetry preserving `U`, then `dim U(-Q) = dim U - |Q|` (truncated subtraction), for `d ≥ 4`.
The point `q'` where an element of `U(-Q)` is nonzero is moved to `q` by a 3-cycle through a
third point outside `Q`, or, if there is none, by `(q' q)(x y)` with `x, y ∈ Q`. -/
theorem finrank_van_of_alt (U : Submodule L (Γ → L))
    (hU : ∀ π ∈ alternatingGroup Γ, ∃ g : Symm L Γ, g.π = π ∧ g.Stab U)
    (hd : 4 ≤ Fintype.card Γ) (Q : Finset Γ) :
    finrank L (van U Q) = finrank L U - Q.card := by
  induction Q using Finset.induction_on with
  | empty => rw [van_empty]; simp
  | insert q Q hq ih =>
    rw [van_insert, Finset.card_insert_of_notMem hq]
    by_cases hz : van U Q = ⊥
    · have : van U Q ⊓ LinearMap.ker (LinearMap.proj q : (Γ → L) →ₗ[L] L) = ⊥ := by
        rw [hz, bot_inf_eq]
      rw [this, finrank_bot]
      rw [hz, finrank_bot] at ih
      omega
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      obtain ⟨q', hq'⟩ : ∃ q', u q' ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        exact hu0 (funext h)
      have hq'Q : q' ∉ Q := fun h => hq' ((mem_van.1 hu).2 q' h)
      -- an element of `U(-Q)` nonzero at `q`
      obtain ⟨v, hv, hvq⟩ : ∃ v ∈ van U Q, v q ≠ 0 := by
        by_cases hqq : q' = q
        · exact ⟨u, hu, hqq ▸ hq'⟩
        -- a permutation `π ∈ A_d` with `π q' = q` and `π Q = Q`
        obtain ⟨π, hπA, hπq, hπQ⟩ : ∃ π : Equiv.Perm Γ, π ∈ alternatingGroup Γ ∧
            π.symm q = q' ∧ ∀ x ∈ Q, π.symm x ∈ Q := by
          by_cases hout : ∃ a, a ∉ insert q (insert q' Q)
          · obtain ⟨a, ha⟩ := hout
            simp only [Finset.mem_insert, not_or] at ha
            obtain ⟨haq, haq', haQ⟩ := ha
            refine ⟨Equiv.swap q' a * Equiv.swap q' q, ?_, ?_, fun x hx => ?_⟩
            · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
                Equiv.Perm.sign_swap (Ne.symm haq'), Equiv.Perm.sign_swap hqq]
              decide
            · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hqq) (Ne.symm haq)]
            · have hxq : x ≠ q := fun e => hq (e ▸ hx)
              have hxq' : x ≠ q' := fun e => hq'Q (e ▸ hx)
              have hxa : x ≠ a := fun e => haQ (e ▸ hx)
              have : (Equiv.swap q' a * Equiv.swap q' q).symm x = x := by
                rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply,
                  Equiv.swap_apply_of_ne_of_ne hxq' hxq, Equiv.swap_apply_of_ne_of_ne hxq' hxa]
              rw [this]; exact hx
          · simp only [not_exists, not_not] at hout
            -- `Γ = Q ∪ {q, q'}`, so `|Q| ≥ 2`
            have h1 : (Finset.univ : Finset Γ) ⊆ insert q (insert q' Q) := fun x _ => hout x
            have h2 := Finset.card_le_card h1
            rw [Finset.card_univ] at h2
            have h3 := Finset.card_insert_le q (insert q' Q)
            have h4 := Finset.card_insert_le q' Q
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < Q.card)
            have hxq : x ≠ q := fun e => hq (e ▸ hx)
            have hxq' : x ≠ q' := fun e => hq'Q (e ▸ hx)
            have hyq : y ≠ q := fun e => hq (e ▸ hy)
            have hyq' : y ≠ q' := fun e => hq'Q (e ▸ hy)
            refine ⟨Equiv.swap q' q * Equiv.swap x y, ?_, ?_, fun z hz => ?_⟩
            · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
                Equiv.Perm.sign_swap hqq, Equiv.Perm.sign_swap hxy]
              decide
            · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hxq') (Ne.symm hyq'),
                Equiv.swap_apply_left]
            · have hzq : z ≠ q := fun e => hq (e ▸ hz)
              have hzq' : z ≠ q' := fun e => hq'Q (e ▸ hz)
              have hz' : (Equiv.swap q' q * Equiv.swap x y).symm z = Equiv.swap x y z := by
                rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_self,
                  Equiv.swap_apply_of_ne_of_ne hzq' hzq]
              rw [hz', Equiv.swap_apply_def]
              split_ifs
              · exact hy
              · exact hx
              · exact hz
        obtain ⟨g, hgπ, hg⟩ := hU π hπA
        refine ⟨g.act u, mem_van.2 ⟨hg u (mem_van.1 hu).1, fun x hx => ?_⟩, ?_⟩
        · rw [Symm.act_apply, hgπ, (mem_van.1 hu).2 _ (hπQ x hx), map_zero]
        · rw [Symm.act_apply, hgπ, hπq]
          exact (map_ne_zero _).2 hq'
      have := finrank_inf_ker_proj (van U Q) q hv hvq
      omega

/-- A nonzero value at a point outside `Q`, from uniform columns. -/
theorem exists_van_ne (U : Submodule L (Γ → L)) (Q : Finset Γ) {q : Γ} (hq : q ∉ Q)
    (h : finrank L (van U (insert q Q)) < finrank L (van U Q)) :
    ∃ u ∈ van U Q, u q ≠ 0 := by
  by_contra hc
  push_neg at hc
  have : van U (insert q Q) = van U Q := by
    refine le_antisymm (van_anti U (Finset.subset_insert q Q)) fun f hf => ?_
    rw [van_insert]
    exact Submodule.mem_inf.2 ⟨hf, LinearMap.mem_ker.2 (hc f hf)⟩
  rw [this] at h
  exact lt_irrefl _ h

/-! ### The pairing -/

/-- The pairing `⟨f, g⟩ = ∑ f g` as a linear map to the dual. -/
noncomputable def dotL : (Γ → L) →ₗ[L] Module.Dual L (Γ → L) :=
  LinearMap.mk₂ L (fun f g => ∑ q, f q * g q)
    (fun f f' g => by simp [add_mul, Finset.sum_add_distrib])
    (fun c f g => by simp [mul_assoc, Finset.mul_sum])
    (fun f g g' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c f g => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

@[simp] theorem dotL_apply (f g : Γ → L) : dotL f g = ∑ q, f q * g q := rfl

theorem dotL_injective : Function.Injective (dotL : (Γ → L) →ₗ[L] Module.Dual L (Γ → L)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  ext q
  have := LinearMap.congr_fun (LinearMap.mem_ker.1 hf) (Pi.single q 1)
  simpa [Pi.single_apply] using this

theorem perp_eq_comap (U : Submodule L (Γ → L)) :
    perp U = U.dualAnnihilator.comap dotL := by
  ext f
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator, dotL_apply]
  exact Iff.rfl

theorem finrank_perp (U : Submodule L (Γ → L)) :
    finrank L (perp U) = Fintype.card Γ - finrank L U := by
  have hbij : Function.Bijective (dotL : (Γ → L) →ₗ[L] Module.Dual L (Γ → L)) := by
    refine ⟨dotL_injective, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj dotL_injective, Subspace.dual_finrank_eq]
  let e := LinearEquiv.ofBijective _ hbij
  have h1 : perp U = U.dualAnnihilator.comap (e : (Γ → L) →ₗ[L] Module.Dual L (Γ → L)) :=
    perp_eq_comap U
  have h2 : finrank L (perp U) = finrank L U.dualAnnihilator := by
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

theorem mem_perp {U : Submodule L (Γ → L)} {f : Γ → L} :
    f ∈ perp U ↔ ∀ u ∈ U, ∑ q, f q * u q = 0 := Iff.rfl

/-! ### Semilinear images and dimensions -/

/-- If `g` maps `U` into `U'` and `g⁻¹` maps `U'` into `U`, they have the same dimension. -/
theorem finrank_eq_of_act (g : Symm L Γ) {U U' : Submodule L (Γ → L)}
    (h1 : ∀ u ∈ U, g.act u ∈ U') (h2 : ∀ u ∈ U', g.inv.act u ∈ U) :
    finrank L U = finrank L U' := by
  let f : U →+ U' :=
    { toFun := fun v => ⟨g.act v, h1 v v.2⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun x => ⟨⟨g.inv.act x, h2 x x.2⟩, ?_⟩⟩
    · have := congrArg Subtype.val h
      exact Subtype.ext (g.act_injective this)
    · ext1; exact g.act_inv_act x
  have h := rank_eq_of_equiv_equiv (g.σ : L → L) (AddEquiv.ofBijective f hf) g.σ.bijective
    (by intro r m; apply Subtype.ext; exact g.act_smul r (m : Γ → L))
  unfold Module.finrank
  rw [h]

end Castelnuovo.Q
