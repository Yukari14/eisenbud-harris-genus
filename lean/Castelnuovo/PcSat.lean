import Castelnuovo.PcModel

/-!
# Lemma `pc:second`: saturation and the torsion bound

Source: `linear_ranges.tex`, Section 2, last paragraph of the proof of Lemma `pc:second`:
"take a nonzero `u`-rowed minor `f(z)` ... This minor kills all torsion in `M/J` ... We have
`deg f ≤ 2u < N`".

We prove the same bound by a dimension count instead of Cramer's rule. Let `h₁, …, h_u` be
`k[z]`-independent vectors of degree `≤ e` and `V` the saturation of their span. Then
* `dim (V ∩ M_n) ≤ u (n+1)` (top coefficients of `u+1` vectors of `V` are dependent);
* `dim (span h ∩ M_n) ≥ u (n+1-e)` (the sums `Σ c_j h_j` with `deg c_j ≤ n-e`).
So for `m ∈ V` the `u e + 1` vectors `zⁱ m`, `i ≤ u e`, cannot avoid `span h` modulo
dependence: some nonzero `g` with `deg g ≤ u e` has `g m ∈ span h`.
-/

namespace Castelnuovo

open Polynomial Module Submodule

noncomputable section

variable {k : Type*} [Field k] {l : ℕ}

local notation "Mk" => (Fin l → k[X])

/-- The saturation of a `k[z]`-submodule. -/
def sat (J : Submodule k[X] Mk) : Submodule k[X] Mk where
  carrier := {m | ∃ g : k[X], g ≠ 0 ∧ g • m ∈ J}
  add_mem' := by
    rintro a b ⟨g, hg, ha⟩ ⟨g', hg', hb⟩
    refine ⟨g * g', mul_ne_zero hg hg', ?_⟩
    rw [smul_add, mul_comm g g', mul_smul, mul_comm g' g, mul_smul]
    exact add_mem (J.smul_mem _ ha) (J.smul_mem _ hb)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c a ⟨g, hg, ha⟩
    refine ⟨g, hg, ?_⟩
    rw [smul_comm]; exact J.smul_mem _ ha

theorem le_sat (J : Submodule k[X] Mk) : J ≤ sat J := fun m hm => ⟨1, one_ne_zero, by simpa⟩

theorem sat_saturated (J : Submodule k[X] Mk) {g : k[X]} (hg : g ≠ 0) {m : Mk}
    (hm : g • m ∈ sat J) : m ∈ sat J := by
  obtain ⟨g', hg', h⟩ := hm
  exact ⟨g' * g, mul_ne_zero hg' hg, by rwa [mul_smul]⟩

theorem sat_mono {J J' : Submodule k[X] Mk} (h : J ≤ J') : sat J ≤ sat J' := by
  rintro m ⟨g, hg, hm⟩; exact ⟨g, hg, h hm⟩

theorem sat_le_sat_of_le_sat {J J' : Submodule k[X] Mk} (h : J ≤ sat J') : sat J ≤ sat J' := by
  rintro m ⟨g, hg, hm⟩; exact sat_saturated J' hg (h hm)

theorem finrank_M : finrank k[X] Mk = l := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- An independent family in `M` has at most `l` members. -/
theorem card_le_of_linIndep {n : ℕ} {v : Fin n → Mk} (hv : LinearIndependent k[X] v) : n ≤ l := by
  have := hv.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_M] at this

/-- Multiplying a family by a nonzero polynomial keeps it independent. -/
theorem linIndep_smul {ι : Type*} {v : ι → Mk} (hv : LinearIndependent k[X] v) {g : k[X]}
    (hg : g ≠ 0) : LinearIndependent k[X] (fun i => g • v i) := by
  have hinj : LinearMap.ker (g • LinearMap.id : Mk →ₗ[k[X]] Mk) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    funext i
    have hi : g * m i = 0 := congr_fun hm i
    exact (mul_eq_zero.1 hi).resolve_left hg
  have h2 := hv.map' _ hinj
  have e : ((g • LinearMap.id : Mk →ₗ[k[X]] Mk) ∘ v) = fun i => g • v i := rfl
  rwa [e] at h2

/-- `u+1` vectors in the saturation of the span of `u` vectors are dependent. -/
theorem not_linIndep_sat {u : ℕ} (h : Fin u → Mk) (v : Fin (u + 1) → Mk)
    (hv : ∀ i, v i ∈ sat (span k[X] (Set.range h))) : ¬ LinearIndependent k[X] v := by
  intro hli
  choose g hg hgv using hv
  set G := ∏ i, g i
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hg i
  have hGv : ∀ i, G • v i ∈ span k[X] (Set.range h) := by
    intro i
    have : G = (∏ j ∈ Finset.univ.erase i, g j) * g i := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this, mul_smul]
    exact smul_mem _ _ (hgv i)
  have hli' := linIndep_smul hli hG
  let w : Fin (u + 1) → span k[X] (Set.range h) := fun i => ⟨G • v i, hGv i⟩
  have hw : LinearIndependent k[X] w := LinearIndependent.of_comp (span k[X] _).subtype hli'
  have h1 := hw.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := k[X]) h
  simp only [Fintype.card_fin] at h1 h2
  exact absurd (h1.trans h2) (by omega)

/-- Top coefficients. -/
def topCoeff (n : ℕ) : Mk →ₗ[k] (Fin l → k) where
  toFun m i := (m i).coeff n
  map_add' a b := by funext i; simp
  map_smul' c a := by funext i; simp

/-- **Top-coefficient bound.** If `V` has no `u+1` independent vectors then
`dim (V ∩ M_n) ≤ u (n+1)`. -/
theorem finrank_inf_Mdeg_le (V : Submodule k[X] Mk) (u : ℕ)
    (hV : ∀ v : Fin (u + 1) → Mk, (∀ i, v i ∈ V) → ¬ LinearIndependent k[X] v) :
    ∀ n : ℕ, finrank k ↥(V.restrictScalars k ⊓ Mdeg l n) ≤ u * (n + 1) := by
  -- the top coefficients of `V ∩ M_n` span at most `u` dimensions
  have htop : ∀ n : ℕ, finrank k ↥((V.restrictScalars k ⊓ Mdeg l n).map (topCoeff n)) ≤ u := by
    intro n
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := k) (Nat.succ_le_of_lt hcon)
    have hpre : ∀ i, ∃ w ∈ V.restrictScalars k ⊓ Mdeg l n, topCoeff n w = (f i : Fin l → k) :=
      fun i => (f i).2
    choose w hw hwf using hpre
    have hli : LinearIndependent k (fun i => fun j => (w i j).coeff n) := by
      have : (fun i => fun j => (w i j).coeff n) = Subtype.val ∘ f := by
        funext i; exact hwf i
      rw [this]; exact hf.map' _ (ker_subtype _)
    exact hV w (fun i => (hw i).1) (linIndep_of_top n w (fun i => (hw i).2) hli)
  intro n
  induction n with
  | zero =>
    -- `topCoeff 0` is injective on `M_0`
    have hinj : Function.Injective ((topCoeff 0).domRestrict (V.restrictScalars k ⊓ Mdeg l 0)) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [LinearMap.domRestrict_apply] at hab
      apply Subtype.ext
      funext i
      show a i = b i
      have hai := mem_Mdeg.1 ha.2 i
      have hbi := mem_Mdeg.1 hb.2 i
      rw [eq_C_of_natDegree_le_zero hai, eq_C_of_natDegree_le_zero hbi]
      exact congr_arg C (congr_fun hab i)
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at this
    have h0 := htop 0
    omega
  | succ n ih =>
    set W := V.restrictScalars k ⊓ Mdeg l (n + 1)
    set f := (topCoeff (n + 1)).domRestrict W
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hr : finrank k (LinearMap.range f) ≤ u := by
      rw [LinearMap.range_domRestrict]; exact htop (n + 1)
    have hk : finrank k (LinearMap.ker f) ≤ finrank k ↥(V.restrictScalars k ⊓ Mdeg l n) := by
      have hmap : (LinearMap.ker f).map W.subtype ≤ V.restrictScalars k ⊓ Mdeg l n := by
        rintro m ⟨⟨m', hm'⟩, hker, rfl⟩
        refine ⟨hm'.1, mem_Mdeg.2 fun i => ?_⟩
        have hm'i := mem_Mdeg.1 hm'.2 i
        have h0 : (m' i).coeff (n + 1) = 0 := congr_fun (LinearMap.mem_ker.1 hker) i
        rcases hm'i.lt_or_eq with hlt | heq
        · exact Nat.le_of_lt_succ hlt
        · by_cases hz : m' i = 0
          · simp [hz]
          · exact absurd (heq ▸ coeff_natDegree (p := m' i)) (by
              rw [h0]; exact fun h => hz (leadingCoeff_eq_zero.1 h.symm))
      have := Submodule.finrank_mono hmap
      rwa [Submodule.finrank_map_subtype_eq] at this
    calc finrank k W = finrank k (LinearMap.range f) + finrank k (LinearMap.ker f) := hrn.symm
      _ ≤ u + u * (n + 1) := add_le_add hr (hk.trans ih)
      _ = u * (n + 1 + 1) := by ring

/-- **Span bound.** For independent `h₁, …, h_u` of degree `≤ e`,
`dim (span h ∩ M_n) ≥ u (n+1-e)`. -/
theorem finrank_inf_Mdeg_ge {u e : ℕ} (h : Fin u → Mk) (hh : LinearIndependent k[X] h)
    (he : ∀ j, h j ∈ Mdeg l e) (n : ℕ) (hn : e ≤ n) :
    u * (n + 1 - e) ≤
      finrank k ↥((span k[X] (Set.range h)).restrictScalars k ⊓ Mdeg l n) := by
  set d := n + 1 - e
  let ψ : (Fin u → Fin d → k) →ₗ[k] Mk :=
    { toFun := fun c => ∑ j, ((degreeLTEquiv k d).symm (c j) : k[X]) • h j
      map_add' := by
        intro a b
        simp only [Pi.add_apply, map_add, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, map_smul, Submodule.coe_smul, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_assoc] }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have := (Fintype.linearIndependent_iff.1 hh) _ hc
    funext j
    have hj : ((degreeLTEquiv k d).symm (c j) : k[X]) = 0 := this j
    have : (degreeLTEquiv k d).symm (c j) = 0 := Subtype.ext hj
    simpa using congr_arg (degreeLTEquiv k d) this
  have hrange : LinearMap.range ψ ≤ (span k[X] (Set.range h)).restrictScalars k ⊓ Mdeg l n := by
    rintro m ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · show (∑ j, ((degreeLTEquiv k d).symm (c j) : k[X]) • h j) ∈ span k[X] (Set.range h)
      exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j))
    · refine mem_Mdeg.2 fun i => ?_
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have hc : ((degreeLTEquiv k d).symm (c j) : k[X]).natDegree ≤ n - e := by
        have hlt := mem_degreeLT.1 ((degreeLTEquiv k d).symm (c j)).2
        refine natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
          coeff_eq_zero_of_degree_lt (hlt.trans_le ?_)
        have : d ≤ N := by omega
        exact_mod_cast this
      calc _ ≤ _ := natDegree_mul_le
        _ ≤ (n - e) + e := add_le_add hc (mem_Mdeg.1 (he j) i)
        _ = n := by omega
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono hrange
  simp only [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one] at h1
  omega

theorem exists_Mdeg (m : Mk) : ∃ d, m ∈ Mdeg l d := by
  refine ⟨Finset.univ.sup fun i => (m i).natDegree, mem_Mdeg.2 fun i => ?_⟩
  exact Finset.le_sup (f := fun i => (m i).natDegree) (Finset.mem_univ i)

/-- **The torsion bound.** Every vector of the saturation is moved into `span h` by a nonzero
polynomial of degree at most `u e`. -/
theorem exists_low_annihilator {u e : ℕ} (h : Fin u → Mk) (hh : LinearIndependent k[X] h)
    (he : ∀ j, h j ∈ Mdeg l e) {m : Mk} (hm : m ∈ sat (span k[X] (Set.range h))) :
    ∃ g : k[X], g ≠ 0 ∧ g.natDegree ≤ u * e ∧ g • m ∈ span k[X] (Set.range h) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ := exists_Mdeg m
  set n := d + u * e + e
  set J0 := span k[X] (Set.range h)
  set V := sat J0
  let φ : degreeLT k (u * e + 1) →ₗ[k] Mk :=
    { toFun := fun g => (g : k[X]) • m
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun c a => by simp [smul_assoc] }
  have hdeg : ∀ g : degreeLT k (u * e + 1), (g : k[X]).natDegree ≤ u * e := by
    intro g
    have hlt := mem_degreeLT.1 g.2
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
      coeff_eq_zero_of_degree_lt (hlt.trans_le ?_)
    have : u * e + 1 ≤ N := hN
    exact_mod_cast this
  have hnot : ∀ g : degreeLT k (u * e + 1), φ g ∈ J0.restrictScalars k → g = 0 := by
    intro g hg
    by_contra hg0
    exact hcon g (fun h0 => hg0 (Subtype.ext h0)) (hdeg g) hg
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    exact hnot g (by rw [hg]; exact zero_mem _)
  have hdisj : Disjoint (LinearMap.range φ) (J0.restrictScalars k ⊓ Mdeg l n) := by
    rw [disjoint_def]
    rintro y ⟨g, rfl⟩ hy
    rw [hnot g hy.1, map_zero]
  have hle : LinearMap.range φ ⊔ (J0.restrictScalars k ⊓ Mdeg l n) ≤
      V.restrictScalars k ⊓ Mdeg l n := by
    refine sup_le ?_ (inf_le_inf_right _ (fun y hy => le_sat J0 hy))
    rintro y ⟨g, rfl⟩
    refine ⟨V.smul_mem _ hm, mem_Mdeg.2 fun i => ?_⟩
    show ((g : k[X]) * m i).natDegree ≤ n
    calc _ ≤ _ := natDegree_mul_le
      _ ≤ u * e + d := add_le_add (hdeg g) (mem_Mdeg.1 hd i)
      _ ≤ n := by omega
  have hdep : ∀ v : Fin (u + 1) → Mk, (∀ i, v i ∈ V) → ¬ LinearIndependent k[X] v :=
    fun v hv => not_linIndep_sat h v hv
  have hV := finrank_inf_Mdeg_le V u hdep n
  have hJ : u * (n + 1 - e) ≤ finrank k ↥(J0.restrictScalars k ⊓ Mdeg l n) :=
    finrank_inf_Mdeg_ge h hh he n (by omega)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φ)
    (J0.restrictScalars k ⊓ Mdeg l n)
  rw [disjoint_iff.1 hdisj, finrank_bot, add_zero] at hsum
  have hφ := LinearMap.finrank_range_of_inj hinj
  rw [(degreeLTEquiv k (u * e + 1)).finrank_eq, Module.finrank_fin_fun] at hφ
  have hmono := Submodule.finrank_mono hle
  have key : u * (n + 1 - e) + u * e = u * (n + 1) := by
    rw [← mul_add]; congr 1; omega
  omega

end

end Castelnuovo
