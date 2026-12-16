import Castelnuovo.QSecU2

/-!
# Theorem Q, §8.3: the codimension of the solution spaces (Proposition `s8-cost`)

* `exists_UU` — Lemma `s8-welldef` (a): `λ : 𝒰_P → L^{H-P}` is onto (`|P| ≤ s < dim Z`);
* `Dh_decomp` — Lemma `s7-decomp` (b);
* `Ct_old` — Lemma `s8-old-rows` (second line of (37));
* `Ct_error` — Lemma `s8-error`, eq. (38);
* `lamV_ne_bot` — first line of (37) together with the old rows: `λ(𝒱_{P+i}) ≠ 0`;
* `cost` — Proposition `s8-cost`, eq. (36).
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q.Sec

open Module Submodule

variable {L : Type*} [Field L] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Uniform columns and `|Q| ≤ dim U` make the restriction `U → L^Q` onto. -/
theorem exists_interp {U : Submodule L (Γ → L)} {Q : Finset Γ}
    (hU : finrank L U = finrank L (van U Q) + min Q.card (finrank L U))
    (hQ : Q.card ≤ finrank L U) (t : Γ → L) : ∃ y ∈ U, ∀ q ∈ Q, y q = t q := by
  let e : (Γ → L) →ₗ[L] (↥Q → L) := LinearMap.pi fun q => LinearMap.proj (q : Γ)
  have h1 := finrank_map_add_inf_ker e U
  have h2 : U ⊓ LinearMap.ker e = van U Q := by
    ext y
    simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_van, e]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun q hq => by have := congrFun h' ⟨q, hq⟩; simpa using this⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, funext fun q => by simpa using h' q q.2⟩
  rw [h2] at h1
  rw [min_eq_left hQ] at hU
  have h3 : U.map e = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  have : (fun q : ↥Q => t q) ∈ U.map e := by rw [h3]; trivial
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.1 this
  exact ⟨y, hy, fun q hq => by have := congrFun he ⟨q, hq⟩; simpa [e] using this⟩

theorem finrank_map_sub_le {M N : Type*} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    [AddCommGroup N] [Module L N] [FiniteDimensional L N] (f : M →ₗ[L] N)
    {V U : Submodule L M} (h : V ≤ U) :
    finrank L (U.map f) + finrank L V ≤ finrank L (V.map f) + finrank L U := by
  have h1 := finrank_map_add_inf_ker f U
  have h2 := finrank_map_add_inf_ker f V
  have h3 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f) h)
  omega

namespace U8

variable {S : Setting L Γ} {H : Finset Γ}

namespace Inp

variable (X : Inp S H)

theorem s_le : X.s ≤ S.γ + 1 := by
  by_contra h
  push_neg at h
  have := X.hs29
  nlinarith

theorem s_lt_Z : X.s < finrank L S.Z := by
  have := X.s_le
  rw [Setting.finrank_Z_eq S X.hs]
  omega

/-! ### Lemma `s8-welldef` (a) -/

theorem exists_UU {P : Finset Γ} (hP : P.card ≤ X.s) {Λ : Γ → L}
    (hΛ : ∀ q, q ∉ H \ P → Λ q = 0) : ∃ G, (G, Λ) ∈ X.UU P := by
  have hZ := Setting.uniform_Z S P
  obtain ⟨y, hy, hyP⟩ := exists_interp hZ (by have := X.s_lt_Z; omega)
    (-∑ q, Λ q • X.th q)
  refine ⟨(∑ q, Λ q • X.th q) + y, hΛ, fun q hq => ?_, fun f hf => ?_⟩
  · simp [hyP q hq]
  · have hy0 : ∑ p, y p * f p = 0 := hy f hf
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hy0, add_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by
      rw [X.Θ_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring

theorem le_finrank_lamU {P : Finset Γ} (hP : P.card ≤ X.s) :
    (H \ P).card ≤ finrank L ((X.UU P).map (LinearMap.snd L (Γ → L) (Γ → L))) := by
  refine card_le_finrank_supp _ _ fun Λ hΛ => ?_
  obtain ⟨G, hG⟩ := X.exists_UU hP hΛ
  exact Submodule.mem_map.2 ⟨_, hG, rfl⟩

theorem le_finrank_UU {P : Finset Γ} (hP : P.card ≤ X.s) :
    (H \ P).card + finrank L (van S.Z P) ≤ finrank L (X.UU P) := by
  have h1 := finrank_map_add_inf_ker (LinearMap.snd L (Γ → L) (Γ → L)) (X.UU P)
  have h2 := X.le_finrank_lamU hP
  have h3 : (van S.Z P).map (LinearMap.inl L (Γ → L) (Γ → L)) ≤
      X.UU P ⊓ LinearMap.ker (LinearMap.snd L (Γ → L) (Γ → L)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(X.mem_UU_zero).2 hy, by simp⟩
  have h4 := Submodule.finrank_mono h3
  have h5 := (Submodule.equivMapOfInjective (LinearMap.inl L (Γ → L) (Γ → L))
    LinearMap.inl_injective (van S.Z P)).finrank_eq
  omega

/-! ### Lemma `s7-decomp` (b) -/

theorem Dh_decomp {P : Finset Γ} (hP : P ⊆ H) {l : Γ} (hl : l ∈ H) (hlP : l ∉ P) {f : Γ → L}
    (hf : f ∈ Dh X.F X.Sf P) : ∃ w0 ∈ S.W, ∃ vv : Γ → Γ → L,
      (∀ m ∈ P, vv m ∈ X.Sf ∧ vv m m = 0 ∧ vv m l = 0) ∧
        f = X.F.a * w0 + ∑ m ∈ P, X.F.b m * vv m := by
  let K : Submodule L (Γ → L) :=
    { carrier := {f | ∃ w0 ∈ S.W, ∃ vv : Γ → Γ → L,
        (∀ m ∈ P, vv m ∈ X.Sf ∧ vv m m = 0 ∧ vv m l = 0) ∧
          f = X.F.a * w0 + ∑ m ∈ P, X.F.b m * vv m}
      add_mem' := by
        rintro _ _ ⟨w, hw, vv, hvv, rfl⟩ ⟨w', hw', vv', hvv', rfl⟩
        refine ⟨w + w', S.W.add_mem hw hw', vv + vv', fun m hm =>
          ⟨X.Sf.add_mem (hvv m hm).1 (hvv' m hm).1, by simp [(hvv m hm).2.1, (hvv' m hm).2.1],
            by simp [(hvv m hm).2.2, (hvv' m hm).2.2]⟩, ?_⟩
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel
      zero_mem' := ⟨0, S.W.zero_mem, 0, fun m _ => ⟨X.Sf.zero_mem, rfl, rfl⟩, by simp⟩
      smul_mem' := by
        rintro c _ ⟨w, hw, vv, hvv, rfl⟩
        refine ⟨c • w, S.W.smul_mem c hw, c • vv, fun m hm =>
          ⟨X.Sf.smul_mem c (hvv m hm).1, by simp [(hvv m hm).2.1], by simp [(hvv m hm).2.2]⟩, ?_⟩
        simp only [Pi.smul_apply, smul_add, Finset.smul_sum, mul_smul_comm] }
  have hK : Dh X.F X.Sf P ≤ K := by
    refine Dh_le_of X.F (fun w hw => ⟨w, hw, 0, fun m _ => ⟨X.Sf.zero_mem, rfl, rfl⟩, by simp⟩)
      (fun m hm v hv hvm => ?_)
    have hml : m ≠ l := fun h => hlP (h ▸ hm)
    obtain ⟨x, hx, hxm, hxl, hbx⟩ := X.K_nz m (hP hm) l hl hml
    obtain ⟨w', hw', hbw⟩ := X.F.mem_aW.1 hbx
    refine ⟨v l • w', S.W.smul_mem _ hw', Pi.single m (v - v l • x), fun m' hm' => ?_, ?_⟩
    · by_cases h : m' = m
      · subst h
        refine ⟨by simpa using X.Sf.sub_mem hv (X.Sf.smul_mem (v l) hx), ?_, ?_⟩ <;>
          simp [hvm, hxm, hxl]
      · simp [h, X.Sf.zero_mem]
    · rw [Finset.sum_eq_single m (fun m' _ h => by simp [h]) (fun h => absurd hm h)]
      rw [Pi.single_eq_same, mul_sub, mul_smul_comm, mul_smul_comm, hbw]
      abel
  exact hK hf

/-! ### Lemma `s8-old-rows` -/

theorem Ct_old {P : Finset Γ} {i : Γ} (hP : insert i P ⊆ H) (hiP : i ∉ P)
    {u : (Γ → L) × (Γ → L)} (hu : u ∈ X.VV P) (hu' : u ∈ X.UU (insert i P))
    {x : Γ → L} (hx : x ∈ Dh X.F X.Sf P) : X.Ct i x u = 0 := by
  have hi : i ∈ insert i P := Finset.mem_insert_self i P
  suffices Dh X.F X.Sf P ≤ LinearMap.ker ((X.Ct i).flip u) by
    have := this hx; rwa [LinearMap.mem_ker, LinearMap.flip_apply] at this
  refine Dh_le_of X.F (fun w hw => ?_) (fun l hl v hv hvl => ?_)
  · rw [LinearMap.mem_ker, LinearMap.flip_apply]
    exact Ct_aW hP hu' hi hw
  · rw [LinearMap.mem_ker, LinearMap.flip_apply]
    have hli : l ≠ i := fun h => hiP (h ▸ hl)
    have hlH : l ∈ H := hP (Finset.mem_insert_of_mem hl)
    obtain ⟨x0, hx0, hx0l, hx0i, hbx⟩ := X.K_nz l hlH i (hP hi) hli
    obtain ⟨w', hw', hbw⟩ := X.F.mem_aW.1 hbx
    have hv' : v - v i • x0 ∈ X.Sf := X.Sf.sub_mem hv (X.Sf.smul_mem _ hx0)
    have hv'i : (v - v i • x0) i = 0 := by simp [hx0i]
    have hv'l : (v - v i • x0) l = 0 := by simp [hx0l, hvl]
    have e : X.F.b l * v = X.F.b l * (v - v i • x0) + X.F.a * (v i • w') := by
      rw [mul_sub, mul_smul_comm, mul_smul_comm, hbw]; abel
    rw [e, map_add, LinearMap.add_apply, Ct_aW hP hu' hi (S.W.smul_mem _ hw'), add_zero,
      Ct_symm hP hu' hi (Finset.mem_insert_of_mem hl) (X.Sf_le hv') hv'i hv'l]
    exact ((X.mem_VV).1 hu).2 l hl _ (gen_mem_Dh X.F (hP hi) hv' hv'i)

/-! ### Lemma `s8-error` -/

theorem Ct_error {P : Finset Γ} {i : Γ} (hP : insert i P ⊆ H) {l : Γ}
    (hlH : l ∈ H) (hl : l ∉ insert i P) {v : Γ → L} (hv : v ∈ X.Sf) (hvl : v l = 0)
    (hvD : X.F.b i * v ∈ Dh X.F X.Sf P) :
    ∃ ω : L, ∀ u ∈ X.VV P, u ∈ X.UU (insert i P) → X.Ct i (X.F.b l * v) u = ω * u.2 l := by
  have hPH : P ⊆ H := (Finset.subset_insert i P).trans hP
  have hlP : l ∉ P := fun h => hl (Finset.mem_insert_of_mem h)
  have hiH : i ∈ H := hP (Finset.mem_insert_self i P)
  obtain ⟨w0, hw0, vv, hvv, hdec⟩ := X.Dh_decomp hPH hlH hlP hvD
  have hvW := X.Sf_le hv
  have hvvW : ∀ m ∈ P, vv m ∈ S.W := fun m hm => X.Sf_le (hvv m hm).1
  -- differentiating the decomposition at `q ∈ H - (P + i)`
  have hdiff : ∀ q ∈ H, q ∉ insert i P →
      X.xi q (X.F.b i) * v q = w0 q + ∑ m ∈ P, X.xi q (X.F.b m) * vv m q := by
    intro q hq hqiP
    have hqi : q ≠ i := fun h => hqiP (h ▸ Finset.mem_insert_self _ _)
    have h := congrArg (X.Θ q) hdec
    rw [X.Θ_mul q (X.F.b_mem i) hvW, map_add, map_sum, X.Θ_mul q X.F.a_mem hw0, X.xi_a hq,
      X.F.a_van q hq, X.F.b_other hiH hq hqi,
      Finset.sum_congr rfl fun m hm => X.Θ_mul q (X.F.b_mem m) (hvvW m hm)] at h
    rw [Finset.sum_congr rfl fun m hm => by
      rw [X.F.b_other (hPH hm) hq (fun h => hqiP (Finset.mem_insert_of_mem (h ▸ hm)))]] at h
    simpa using h
  have hw0l : w0 l = 0 := by
    have := hdiff l hlH hl
    rw [hvl, mul_zero, Finset.sum_eq_zero fun m hm => by rw [(hvv m hm).2.2, mul_zero],
      add_zero] at this
    exact this.symm
  refine ⟨X.xi l w0 + ∑ m ∈ P, X.xi l (X.F.b m) * X.xi l (vv m) - X.xi l (X.F.b i) * X.xi l v,
    fun u hu hu' => ?_⟩
  have huU := X.VV_le_UU P hu
  -- each `C̃_m`, `m ∈ P`, kills `B_l v_m`
  have hm0 : ∀ m ∈ P, ∑ q ∈ Hᶜ, (X.F.b l * vv m) q * (X.F.b m q * u.1 q) / X.F.a q =
      ∑ q, u.2 q * (X.xi q (X.F.b m) * X.Θ q (X.F.b l * vv m)) := by
    intro m hm
    have := ((X.mem_VV).1 hu).2 m hm _ (gen_mem_Dh X.F hlH (hvv m hm).1 (hvv m hm).2.2)
    rwa [Ct_apply, sub_eq_zero] at this
  have hw : ∑ q ∈ Hᶜ, X.F.b l q * w0 q * u.1 q = ∑ q, u.2 q * X.Θ q (X.F.b l * w0) := by
    rw [sum_compl_of_van (f := fun q => X.F.b l q * w0 q * u.1 q) (fun q hq => ?_),
      ← huU.2.2 _ (by rw [pow_two]; exact Submodule.mul_mem_mul (X.F.b_mem l) hw0)]
    · exact Finset.sum_congr rfl fun q _ => by simp only [Pi.mul_apply]; ring
    · by_cases hql : q = l
      · subst hql; simp [hw0l]
      · simp [X.F.b_other hlH hq hql]
  have hS1 : ∑ q ∈ Hᶜ, (X.F.b l * v) q * (X.F.b i q * u.1 q) / X.F.a q =
      ∑ q ∈ Hᶜ, X.F.b l q * w0 q * u.1 q +
        ∑ m ∈ P, ∑ q ∈ Hᶜ, (X.F.b l * vv m) q * (X.F.b m q * u.1 q) / X.F.a q := by
    rw [Finset.sum_comm (s := P), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have haq := X.F.a_ne q (Finset.mem_compl.1 hq)
    have hq' := congrFun hdec q
    simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply] at hq' ⊢
    calc X.F.b l q * v q * (X.F.b i q * u.1 q) / X.F.a q
        = X.F.b l q * u.1 q / X.F.a q * (X.F.b i q * v q) := by ring
      _ = X.F.b l q * u.1 q / X.F.a q * (X.F.a q * w0 q + ∑ m ∈ P, X.F.b m q * vv m q) := by
          rw [hq']
      _ = _ := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · field_simp
          · exact Finset.sum_congr rfl fun m _ => by ring
  rw [Ct_apply, hS1, hw, Finset.sum_congr rfl hm0, Finset.sum_comm (s := P),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hE : ∀ q, u.2 q * X.Θ q (X.F.b l * w0) +
      ∑ m ∈ P, u.2 q * (X.xi q (X.F.b m) * X.Θ q (X.F.b l * vv m)) -
        u.2 q * (X.xi q (X.F.b i) * X.Θ q (X.F.b l * v)) =
      u.2 q * (X.Θ q (X.F.b l * w0) + ∑ m ∈ P, X.xi q (X.F.b m) * X.Θ q (X.F.b l * vv m) -
        X.xi q (X.F.b i) * X.Θ q (X.F.b l * v)) := fun q => by
    rw [mul_sub, mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun q _ => hE q]
  rw [sum_lam_congr hu' (ψ := fun q => if q = l then
    X.xi l w0 + ∑ m ∈ P, X.xi l (X.F.b m) * X.xi l (vv m) - X.xi l (X.F.b i) * X.xi l v
    else 0) ?_]
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  intro q hq hqiP
  have hd := hdiff q hq hqiP
  rw [X.Θ_mul q (X.F.b_mem l) hw0, X.Θ_mul q (X.F.b_mem l) hvW,
    Finset.sum_congr rfl fun m hm => by rw [X.Θ_mul q (X.F.b_mem l) (hvvW m hm)]]
  have h1 : ∑ m ∈ P, X.xi q (X.F.b m) * (X.xi q (X.F.b l) * vv m q + X.F.b l q * X.xi q (vv m)) =
      X.xi q (X.F.b l) * ∑ m ∈ P, X.xi q (X.F.b m) * vv m q +
        X.F.b l q * ∑ m ∈ P, X.xi q (X.F.b m) * X.xi q (vv m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1]
  by_cases hql : q = l
  · subst hql
    rw [if_pos rfl, X.F.b_self hlH]
    linear_combination (-(X.xi q (X.F.b q))) * hd
  · rw [if_neg hql, X.F.b_other hlH hq hql]
    linear_combination (-(X.xi q (X.F.b l))) * hd

/-! ### Proposition `s8-cost` -/

theorem VV_insert {P : Finset Γ} {i : Γ} :
    X.VV (insert i P) = (X.VV P ⊓ X.UU (insert i P)) ⊓ LinearMap.ker (X.PhiC i) := by
  ext u
  simp only [Submodule.mem_inf, mem_VV, mem_ker_PhiC, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨X.UU_anti (Finset.subset_insert i P) h1, fun m hm => h2 m (Or.inr hm)⟩, h1⟩,
      h2 i (Or.inl rfl)⟩
  · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩
    exact ⟨h3, fun m hm => hm.elim (fun h => h ▸ h4) (h2 m)⟩

theorem PhiC_apply (i : Γ) (u : (Γ → L) × (Γ → L)) (x : ↥(Dh X.F X.Sf H)) :
    X.PhiC i u x = X.Ct i x u := rfl

/-- Codimension of `ℛ = 𝒱_P ∩ 𝒰_{P+i}` in `𝒰_{P+i}`. -/
theorem codim_R {P : Finset Γ} {i : Γ} :
    finrank L (X.UU (insert i P)) + finrank L (X.VV P) ≤
      finrank L ↥(X.VV P ⊓ X.UU (insert i P)) + finrank L (X.UU P) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.VV P) (X.UU (insert i P))
  have h2 := Submodule.finrank_mono
    (sup_le (X.VV_le_UU P) (X.UU_anti (Finset.subset_insert i P)))
  omega

/-- The old rows cost at most `b - δ_P` on `ℛ`. -/
theorem codim_old {P : Finset Γ} {i : Γ} (hP : insert i P ⊆ H) (hiP : i ∉ P) :
    finrank L ↥(X.VV P ⊓ X.UU (insert i P)) + finrank L (Dh X.F X.Sf P) ≤
      finrank L (X.VV (insert i P)) + finrank L (Dh X.F X.Sf H) := by
  rw [X.VV_insert]
  exact finrank_le_ann (Dh_mono X.F le_rfl ((Finset.subset_insert i P).trans hP)) (X.PhiC i) _
    (fun u hu x hx => X.Ct_old hP hiP hu.1 hu.2 hx)

/-- First line of (37) and the old rows: `λ(𝒱_{P+i}) ≠ 0`. -/
theorem lamV_ne_bot {P : Finset Γ} {i : Γ} (hP : insert i P ⊆ H) (hiP : i ∉ P)
    (hcard : (insert i P).card ≤ X.s)
    (hcost : finrank L (X.UU P) + (S.r + 1) ≤ finrank L (X.VV P) + finrank L (Dh X.F X.Sf P)) :
    X.lamV (insert i P) ≠ ⊥ := by
  intro hbot
  have hPH : P ⊆ H := (Finset.subset_insert i P).trans hP
  have hiH : i ∈ H := hP (Finset.mem_insert_self i P)
  have hc1 : (insert i P).card = P.card + 1 := Finset.card_insert_of_notMem hiP
  have h0 : ∀ u ∈ X.VV (insert i P), u.2 = 0 := fun u hu => by
    have : u.2 ∈ X.lamV (insert i P) := (X.mem_lamV).2 ⟨u.1, hu⟩
    rw [hbot] at this; exact (Submodule.mem_bot L).1 this
  -- `𝒱_{P+i}` embeds into `Y_P(-i)`
  have hYI : finrank L (X.VV (insert i P)) ≤ finrank L (YI X.F X.Sf P {i}) := by
    have h1 := finrank_map_add_inf_ker (LinearMap.fst L (Γ → L) (Γ → L)) (X.VV (insert i P))
    have h2 : X.VV (insert i P) ⊓ LinearMap.ker (LinearMap.fst L (Γ → L) (Γ → L)) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu, hu1⟩
      rw [Submodule.mem_bot]
      exact Prod.ext (by simpa using hu1) (h0 u hu)
    have h3 : (X.VV (insert i P)).map (LinearMap.fst L (Γ → L) (Γ → L)) ≤ YI X.F X.Sf P {i} := by
      rintro _ ⟨u, hu, rfl⟩
      have hu' : u = (u.1, 0) := Prod.ext rfl (h0 u hu)
      have hvv := (X.mem_VV).1 hu
      refine ⟨?_, fun m hm x hx => ?_⟩
      · have := (X.mem_UU_zero).1 (hu' ▸ hvv.1)
        rwa [show P ∪ {i} = insert i P by ext; simp]
      · have := hvv.2 m (Finset.mem_insert_of_mem hm) x hx
        rw [hu', Ct_zero_snd] at this
        exact this
    have h4 := Submodule.finrank_mono h3
    rw [h2, finrank_bot] at h1
    omega
  have h1 := X.codim_R (P := P) (i := i)
  have h2 := X.codim_old hP hiP
  have h3 := X.le_finrank_UU hcard
  have h4 := X.restricted P hPH (by omega) i hiH hiP
  have h5 := Finset.card_sdiff_add_card_eq_card hP
  rw [X.F.card_H, hc1] at h5
  omega

theorem cost : ∀ P : Finset Γ, P ⊆ H → P.card ≤ X.s →
    finrank L (X.UU P) + (S.r + 1) ≤ finrank L (X.VV P) + finrank L (Dh X.F X.Sf P) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ _
    have : X.VV ∅ = X.UU ∅ := by simp [VV]
    rw [this, Dh_empty, X.F.finrank_aW X.hs]
  | insert i P hiP ih =>
    intro hP hcard
    have hPH : P ⊆ H := (Finset.subset_insert i P).trans hP
    have hiH : i ∈ H := hP (Finset.mem_insert_self i P)
    have hc1 : (insert i P).card = P.card + 1 := Finset.card_insert_of_notMem hiP
    have IH := ih hPH (by omega)
    have hne := X.lamV_ne_bot hP hiP hcard IH
    -- the space `V`
    let V : Submodule L (Γ → L) :=
      van X.Sf {i} ⊓ (Dh X.F X.Sf P).comap (LinearMap.mulLeft L (X.F.b i))
    have hVS : V ≤ X.Sf := fun v hv => (mem_van.1 hv.1).1
    have hVi : ∀ v ∈ V, v i = 0 := fun v hv => (mem_van.1 hv.1).2 i (Finset.mem_singleton_self i)
    have hVD : ∀ v ∈ V, X.F.b i * v ∈ Dh X.F X.Sf P := fun v hv => hv.2
    have hK : ∀ x ∈ X.Sf, x i = 0 → X.F.b i * x ∈ X.F.aW → x ∈ V := fun x hx hxi hbx =>
      ⟨mem_van.2 ⟨hx, fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hxi⟩,
        aW_le_Dh X.F _ _ hbx⟩
    have h12 := X.lemma12 i hiH V hVS hVi hK
    -- `dim V ≥ dim S - 1 - κ`
    have hκ : finrank L X.Sf + finrank L (Dh X.F X.Sf P) ≤
        finrank L V + 1 + finrank L (Dh X.F X.Sf (insert i P)) := by
      have h1 : finrank L (van X.Sf {i}) + finrank L (Dh X.F X.Sf P) ≤ finrank L V +
          finrank L ↥((van X.Sf {i}).map (LinearMap.mulLeft L (X.F.b i)) ⊔ Dh X.F X.Sf P) :=
        finrank_comap_codim (LinearMap.mulLeft L (X.F.b i)) (van X.Sf {i}) (Dh X.F X.Sf P)
      have h2 : (van X.Sf {i}).map (LinearMap.mulLeft L (X.F.b i)) ⊔ Dh X.F X.Sf P ≤
          Dh X.F X.Sf (insert i P) := by
        refine sup_le ?_ (Dh_mono X.F le_rfl (Finset.subset_insert i P))
        rintro _ ⟨v, hv, rfl⟩
        exact gen_mem_Dh X.F (Finset.mem_insert_self i P) (mem_van.1 hv).1
          ((mem_van.1 hv).2 i (Finset.mem_singleton_self i))
      have h3 := Submodule.finrank_mono h2
      have h4 := finrank_le_vanF_add_card (fun q => (LinearMap.proj q : (Γ → L) →ₗ[L] L))
        X.Sf {i}
      rw [← van_eq_vanF, Finset.card_singleton] at h4
      omega
    -- Lemma `s8-DV`
    have hDV : ∀ u ∈ X.VV P ⊓ X.UU (insert i P), ∀ x (hx : x ∈ Dh X.F V H),
        X.PhiC i u ⟨x, Dh_mono X.F hVS subset_rfl hx⟩ = 0 := by
      rintro u ⟨hu, hu'⟩ x hx
      rw [PhiC_apply]
      suffices Dh X.F V H ≤ LinearMap.ker ((X.Ct i).flip u) by
        have := this hx; rwa [LinearMap.mem_ker, LinearMap.flip_apply] at this
      refine Dh_le_of X.F (fun w hw => ?_) (fun l hl v hv hvl => ?_)
      · rw [LinearMap.mem_ker, LinearMap.flip_apply]
        exact Ct_aW hP hu' (Finset.mem_insert_self i P) hw
      · rw [LinearMap.mem_ker, LinearMap.flip_apply]
        by_cases hli : l = i
        · subst hli
          exact X.Ct_old hP hiP hu hu' (hVD v hv)
        by_cases hlP : l ∈ P
        · exact X.Ct_old hP hiP hu hu' (gen_mem_Dh X.F hlP (hVS hv) hvl)
        have hl' : l ∉ insert i P := by
          rw [Finset.mem_insert]; push_neg; exact ⟨hli, hlP⟩
        obtain ⟨ω, hω⟩ := X.Ct_error hP hl hl' (hVS hv) hvl (hVD v hv)
        rw [hω u hu hu']
        by_cases hω0 : ω = 0
        · rw [hω0, zero_mul]
        exfalso
        obtain ⟨Λ, hΛ, hΛl⟩ := X.exists_lamV_ne hP hne (Finset.mem_sdiff.2 ⟨hl, hl'⟩)
        obtain ⟨G, hG⟩ := (X.mem_lamV).1 hΛ
        have hGR := hG
        rw [X.VV_insert] at hGR
        have e1 := ((X.mem_VV).1 hG).2 i (Finset.mem_insert_self i P) _
          (gen_mem_Dh X.F hl (hVS hv) hvl)
        rw [hω (G, Λ) hGR.1.1 hGR.1.2] at e1
        exact hΛl ((mul_eq_zero.1 e1).resolve_left hω0)
    have hann := finrank_le_ann (Dh_mono X.F hVS (subset_refl H)) (X.PhiC i) _ hDV
    rw [← X.VV_insert] at hann
    have h1 := X.codim_R (P := P) (i := i)
    omega

end Inp

end U8

end Castelnuovo.Q.Sec
