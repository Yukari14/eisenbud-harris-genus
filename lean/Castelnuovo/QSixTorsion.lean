import Mathlib

/-!
# Torsion length is bounded by the degree of a maximal minor

This file proves `Castelnuovo.Q.torsion_count`: the "torsion length ≤ degree of a maximal
minor" step, done by counting `L`-dimensions of degree-truncated pieces instead of using the
Smith normal form.
-/

set_option linter.unusedSectionVars false

namespace Castelnuovo.Q

open Polynomial

variable {L : Type*} [Field L] {h : ℕ}

/-- Vectors of polynomials all of whose coefficients of index `≥ n` vanish
(i.e. every entry has degree `< n`). -/
def Nsub (L : Type*) [Field L] (h n : ℕ) : Submodule L (Fin h → L[X]) where
  carrier := {x | ∀ j m, n ≤ m → (x j).coeff m = 0}
  add_mem' := by
    intro a b ha hb j m hm
    simp [ha j m hm, hb j m hm]
  zero_mem' := by intro j m _; simp
  smul_mem' := by
    intro t a ha j m hm
    simp [ha j m hm]

/-- Elements that become members of `S` after multiplication by a nonzero polynomial. -/
def tors (S : Submodule L[X] (Fin h → L[X])) : Submodule L (Fin h → L[X]) where
  carrier := {x | ∃ ψ : L[X], ψ ≠ 0 ∧ ψ • x ∈ S}
  add_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine S.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact S.smul_mem _ hax
    · rw [mul_smul]; exact S.smul_mem _ hby
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro t x ⟨a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    rw [smul_comm]
    exact S.smul_of_tower_mem t hax

/-- The coefficient of `X ^ n` in every coordinate. -/
noncomputable def cf (L : Type*) [Field L] (h n : ℕ) : (Fin h → L[X]) →ₗ[L] (Fin h → L) :=
  LinearMap.pi fun j => (lcoeff L n) ∘ₗ LinearMap.proj j

lemma cf_apply (n : ℕ) (x : Fin h → L[X]) (j : Fin h) : cf L h n x j = (x j).coeff n := by
  simp [cf]

instance Nsub_fd (n : ℕ) : FiniteDimensional L (Nsub L h n) := by
  let f : Nsub L h n →ₗ[L] (Fin h → Fin n → L) :=
    (LinearMap.pi fun j => LinearMap.pi fun i : Fin n => (lcoeff L (i : ℕ)) ∘ₗ LinearMap.proj j)
      ∘ₗ (Nsub L h n).subtype
  refine FiniteDimensional.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  funext j
  ext m
  by_cases hm : m < n
  · have := congrFun (congrFun hab j) ⟨m, hm⟩
    simpa [f] using this
  · rw [a.2 j m (by omega), b.2 j m (by omega)]

/-- Top-coefficient criterion for `L[X]`-linear independence. -/
lemma indep_of_top {κ : Type*} [Fintype κ] (x : κ → (Fin h → L[X])) (n : ℕ)
    (hdeg : ∀ i j m, n < m → (x i j).coeff m = 0)
    (hind : LinearIndependent L (fun i j => (x i j).coeff n)) :
    LinearIndependent L[X] x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hdx : ∀ i j, (x i j).natDegree ≤ n := fun i j =>
    natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => hdeg i j m hm)
  have claim : ∀ e, (∀ i, (g i).natDegree ≤ e) → ∀ i, (g i).coeff e = 0 := by
    intro e hd
    refine Fintype.linearIndependent_iff.mp hind (fun i => (g i).coeff e) ?_
    funext j
    have := congrArg (fun z => (z j).coeff (e + n)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finsetSum_coeff,
      Pi.zero_apply, coeff_zero] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_add_eq_of_natDegree_le (hd i) (hdx i j)]
  have key : ∀ e, (∀ i, (g i).natDegree ≤ e) → ∀ i, g i = 0 := by
    intro e
    induction e with
    | zero =>
      intro hd i
      rw [eq_C_of_natDegree_le_zero (hd i), claim 0 hd i, C_0]
    | succ e ih =>
      intro hd
      apply ih
      intro i
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases Nat.lt_or_ge (e + 1) N with h1 | h1
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd i) h1)
      · have : N = e + 1 := by omega
        subst this
        exact claim (e + 1) hd i
  exact key (∑ i, (g i).natDegree)
    (fun i => Finset.single_le_sum (f := fun i => (g i).natDegree) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i))

/-- `L[X]`-independent families inside `tors (span F)` have at most `card ι` members. -/
lemma tors_indep_false {ι : Type*} [Fintype ι] (F : ι → (Fin h → L[X]))
    (hF : LinearIndependent L[X] F) (x : Fin (Fintype.card ι + 1) → (Fin h → L[X]))
    (hx : ∀ i, x i ∈ tors (Submodule.span L[X] (Set.range F)))
    (hxi : LinearIndependent L[X] x) : False := by
  set S := Submodule.span L[X] (Set.range F)
  choose ψ hψ0 hψ using hx
  have hz : LinearIndependent L[X] (fun i => ψ i • x i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have := Fintype.linearIndependent_iff.mp hxi (fun i => a i * ψ i)
      (by simpa [mul_smul] using ha) i
    exact (mul_eq_zero.mp this).resolve_right (hψ0 i)
  have : Module.Finite L[X] S := Module.Finite.span_of_finite L[X] (Set.finite_range F)
  have hz' : LinearIndependent L[X] (fun i => (⟨ψ i • x i, hψ i⟩ : S)) :=
    LinearIndependent.of_comp S.subtype hz
  have := hz'.fintype_card_le_finrank
  rw [finrank_span_eq_card hF, Fintype.card_fin] at this
  omega

lemma upper {ι : Type*} [Fintype ι] (F : ι → (Fin h → L[X])) (hF : LinearIndependent L[X] F) :
    ∀ n, Module.finrank L
      (tors (Submodule.span L[X] (Set.range F)) ⊓ Nsub L h n : Submodule L (Fin h → L[X])) ≤
      Fintype.card ι * n := by
  set S := Submodule.span L[X] (Set.range F)
  intro n
  induction n with
  | zero =>
    have : (tors S ⊓ Nsub L h 0 : Submodule L (Fin h → L[X])) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      funext j
      ext m
      simpa using hx.2 j m (Nat.zero_le m)
    rw [this, finrank_bot]; exact Nat.zero_le _
  | succ n ih =>
    set P := (tors S ⊓ Nsub L h (n + 1) : Submodule L (Fin h → L[X]))
    set Q := (tors S ⊓ Nsub L h n : Submodule L (Fin h → L[X]))
    have : FiniteDimensional L P := Submodule.finiteDimensional_of_le inf_le_right
    have : FiniteDimensional L Q := Submodule.finiteDimensional_of_le inf_le_right
    let f : P →ₗ[L] (Fin h → L) := cf L h n ∘ₗ P.subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    -- the range has dimension at most `card ι`
    have hrange : Module.finrank L (LinearMap.range f) ≤ Fintype.card ι := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      let B := Module.finBasis L (LinearMap.range f)
      let b : Fin (Fintype.card ι + 1) → LinearMap.range f :=
        fun i => B (Fin.castLE hlt i)
      have hb : LinearIndependent L b :=
        B.linearIndependent.comp _ (Fin.castLE_injective _)
      have hb' : LinearIndependent L (fun i => ((b i : LinearMap.range f) : Fin h → L)) :=
        hb.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
      have hpre : ∀ i, ∃ z : P, f z = b i := fun i => (b i).2
      choose z hz using hpre
      apply tors_indep_false F hF (fun i => ((z i : P) : Fin h → L[X]))
        (fun i => (z i).2.1)
      apply indep_of_top _ n
      · intro i j m hm
        exact (z i).2.2 j m hm
      · convert hb' using 1
        funext i j
        rw [← hz i]
        simp [f, cf_apply]
    -- the kernel injects into the previous step
    let g : LinearMap.ker f →ₗ[L] Q :=
      LinearMap.codRestrict Q (P.subtype ∘ₗ (LinearMap.ker f).subtype) (by
        intro w
        refine ⟨(w : P).2.1, ?_⟩
        intro j m hm
        rcases Nat.lt_or_ge n m with h1 | h1
        · exact (w : P).2.2 j m h1
        · rw [show m = n by omega]
          have hw : cf L h n ((w : P) : Fin h → L[X]) j = 0 :=
            congrFun (LinearMap.mem_ker.mp w.2) j
          rwa [cf_apply] at hw)
    have hg : Function.Injective g := by
      intro a b hab
      have := congrArg (fun z : Q => (z : Fin h → L[X])) hab
      exact Subtype.ext (Subtype.ext this)
    have hker := LinearMap.finrank_le_finrank_of_injective hg
    rw [Nat.mul_succ]
    omega

/-- The `L`-linear map `(a_r) ↦ ∑ a_r • F_r`, with `a_r` a polynomial of degree `< e r`. -/
noncomputable def Phi {ι : Type*} [Fintype ι] (F : ι → (Fin h → L[X])) (e : ι → ℕ) :
    (∀ r, Fin (e r) → L) →ₗ[L] (Fin h → L[X]) where
  toFun a := ∑ r, ((degreeLTEquiv L (e r)).symm (a r) : L[X]) • F r
  map_add' a b := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp [Finset.smul_sum, smul_assoc]

lemma Phi_inj {ι : Type*} [Fintype ι] (F : ι → (Fin h → L[X])) (e : ι → ℕ)
    (hF : LinearIndependent L[X] F) : Function.Injective (Phi F e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have := Fintype.linearIndependent_iff.mp hF _ ha
  funext r
  have h1 := this r
  simpa using h1

lemma Phi_mem_span {ι : Type*} [Fintype ι] (F : ι → (Fin h → L[X])) (e : ι → ℕ)
    (a : ∀ r, Fin (e r) → L) : Phi F e a ∈ Submodule.span L[X] (Set.range F) :=
  Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

lemma coeff_mul_vanish {p q : L[X]} {a b m : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (hm : a + b ≤ m) : (p * q).coeff m = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : a ≤ i
  · simp [hp i hi]
  · have : b < j := by simp only at hij; omega
    simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq this)]

lemma Phi_mem_Nsub {ι : Type*} [Fintype ι] (F : ι → (Fin h → L[X])) (e d : ι → ℕ) (N : ℕ)
    (hd : ∀ r j, (F r j).natDegree ≤ d r) (hed : ∀ r, e r + d r ≤ N)
    (a : ∀ r, Fin (e r) → L) : Phi F e a ∈ Nsub L h N := by
  refine Submodule.sum_mem _ fun r _ => ?_
  intro j m hm
  have hp := ((degreeLTEquiv L (e r)).symm (a r)).2
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
  simp only [Pi.smul_apply, smul_eq_mul]
  exact coeff_mul_vanish hp (hd r j) (le_trans (hed r) hm)

theorem torsion_count {L : Type*} [Field L] {h k : ℕ} {ι : Type*} [Fintype ι]
    {D : Type*} [AddCommGroup D] [Module L D] [FiniteDimensional L D]
    (v v' : Fin k → (Fin h → L)) (hv' : LinearIndependent L v')
    (G : Set (Fin h → L[X])) (hG : ∀ g ∈ G, ∀ j, (g j).natDegree ≤ 4)
    (E : (Fin h → L[X]) →ₗ[L] D)
    (hE : ∀ x ∈ Submodule.span L[X] (Set.range (fun i j => C (v i j) + X * C (v' i j)) ∪ G),
      E x = 0)
    (y : ι → (Fin h → L[X]))
    (hy : ∀ i, ∃ φ : L[X], φ ≠ 0 ∧ φ • y i ∈
      Submodule.span L[X] (Set.range (fun i j => C (v i j) + X * C (v' i j)) ∪ G))
    (hspan : Submodule.span L (Set.range (E ∘ y)) = ⊤) :
    Module.finrank L D + 3 * k ≤ 4 * h := by
  classical
  set c : Fin k → (Fin h → L[X]) := fun i j => C (v i j) + X * C (v' i j) with hc_def
  set J := Submodule.span L[X] (Set.range c ∪ G) with hJ_def
  -- Step 1: the columns are independent.
  have hcdeg : ∀ i j, (c i j).natDegree ≤ 1 := by
    intro i j
    simp only [c]
    compute_degree
  have hc : LinearIndependent L[X] c := by
    apply indep_of_top c 1
    · intro i j m hm
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hcdeg i j) hm)
    · convert hv' using 1
      funext i j
      simp [c, coeff_C]
  -- Step 2: a maximal independent family.
  let Good : ℕ → Prop := fun m => ∃ g : Fin m → (Fin h → L[X]), (∀ j, g j ∈ G) ∧
    LinearIndependent L[X] (Sum.elim c g)
  have good0 : Good 0 := by
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    refine hc.sum_type (linearIndependent_empty_type) ?_
    simp
  have goodBound : ∀ m, Good m → k + m ≤ h := by
    rintro m ⟨g, -, hli⟩
    have := hli.fintype_card_le_finrank
    simpa [Fintype.card_sum, Module.finrank_fin_fun] using this
  set m₀ := Nat.findGreatest Good h with hm₀
  have hgood : Good m₀ := Nat.findGreatest_spec (Nat.zero_le h) good0
  have hnot : ¬ Good (m₀ + 1) := by
    intro hg
    by_cases hle : m₀ + 1 ≤ h
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hg
    · have := goodBound _ hg
      omega
  obtain ⟨g, hgG, hFind⟩ := hgood
  set F := Sum.elim c g with hF_def
  set S := Submodule.span L[X] (Set.range F) with hS_def
  have hmax : ∀ g0 ∈ G, ∃ ψ : L[X], ψ ≠ 0 ∧ ψ • g0 ∈ S := by
    intro g0 hg0
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    apply hnot
    refine ⟨Fin.cons g0 g, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hg0
      · simpa using hgG j
    · rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fintype.sum_sum_type, Fin.sum_univ_succ] at ha
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ] at ha
      have h0 : a (Sum.inr 0) = 0 := by
        by_contra hne
        apply hcon _ hne
        have h2 : a (Sum.inr 0) • g0 + (∑ l, a (Sum.inl l) • c l +
            ∑ j : Fin m₀, a (Sum.inr j.succ) • g j) = 0 := by
          rw [← ha]; abel
        rw [eq_neg_of_add_eq_zero_left h2]
        refine S.neg_mem (S.add_mem (S.sum_mem fun l _ => S.smul_mem _ ?_)
          (S.sum_mem fun j _ => S.smul_mem _ ?_))
        · exact Submodule.subset_span ⟨Sum.inl l, rfl⟩
        · exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
      rw [h0, zero_smul, zero_add] at ha
      have hall := Fintype.linearIndependent_iff.mp hFind
        (Sum.elim (fun l => a (Sum.inl l)) (fun j => a (Sum.inr j.succ)))
        (by rw [Fintype.sum_sum_type]; simpa [F] using ha)
      intro i
      rcases i with l | j
      · simpa using hall (Sum.inl l)
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact h0
        · simpa using hall (Sum.inr j)
  -- Every element of `J` is torsion modulo `span F`.
  have hJS : ∀ x ∈ J, ∃ ψ : L[X], ψ ≠ 0 ∧ ψ • x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨l, rfl⟩ | hxG
      · exact ⟨1, one_ne_zero, by
          rw [one_smul]; exact Submodule.subset_span ⟨Sum.inl l, rfl⟩⟩
      · exact hmax x hxG
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      rw [smul_add]
      refine S.add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact S.smul_mem _ hax
      · rw [mul_smul]; exact S.smul_mem _ hby
    | smul t x _ hx =>
      obtain ⟨a, ha, hax⟩ := hx
      refine ⟨a, ha, ?_⟩
      rw [smul_comm]
      exact S.smul_mem _ hax
  have hSJ : S ≤ J := by
    rw [hS_def, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rcases r with l | j
    · exact Submodule.subset_span (Or.inl ⟨l, rfl⟩)
    · exact Submodule.subset_span (Or.inr (hgG j))
  -- Step 5: the count.
  set M := ∑ i, ∑ j, (y i j).natDegree with hM
  have hyN : ∀ i, y i ∈ Nsub L h (M + 4) := by
    intro i j m hm
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (y i j).natDegree ≤ ∑ j, (y i j).natDegree :=
      Finset.single_le_sum (f := fun j => (y i j).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j, (y i j).natDegree ≤ M :=
      Finset.single_le_sum (f := fun i => ∑ j, (y i j).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hyT : ∀ i, y i ∈ tors S := by
    intro i
    obtain ⟨φ, hφ, hφy⟩ := hy i
    obtain ⟨ψ, hψ, hψy⟩ := hJS _ hφy
    exact ⟨ψ * φ, mul_ne_zero hψ hφ, by rw [mul_smul]; exact hψy⟩
  set P := (tors S ⊓ Nsub L h (M + 4) : Submodule L (Fin h → L[X])) with hP
  have : FiniteDimensional L P := Submodule.finiteDimensional_of_le inf_le_right
  let E' : P →ₗ[L] D := E ∘ₗ P.subtype
  have hrangeE : LinearMap.range E' = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨y i, hyT i, hyN i⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker E'
  rw [hrangeE, finrank_top] at hrn
  let e : Fin k ⊕ Fin m₀ → ℕ := Sum.elim (fun _ => M + 3) (fun _ => M)
  let d : Fin k ⊕ Fin m₀ → ℕ := Sum.elim (fun _ => 1) (fun _ => 4)
  have hd : ∀ r j, (F r j).natDegree ≤ d r := by
    intro r j
    rcases r with l | j'
    · exact hcdeg l j
    · exact hG _ (hgG j') j
  have hed : ∀ r, e r + d r ≤ M + 4 := by
    intro r; rcases r with l | j' <;> simp [e, d]
  have hPhiP : ∀ a, Phi F e a ∈ P := fun a =>
    ⟨⟨1, one_ne_zero, by rw [one_smul]; exact Phi_mem_span F e a⟩,
      Phi_mem_Nsub F e d (M + 4) hd hed a⟩
  let Phi' : (∀ r, Fin (e r) → L) →ₗ[L] LinearMap.ker E' :=
    LinearMap.codRestrict (LinearMap.ker E') (LinearMap.codRestrict P (Phi F e) hPhiP) (by
      intro a
      rw [LinearMap.mem_ker]
      exact hE _ (hSJ (Phi_mem_span F e a)))
  have hPhi'inj : Function.Injective Phi' := by
    intro a b hab
    apply Phi_inj F e hFind
    have := congrArg (fun z : LinearMap.ker E' => ((z : P) : Fin h → L[X])) hab
    simpa [Phi'] using this
  have hdom := LinearMap.finrank_le_finrank_of_injective hPhi'inj
  rw [Module.finrank_pi_fintype] at hdom
  simp only [Module.finrank_fin_fun, Fintype.sum_sum_type, e, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdom
  have hup := upper F hFind (M + 4)
  simp only [Fintype.card_sum, Fintype.card_fin] at hup
  have hb := goodBound m₀ ⟨g, hgG, hFind⟩
  nlinarith

end Castelnuovo.Q
