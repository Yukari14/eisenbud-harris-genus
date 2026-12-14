import Castelnuovo.EnlargeMain
import Castelnuovo.InvChain

/-!
# The quadratic inverse theorem: batches and the lift of `W`

Source: `eh_large_ranges.tex`, §4, "Batches and the end of the proof".

Setting of `Castelnuovo.Enlarge` (algebraically closed constants, all places of degree one,
marks `P`, the starting map `σ` on `S` with `FitsOn P G 0 σ`, `deg G = e`, `dim S = s`).

* `batch`: a lift `ℓ` of `A ⊇ S` with least defect `R` extends to any `A' ⊇ A` with
  `t = dim SA' − dim SA < s`; the new least defect has degree `≤ deg R + (e + 1 − s + t)`.
  Every `y ∈ A'` has the space `D(y) = {f ∈ S : f y ∈ SA}` of dimension `≥ s − t` of
  denominators; they all give the same function, and Riemann–Roch on `σ(D(y))` bounds the
  common extra defect.
* `reach_chain`: greedy batching of a good chain costs at most `g + 3 Σ`, `g = e + 1 − s`.
* `exists_lift_chain`, `enlarge_chain`: the chain versions of `Enlarge.exists_lift`,
  `Enlarge.enlarge`.
-/

namespace Castelnuovo.Inverse

open Module TauCeti WithZero AlgebraicGeometry Castelnuovo.Enlarge
open scoped Classical

/-! ### Batching: the combinatorics -/

theorem exists_batch_end {n s : ℕ} (Sig : ℕ → ℕ)
    (hstep : ∀ i, i < n → Sig (i + 1) ≤ Sig i + (s - 1)) {i : ℕ} (hi : i < n) :
    ∃ j, i < j ∧ j ≤ n ∧ Sig j ≤ Sig i + (s - 1) ∧
      (j < n → Sig i + (s - 1) < Sig (j + 1)) := by
  refine ⟨Nat.findGreatest (fun j => Sig j ≤ Sig i + (s - 1)) n,
    Nat.le_findGreatest hi (hstep i hi), Nat.findGreatest_le n,
    Nat.findGreatest_spec (P := fun j => Sig j ≤ Sig i + (s - 1)) hi (hstep i hi), fun hlt => ?_⟩
  have := Nat.findGreatest_is_greatest (P := fun j => Sig j ≤ Sig i + (s - 1))
    (Nat.lt_succ_self _) hlt
  exact Nat.lt_of_not_le this

/-- **Greedy batching.** Consecutive maximal batches have total size at least `s ≥ g`, so two
batches cost at most three times their size. -/
theorem reach_chain {n s g M : ℕ} (Sig : ℕ → ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ n → Sig i ≤ Sig j)
    (hstep : ∀ i, i < n → Sig (i + 1) ≤ Sig i + (s - 1)) (hs : 1 ≤ s) (hgs : g ≤ s)
    (hM : M = g + 3 * (Sig n - Sig 0))
    (Reach : ℕ → ℕ → Prop) (hR : ∀ i b b', b ≤ b' → Reach i b → Reach i b')
    (hbatch : ∀ i j b, i ≤ j → j ≤ n → Sig j ≤ Sig i + (s - 1) →
      b + g + (Sig j - Sig i) ≤ M → Reach i b → Reach j (b + g + (Sig j - Sig i)))
    (h0 : Reach 0 0) : Reach n M := by
  suffices H : ∀ m i, n - i = m → i ≤ n → ∀ b, b ≤ 3 * (Sig i - Sig 0) → Reach i b →
      Reach n M by
    exact H n 0 (by omega) (Nat.zero_le _) 0 (Nat.zero_le _) h0
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm hi b hb hRi
  have h0i := hmono 0 i (Nat.zero_le _) hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · obtain ⟨j, hij, hjn, hjP, hjmax⟩ := exists_batch_end Sig hstep hlt
    have hij' := hmono i j hij.le hjn
    have hjn' := hmono j n hjn le_rfl
    have hRj := hbatch i j b hij.le hjn hjP (by omega) hRi
    rcases Nat.lt_or_ge j n with hjlt | hjge
    · obtain ⟨j', hjj', hj'n, hj'P, -⟩ := exists_batch_end Sig hstep hjlt
      have hmax := hjmax hjlt
      have h1 := hmono (j + 1) j' hjj' hj'n
      have h2 := hmono j' n hj'n le_rfl
      have hRj' := hbatch j j' _ hjj'.le hj'n hj'P (by omega) hRj
      exact ih (n - j') (by omega) j' rfl hj'n _ (by omega) hRj'
    · have hjeq : j = n := by omega
      rw [hjeq] at hRj
      exact hR _ _ _ (by omega) hRj
  · have hieq : i = n := by omega
    subst hieq
    exact hR _ _ _ (by omega) hRi

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {d : ℕ} {P : Fin d → Place k F}

/-! ### Divisor lemmas -/

/-- A least nonnegative divisor with an `⊓`-closed property. -/
theorem exists_least_of_inf (hF : IsFunctionField k F) {p : Divisor k F → Prop}
    (hinf : ∀ A B, p A → p B → p (A ⊓ B)) (hne : ∃ R, 0 ≤ R ∧ p R) :
    ∃ R, IsLeast {R | 0 ≤ R ∧ p R} R := by
  have hexn : ∃ n : ℕ, ∃ R, (0 ≤ R ∧ p R) ∧ Divisor.degree R = n := by
    obtain ⟨R, hR⟩ := hne
    exact ⟨(Divisor.degree R).toNat, R, hR,
      (Int.toNat_of_nonneg (Divisor.degree_nonneg hR.1)).symm⟩
  obtain ⟨R, hR, hRn⟩ := Nat.find_spec hexn
  refine ⟨R, hR, fun R' hR' => ?_⟩
  have hinf' : 0 ≤ R ⊓ R' ∧ p (R ⊓ R') := ⟨le_inf hR.1 hR'.1, hinf _ _ hR.2 hR'.2⟩
  have hmin := Nat.find_min' hexn ⟨R ⊓ R', hinf',
    (Int.toNat_of_nonneg (Divisor.degree_nonneg hinf'.1)).symm⟩
  have h1 := Divisor.degree_le_of_le (inf_le_left : R ⊓ R' ≤ R)
  have h2 := Divisor.degree_nonneg hinf'.1
  have heq := Divisor.eq_of_le_of_degree_eq hF (inf_le_left : R ⊓ R' ≤ R) (by omega)
  exact inf_eq_left.mp heq

theorem add_inf_le (R A B : Divisor k F) : (R + A) ⊓ (R + B) ≤ R + A ⊓ B := by
  rw [WeilDivisor.le_iff]
  intro Q
  rw [coeff_inf, WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_add, coeff_inf]
  omega

theorem degree_sup_add_le {R A B : Divisor k F} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Divisor.degree ((R + A) ⊔ (R + B)) ≤
      Divisor.degree R + Divisor.degree A + Divisor.degree B := by
  have h : (R + A) ⊔ (R + B) ≤ R + (A + B) :=
    sup_le (add_le_add le_rfl (le_add_of_nonneg_right hB))
      (add_le_add le_rfl (le_add_of_nonneg_left hA))
  have := Divisor.degree_le_of_le h
  rw [map_add, map_add] at this
  omega

theorem mem_rr_sub_of_le_zeroDiv (hF : IsFunctionField k F) {G B : Divisor k F} {w : F}
    (hw : w ≠ 0) (hB : B ≤ zeroDiv hF G hw) : w ∈ riemannRochSpace (G - B) := by
  rw [mem_riemannRochSpace_iff_neg_le_ord hw]
  intro Q
  have := WeilDivisor.coeff_le_coeff hB Q
  rw [coeff_zeroDiv] at this
  rw [WeilDivisor.coeff_sub]
  omega

/-- **Riemann–Roch on the image of `σ`.** A nonzero subspace of `S` mapped by `σ` into
`L(G − B)` has dimension at most `e − deg B + 1`. -/
theorem finrank_le_of_mem_rr [IsAlgClosed k] (hF : IsFunctionField k F) {G : Divisor k F}
    {e : ℕ} (he : Divisor.degree G = e) {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    (X : Submodule k σ.domain) (hX : X ≠ ⊥) (B : Divisor k F)
    (hB : ∀ x ∈ X, σ x ∈ riemannRochSpace (G - B)) :
    (finrank k X : ℤ) ≤ e - Divisor.degree B + 1 := by
  haveI := finiteDimensional_riemannRochSpace hF (G - B)
  have hinj : Function.Injective σ.toFun :=
    injective_of_fits (fun i => WeilDivisor.coeff_zero _) hσ
  let φ : X →ₗ[k] riemannRochSpace (G - B) :=
    { toFun := fun x => ⟨σ x, hB x x.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        show σ (↑(x + y)) = σ ↑x + σ ↑y
        rw [Submodule.coe_add, LinearPMap.map_add]
      map_smul' := fun c x => by
        apply Subtype.ext
        show σ (↑(c • x)) = c • σ ↑x
        rw [Submodule.coe_smul, LinearPMap.map_smul] }
  have hφ : Function.Injective φ := fun x y hxy => by
    have h := congrArg Subtype.val hxy
    exact Subtype.ext (hinj h)
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  have hne : riemannRochSpace (G - B) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff X).mp hX
    intro hbot
    have h0 := hB x hx
    rw [hbot] at h0
    have h00 : σ.toFun x = σ.toFun 0 := by
      rw [map_zero]; exact (Submodule.mem_bot k).mp h0
    exact hx0 (hinj h00)
  have h2 := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hne
  rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp
    isIntegrallyClosedIn_of_isAlgClosed, Divisor.dim_def, map_sub, he] at h2
  omega

/-! ### One batch -/

/-- **One batch.** -/
theorem batch [IsAlgClosed k] (hF : IsFunctionField k F)
    (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {ℓ : (Fin d → k) →ₗ.[k] F} (hσℓ : σ ≤ ℓ) {R : Divisor k F}
    (hR : IsLeast {R | 0 ≤ R ∧ FitsOn P G R ℓ} R)
    {A' : Submodule k (Fin d → k)} (hAA' : ℓ.domain ≤ A') {t : ℕ}
    (ht : finrank k ↥(σ.domain * A') ≤ finrank k ↥(σ.domain * ℓ.domain) + t)
    (hts : t < finrank k σ.domain)
    (hd1 : (e : ℤ) + Divisor.degree R + 2 * e < d)
    (hd2 : (e : ℤ) + Divisor.degree R + 3 * ((e : ℤ) + 1 - finrank k σ.domain + t) < d) :
    ∃ τ : (Fin d → k) →ₗ.[k] F, ℓ ≤ τ ∧ τ.domain = A' ∧
      ∃ R', IsLeast {R | 0 ≤ R ∧ FitsOn P G R τ} R' ∧
        Divisor.degree R' ≤ Divisor.degree R + ((e : ℤ) + 1 - finrank k σ.domain + t) := by
  have hR0 := hR.1.1
  have hRnn := Divisor.degree_nonneg hR0
  -- the denominators of `y`
  have hker : ∀ y ∈ A', ∃ X : Submodule k σ.domain, finrank k σ.domain ≤ finrank k X + t ∧
      ∀ f ∈ X, (f : Fin d → k) * y ∈ σ.domain * ℓ.domain := by
    intro y hy
    let φ : σ.domain →ₗ[k] ↥((σ.domain * A').map (σ.domain * ℓ.domain).mkQ) :=
      { toFun := fun u => ⟨(σ.domain * ℓ.domain).mkQ ((u : Fin d → k) * y),
          Submodule.mem_map_of_mem (Submodule.mul_mem_mul u.2 hy)⟩
        map_add' := fun _ _ => by ext1; simp [add_mul]
        map_smul' := fun _ _ => by ext1; simp [smul_mul_assoc] }
    refine ⟨LinearMap.ker φ, ?_, fun f hf => ?_⟩
    · have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 := Submodule.finrank_le (LinearMap.range φ)
      have h3 := finrank_quot σ.domain ℓ.domain A' hAA'
      omega
    · have := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
  -- the lift of each vector, with an extra defect of degree `≤ e + 1 − s + t`
  have hlift : ∀ y ∈ A', ∃ q : F, ∃ B : Divisor k F, 0 ≤ B ∧
      Divisor.degree B ≤ (e : ℤ) + 1 - finrank k σ.domain + t ∧ Fits P G (R + B) q y := by
    intro y hy
    obtain ⟨X, hXdim, hXmem⟩ := hker y hy
    have hX0 : X ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hXdim; omega
    have hq : ∀ f : σ.domain, f ∈ X → f ≠ 0 → ∃ q : F, ∃ hw : σ f ≠ 0,
        Fits P G (R + zeroDiv hF G hw) q y := by
      intro f hf hf0
      have hf0' : (f : Fin d → k) ≠ 0 := fun h => hf0 (Subtype.ext h)
      obtain ⟨v, hv⟩ := exists_fits_of_mem_mul hR0 hσ hR.1.2 (hXmem f hf)
      have hw0 := σ_ne_zero hσ f.2 hf0'
      exact ⟨v / σ f, hw0, Fits.div hF hR0 hGP hw0 (hσ f) hv⟩
    have hZ0 : ∀ (f : σ.domain) (hw : σ f ≠ 0), 0 ≤ zeroDiv hF G hw :=
      fun f hw => zeroDiv_nonneg hF hw (σ_mem hσ f)
    have hZd : ∀ (f : σ.domain) (hw : σ f ≠ 0), Divisor.degree (zeroDiv hF G hw) = e :=
      fun f hw => by rw [degree_zeroDiv, he]
    obtain ⟨f₀, hf₀X, hf₀0⟩ := (Submodule.ne_bot_iff X).mp hX0
    obtain ⟨q, hw₀, hq₀⟩ := hq f₀ hf₀X hf₀0
    obtain ⟨B, hB⟩ := exists_least_of_inf hF (p := fun Z => Fits P G (R + Z) q y)
      (fun Z Z' hZ hZ' => (Fits.inf hZ hZ').mono (add_inf_le R Z Z'))
      ⟨_, hZ0 f₀ hw₀, hq₀⟩
    refine ⟨q, B, hB.1.1, ?_, hB.1.2⟩
    have hmemB : ∀ f ∈ X, σ f ∈ riemannRochSpace (G - B) := by
      intro f hf
      by_cases hf0 : f = 0
      · rw [hf0, LinearPMap.map_zero]; exact zero_mem _
      obtain ⟨q', hw, hq'⟩ := hq f hf hf0
      have heq : q' = q := Fits.eq hF hdeg hP hGP hq' hq₀ (by
        have := degree_sup_add_le (R := R) (hZ0 f hw) (hZ0 f₀ hw₀)
        rw [hZd, hZd] at this
        rw [he]
        omega)
      rw [heq] at hq'
      exact mem_rr_sub_of_le_zeroDiv hF hw (hB.2 ⟨hZ0 f hw, hq'⟩)
    have h1 := finrank_le_of_mem_rr hF he hσ X hX0 B hmemB
    omega
  choose g Bf hBf0 hBfd hg using fun (y : A') => hlift y.1 y.2
  have hBdnn : ∀ y, 0 ≤ Divisor.degree (Bf y) := fun y => Divisor.degree_nonneg (hBf0 y)
  -- linearity
  have hadd : ∀ x y : A', g (x + y) = g x + g y := by
    intro x y
    obtain ⟨h1, h2, h3⟩ := le_sum3 (hBf0 x) (hBf0 y) (hBf0 (x + y))
    refine Fits.eq hF hdeg hP hGP (hg (x + y)) (R' := R + (Bf x + Bf y + Bf (x + y)))
      (((hg x).mono (add_le_add le_rfl h1)).add ((hg y).mono (add_le_add le_rfl h2))) ?_
    rw [sup_eq_right.mpr (add_le_add le_rfl h3), map_add, map_add, map_add, he]
    have := hBfd x; have := hBfd y; have := hBfd (x + y)
    have := hBdnn x; have := hBdnn y; have := hBdnn (x + y)
    omega
  have hsmul : ∀ (c : k) (x : A'), g (c • x) = c • g x := by
    intro c x
    have h1 := ((hg x).smul c).mono (add_le_add (le_refl R)
      (le_add_of_nonneg_right (hBf0 (c • x))))
    refine Fits.eq hF hdeg hP hGP (hg (c • x)) (R' := R + (Bf x + Bf (c • x))) h1 ?_
    have hs : (R + Bf (c • x)) ⊔ (R + (Bf x + Bf (c • x))) = R + (Bf x + Bf (c • x)) :=
      sup_eq_right.mpr (add_le_add le_rfl (le_add_of_nonneg_left (hBf0 x)))
    rw [hs, map_add, map_add, he]
    have := hBfd x; have := hBfd (c • x); have := hBdnn x; have := hBdnn (c • x)
    omega
  let τ0 : A' →ₗ[k] F :=
    { toFun := g
      map_add' := hadd
      map_smul' := hsmul }
  let τ : (Fin d → k) →ₗ.[k] F := ⟨A', τ0⟩
  -- `τ` extends `ℓ`
  have hℓτ : ℓ ≤ τ := by
    refine ⟨hAA', fun x y hxy => ?_⟩
    show ℓ x = g y
    refine Fits.eq hF hdeg hP hGP (hR.1.2 x) (R' := R + Bf y) ?_ ?_
    · rw [hxy]; exact hg y
    · rw [sup_eq_right.mpr (le_add_of_nonneg_right (hBf0 y)), map_add, he]
      have := hBfd y; have := hBdnn y
      omega
  -- a uniform bound
  let b := Module.finBasis k A'
  have hunif : FitsOn P G (R + ∑ j, Bf (b j)) τ := by
    intro y
    have hy := b.sum_repr y
    have hfits := fits_sum (P := P) (D := G) (R := R + ∑ j, Bf (b j)) Finset.univ
      (fun j => b.repr y j) (fun j => g (b j)) (fun j => ((b j : A') : Fin d → k))
      (fun j _ => (hg (b j)).mono (add_le_add le_rfl
        (Finset.single_le_sum (fun j _ => hBf0 (b j)) (Finset.mem_univ j))))
    have e1 : τ y = ∑ j, b.repr y j • g (b j) := by
      show τ0 y = _
      conv_lhs => rw [← hy]
      rw [map_sum]
      simp only [map_smul]
      rfl
    have e2 : ((y : A') : Fin d → k) = ∑ j, b.repr y j • ((b j : A') : Fin d → k) := by
      have := congrArg Subtype.val hy.symm
      rw [this, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
    rw [e1, e2]
    exact hfits
  have hunif0 : 0 ≤ R + ∑ j, Bf (b j) :=
    add_nonneg hR0 (Finset.sum_nonneg fun j _ => hBf0 (b j))
  obtain ⟨R', hR'⟩ := exists_least_defect hF ⟨_, hunif0, hunif⟩
  obtain ⟨t1, ht1⟩ := exists_attain hR'
  have h1 := ht1 (R + Bf t1) (add_nonneg hR0 (hBf0 t1)) (hg t1)
  have h2 := Divisor.degree_le_of_le h1
  rw [map_add] at h2
  have := hBfd t1
  exact ⟨τ, hℓτ, rfl, R', hR', by omega⟩

/-! ### The lift along a good chain -/

/-- **The lift of `W` along a good chain**, with least defect of degree at most
`(e + 1 − s) + 3 Σ`, where `dim SW ≤ dim S² + Σ`. -/
theorem exists_lift_chain [IsAlgClosed k] (hF : IsFunctionField k F)
    (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    {W : Submodule k (Fin d → k)} (hchain : GoodChain k σ.domain W) {Sg : ℕ}
    (hSg : finrank k ↥(σ.domain * W) ≤ finrank k ↥(σ.domain * σ.domain) + Sg)
    (h2s : e + 1 ≤ 2 * finrank k σ.domain)
    (hd : 3 * e + ((e + 1 - finrank k σ.domain) + 3 * Sg) < d) :
    ∃ τ : (Fin d → k) →ₗ.[k] F, σ ≤ τ ∧ τ.domain = W ∧
      ∃ R, IsLeast {R | 0 ≤ R ∧ FitsOn P G R τ} R ∧
        Divisor.degree R ≤ (((e + 1 - finrank k σ.domain) + 3 * Sg : ℕ) : ℤ) := by
  obtain ⟨n, y, hyW, hspan, hf⟩ := hchain
  obtain ⟨s, hs⟩ : ∃ s, finrank k σ.domain = s := ⟨_, rfl⟩
  rw [hs] at h2s hd ⊢
  have hs1 : 1 ≤ s := by omega
  have hse : s ≤ e + 1 := by
    have hS0 : (⊤ : Submodule k σ.domain) ≠ ⊥ := by
      intro h
      have := congrArg (fun X : Submodule k σ.domain => finrank k X) h
      simp only [finrank_top, finrank_bot] at this
      omega
    have := finrank_le_of_mem_rr hF he hσ ⊤ hS0 0
      (fun x _ => by rw [sub_zero]; exact σ_mem hσ x)
    rw [finrank_top, map_zero] at this
    omega
  -- the flag `U m = S + ⟨y_j : j < m⟩`
  let U : ℕ → Submodule k (Fin d → k) := fun m =>
    σ.domain ⊔ Submodule.span k (y '' {j | (j : ℕ) < m})
  have hU0 : U 0 = σ.domain := by
    show σ.domain ⊔ _ = σ.domain
    have : y '' {j : Fin n | (j : ℕ) < 0} = ∅ := by
      ext x; simp
    rw [this, Submodule.span_empty, sup_bot_eq]
  have hUn : U n = W := by
    show σ.domain ⊔ _ = W
    have : y '' {j : Fin n | (j : ℕ) < n} = Set.range y := by
      have hu : {j : Fin n | (j : ℕ) < n} = Set.univ := Set.eq_univ_of_forall fun j => j.isLt
      rw [hu, Set.image_univ]
    rw [this, hspan]
  have hUmono : ∀ i j, i ≤ j → U i ≤ U j := fun i j hij =>
    sup_le_sup_left (Submodule.span_mono (Set.image_mono (by
      intro x hx
      exact (show (x : ℕ) < j from lt_of_lt_of_le hx hij)))) _
  -- each step of the flag raises `dim S U` by at most `s − 1`
  have hstep : ∀ m, m < n →
      finrank k ↥(σ.domain * U (m + 1)) ≤ finrank k ↥(σ.domain * U m) + (s - 1) := by
    intro m hm
    set i : Fin n := ⟨m, hm⟩ with hi
    obtain ⟨f, hfS, hf0, hfy⟩ := hf i
    rw [show Set.Iio i = {j : Fin n | (j : ℕ) < m} from
      Set.ext fun j => Fin.lt_def] at hfy
    have hUsucc : U (m + 1) ≤ U m ⊔ Submodule.span k {y i} := by
      apply sup_le (le_trans le_sup_left le_sup_left)
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      by_cases hjm : (j : ℕ) < m
      · exact (le_sup_left : U m ≤ U m ⊔ Submodule.span k {y i})
          ((le_sup_right : Submodule.span k (y '' {j | (j : ℕ) < m}) ≤ U m)
            (Submodule.subset_span ⟨j, hjm, rfl⟩))
      · have hj' : (j : ℕ) < m + 1 := hj
        have : j = i := Fin.ext (by show (j : ℕ) = m; omega)
        rw [this]
        exact (le_sup_right : Submodule.span k {y i} ≤ U m ⊔ Submodule.span k {y i})
          (Submodule.mem_span_singleton_self _)
    let φ : σ.domain →ₗ[k] ((Fin d → k) ⧸ (σ.domain * U m)) :=
      ((σ.domain * U m).mkQ ∘ₗ LinearMap.mulRight k (y i)) ∘ₗ σ.domain.subtype
    have hrange : (σ.domain * U (m + 1)).map (σ.domain * U m).mkQ ≤ LinearMap.range φ := by
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.mul_induction_on hw (fun a ha b hb => ?_) (fun x x' hx hx' => ?_)
      · obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp (hUsucc hb)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        refine ⟨c • ⟨a, ha⟩, ?_⟩
        show (σ.domain * U m).mkQ ((↑(c • (⟨a, ha⟩ : σ.domain)) : Fin d → k) * y i) =
          (σ.domain * U m).mkQ (a * (u + c • y i))
        rw [Submodule.coe_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq]
        have e1 : c • a * y i - a * (u + c • y i) = -(a * u) := by
          rw [smul_mul_assoc, mul_add, mul_smul_comm]; abel
        rw [e1]
        exact neg_mem (Submodule.mul_mem_mul ha hu)
      · rw [map_add]; exact add_mem hx hx'
    have hker : LinearMap.ker φ ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨⟨f, hfS⟩, ?_, fun h => hf0 (congrArg Subtype.val h)⟩
      rw [LinearMap.mem_ker]
      show (σ.domain * U m).mkQ (f * y i) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hfy
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := one_le_finrank_of_ne_bot hker
    have h3 := Submodule.finrank_mono hrange
    have h4 := finrank_quot σ.domain (U m) (U (m + 1)) (hUmono m (m + 1) (Nat.le_succ m))
    omega
  -- batching
  let Sig : ℕ → ℕ := fun m => finrank k ↥(σ.domain * U m)
  have hSig0 : Sig 0 = finrank k ↥(σ.domain * σ.domain) := by
    show finrank k ↥(σ.domain * U 0) = _
    rw [hU0]
  have hSign : Sig n = finrank k ↥(σ.domain * W) := by
    show finrank k ↥(σ.domain * U n) = _
    rw [hUn]
  have hmonoS : ∀ i j, i ≤ j → j ≤ n → Sig i ≤ Sig j := fun i j hij _ =>
    Submodule.finrank_mono (mul_le_mul' le_rfl (hUmono i j hij))
  have hSig0n := hmonoS 0 n (Nat.zero_le _) le_rfl
  let Reach : ℕ → ℕ → Prop := fun i b => ∃ ℓ : (Fin d → k) →ₗ.[k] F, σ ≤ ℓ ∧
    ℓ.domain = U i ∧ ∃ R, IsLeast {R | 0 ≤ R ∧ FitsOn P G R ℓ} R ∧ Divisor.degree R ≤ (b : ℤ)
  have hRmono : ∀ i b b', b ≤ b' → Reach i b → Reach i b' := by
    rintro i b b' hbb ⟨ℓ, h1, h2, R, hR, hRd⟩
    exact ⟨ℓ, h1, h2, R, hR, by omega⟩
  have hbatch : ∀ i j b, i ≤ j → j ≤ n → Sig j ≤ Sig i + (s - 1) →
      b + (e + 1 - s) + (Sig j - Sig i) ≤ (e + 1 - s) + 3 * (Sig n - Sig 0) → Reach i b →
      Reach j (b + (e + 1 - s) + (Sig j - Sig i)) := by
    rintro i j b hij hjn hSij hbM ⟨ℓ, hσℓ, hℓdom, R, hR, hRb⟩
    have hRnn := Divisor.degree_nonneg hR.1.1
    have hSij' : Sig i ≤ Sig j := hmonoS i j hij hjn
    have hSjn : Sig j ≤ Sig n := hmonoS j n hjn le_rfl
    have hSi0 : Sig 0 ≤ Sig i := hmonoS 0 i (Nat.zero_le _) (hij.trans hjn)
    have hdomle : ℓ.domain ≤ U j := by rw [hℓdom]; exact hUmono i j hij
    have ht : finrank k ↥(σ.domain * U j) ≤ finrank k ↥(σ.domain * ℓ.domain) +
        (Sig j - Sig i) := by
      rw [hℓdom]
      show Sig j ≤ Sig i + (Sig j - Sig i)
      omega
    obtain ⟨τ, hℓτ, hτdom, R', hR', hR'd⟩ := batch hF hdeg hP hGP he hσ hσℓ hR hdomle ht
      (by omega) (by omega) (by omega)
    exact ⟨τ, le_trans hσℓ hℓτ, hτdom, R', hR', by omega⟩
  have hzero : Reach 0 0 := by
    obtain ⟨R0, hR0⟩ := exists_least_defect hF ⟨0, le_rfl, hσ⟩
    have := degree_le_of_least_zero hR0 hσ
    exact ⟨σ, le_rfl, hU0.symm, R0, hR0, by omega⟩
  obtain ⟨τ, hστ, hτdom, R, hR, hRd⟩ := reach_chain Sig hmonoS hstep hs1 (by omega) rfl Reach
    hRmono hbatch hzero
  exact ⟨τ, hστ, hτdom.trans hUn, R, hR, by omega⟩

/-- **Lemma `enlarge` along a good chain.** As `Enlarge.enlarge`, with `2c + λ < r` replaced by
a good chain from `S` to `W`. -/
theorem enlarge_chain [IsAlgClosed k] (hF : IsFunctionField k F)
    (hdeg : ∀ Q : Place k F, Q.degree = 1) (hP : Function.Injective P) {G : Divisor k F}
    (hGP : ∀ i, G.coeff (P i) = 0) {e : ℕ} (he : Divisor.degree G = e)
    {σ : (Fin d → k) →ₗ.[k] F} (hσ : FitsOn P G 0 σ)
    (hbir : Birational (LinearMap.range σ.toFun))
    {W : Submodule k (Fin d → k)} (hchain : GoodChain k σ.domain W)
    {r c lam Sg : ℕ} (hc : 1 ≤ c) (hS : finrank k σ.domain + c = r + 1)
    (hW : finrank k W = r + 1)
    (hSW : finrank k ↥(σ.domain * W) ≤ 2 * r + 1 + lam)
    (hSg : finrank k ↥(σ.domain * W) ≤ finrank k ↥(σ.domain * σ.domain) + Sg)
    (h2s : e + 1 ≤ 2 * finrank k σ.domain)
    (hd : 3 * e + ((e + 1 - finrank k σ.domain) + 3 * Sg) < d)
    (hgal : ∀ τ : (Fin d → k) →ₗ.[k] F, σ ≤ τ → τ.domain = W → ∀ R : Divisor k F,
      IsLeast {R | 0 ≤ R ∧ FitsOn P G R τ} R →
      Divisor.degree R ≤ (((e + 1 - finrank k σ.domain) + 3 * Sg : ℕ) : ℤ) →
      ∀ i j, R.coeff (P i) = R.coeff (P j))
    (hUS : UniformSections hF) {D : ℕ} (hD : r + c + lam ≤ D)
    (hcase : finrank k ↥(σ.domain * W) + 2 ≤ 2 * finrank k σ.domain + r ∨
      e + ((e + 1 - finrank k σ.domain) + 3 * Sg) ≤ D) :
    ∃ τ : (Fin d → k) →ₗ.[k] F, σ ≤ τ ∧ τ.domain = W ∧
      (∀ t : τ.domain, ∀ i,
        (P i).valuation (τ t - algebraMap k F ((t : Fin d → k) i)) < 1) ∧
      ∃ G' : Divisor k F, LinearMap.range τ.toFun ≤ riemannRochSpace G' ∧
        Divisor.degree G' ≤ D := by
  obtain ⟨τ, hστ, hτW, R, hR, hRd⟩ :=
    exists_lift_chain hF hdeg hP hGP he hσ hchain hSg h2s hd
  have hRP := coeff_marks_eq_zero hdeg hP hR.1.1 (by omega) (hgal τ hστ hτW R hR hRd)
  have hτfit := hR.1.2
  refine ⟨τ, hστ, hτW, fun t i => ?_, ?_⟩
  · refine ((hτfit t).2 i).trans_lt ?_
    rw [hRP i, ← exp_zero, exp_lt_exp]; norm_num
  -- the two systems on the curve
  set U := LinearMap.range σ.toFun with hU
  set V := LinearMap.range τ.toFun with hV
  have hUV : U ≤ V := by
    rintro x ⟨u, rfl⟩
    exact ⟨⟨u, hστ.1 u.2⟩, (hστ.2 rfl).symm⟩
  have hVle : V ≤ riemannRochSpace (G + R) := by
    rintro x ⟨t, rfl⟩
    exact (hτfit t).1
  have hU0 : U ≠ ⊥ := by
    obtain ⟨u0, hu0, hu00, -⟩ := hbir
    intro h; rw [h] at hu0; exact hu00 ((Submodule.mem_bot k).mp hu0)
  have hV0 : V ≠ ⊥ := fun h => hU0 (eq_bot_iff.mpr (h ▸ hUV))
  obtain ⟨G', hG'⟩ := exists_least_pole hF hV0 hVle
  refine ⟨G', hG'.1, ?_⟩
  obtain ⟨f, hfV, hf0, Q, hQd, hQ, hD, hQG, hUa, hVb⟩ := hUS U V G' hUV hbir hG'
  have hmix := mix hF hQ hQd hUV hG'.1 hQG hfV hf0 hD hUa hVb
  -- dimensions
  have hRP0 : ∀ i, (0 : Divisor k F).coeff (P i) = 0 := fun i => WeilDivisor.coeff_zero _
  have hUdim : finrank k U = finrank k σ.domain :=
    LinearMap.finrank_range_of_inj (injective_of_fits hRP0 hσ)
  haveI : FiniteDimensional k τ.domain := by rw [hτW]; infer_instance
  have hVdim : finrank k V = r + 1 := by
    rw [LinearMap.finrank_range_of_inj (injective_of_fits hRP hτfit), hτW, hW]
  have hprod := finrank_range_mul_le hF hdeg hP hR.1.1 hGP hRP hσ hτfit (by rw [he]; omega)
  have hdomW : finrank k ↥(σ.domain * τ.domain) = finrank k ↥(σ.domain * W) := by rw [hτW]
  rw [hdomW] at hprod
  have hG'nn : 0 ≤ Divisor.degree G' := by
    by_contra hneg
    push Not at hneg
    have : V ≤ riemannRochSpace G' := hG'.1
    rw [Enlarge.riemannRochSpace_eq_bot_of_degree_neg hF hneg] at this
    exact hV0 (eq_bot_iff.mpr this)
  have hmin : min (finrank k U) (finrank k V - 1) = finrank k U := by
    rw [hUdim, hVdim]; apply min_eq_left; omega
  rw [hmin, hUdim, hVdim] at hmix
  have hs1 : 1 ≤ finrank k ↥σ.domain := by omega
  have hab : finrank k ↥σ.domain - 1 + (r + 1 - 2) + 1 = finrank k ↥σ.domain + r - 1 := by
    omega
  rw [hab] at hmix
  have hmix' := hmix.trans (hprod.trans hSW)
  rcases le_total (Divisor.degree G').toNat (finrank k ↥σ.domain + r - 1) with h | h
  · rw [min_eq_left h] at hmix'
    have := Int.toNat_of_nonneg hG'nn
    omega
  · have hmix2 := hmix.trans hprod
    rw [min_eq_right h] at hmix2
    rcases hcase with hc1 | hc2
    · omega
    · have hle := Divisor.degree_le_of_le (hG'.2 hVle)
      rw [map_add, he] at hle
      omega

end Castelnuovo.Inverse
