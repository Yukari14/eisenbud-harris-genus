import Mathlib

/-!
# Lemma `pc:second`, part 1: the second restriction (commuting lifts)

Source: `linear_ranges.tex`, Section 2, proof of Lemma `pc:second`, from "For `1, x ∈ B ≤ S`
consider the following space of relations" to "At termination `S' = B` and `H = H(S')`
satisfy ...".

Abstract setting. `M` is a `k`-vector space with an endomorphism `z`; `A : S → End M` is a
`k`-linear family of operators commuting with `z`, with `A 1 = id`, `A x = z`, sending `P` into
`P + zP`. `R₁ ≤ P + zP`. The relation space is
`H(B) = R₁ + zR₁ + Σ_{s ∈ B} A_s R₁ + Σ_{s,t ∈ B} [A_s, A_t] P`.

Result: there is `S' ≤ S` containing `1, x` with `A_s H(S') ⊆ H(S') + z H(S')` for `s ∈ S'` and
`codim_S S' + dim H(S') ≤ dim H(S)`. The proof is the paper's: a functional `λ` vanishing on
`H + zH`, the pairing `C(t)(w) = λ(A_t w)`, and the Jacobi identity; it works in every
characteristic.
-/

namespace Castelnuovo

open Module Submodule

section Bilin

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Left and right kernels of a bilinear form have equal codimension. -/
theorem finrank_ker_add_eq_flip (β : V →ₗ[k] W →ₗ[k] k) :
    finrank k (LinearMap.ker β) + finrank k W =
      finrank k (LinearMap.ker β.flip) + finrank k V := by
  have hflip : β.flip = β.dualMap ∘ₗ (Module.evalEquiv k W).toLinearMap := by ext; rfl
  have hrange : finrank k (LinearMap.range β.flip) = finrank k (LinearMap.range β) := by
    rw [hflip, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have h2 := LinearMap.finrank_range_add_finrank_ker β
  have h3 := LinearMap.finrank_range_add_finrank_ker β.flip
  omega

end Bilin

section Restrict

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
  {S : Type*} [AddCommGroup S] [Module k S] [FiniteDimensional k S]
  (z : Module.End k M) (A : S →ₗ[k] Module.End k M) (P R1 : Submodule k M)

/-- The relation space `H(B)`. -/
def relSpace (B : Submodule k S) : Submodule k M :=
  R1 ⊔ R1.map z ⊔ span k {m | ∃ s ∈ B, ∃ r ∈ R1, m = A s r} ⊔
    span k {m | ∃ s ∈ B, ∃ t ∈ B, ∃ p ∈ P, m = A s (A t p) - A t (A s p)}

theorem relSpace_mono {B B' : Submodule k S} (h : B ≤ B') :
    relSpace z A P R1 B ≤ relSpace z A P R1 B' := by
  unfold relSpace
  refine sup_le_sup (sup_le_sup le_rfl (span_mono ?_)) (span_mono ?_)
  · rintro m ⟨s, hs, r, hr, rfl⟩; exact ⟨s, h hs, r, hr, rfl⟩
  · rintro m ⟨s, hs, t, ht, p, hp, rfl⟩; exact ⟨s, h hs, t, h ht, p, hp, rfl⟩

/-- The closure property reached at termination. -/
def RelClosed (B : Submodule k S) : Prop :=
  ∀ s ∈ B, ∀ h ∈ relSpace z A P R1 B,
    A s h ∈ relSpace z A P R1 B ⊔ (relSpace z A P R1 B).map z

variable {z A P R1}

theorem R1_le_relSpace (B : Submodule k S) : R1 ≤ relSpace z A P R1 B :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

theorem z_mem_relSpace (B : Submodule k S) {r : M} (hr : r ∈ R1) :
    z r ∈ relSpace z A P R1 B :=
  (le_sup_right.trans (le_sup_left.trans le_sup_left) : R1.map z ≤ _) (mem_map_of_mem hr)

theorem A_mem_relSpace {B : Submodule k S} {s : S} (hs : s ∈ B) {r : M} (hr : r ∈ R1) :
    A s r ∈ relSpace z A P R1 B :=
  (le_sup_right.trans le_sup_left :
    span k {m | ∃ s ∈ B, ∃ r ∈ R1, m = A s r} ≤ relSpace z A P R1 B)
    (subset_span ⟨s, hs, r, hr, rfl⟩)

theorem comm_mem_relSpace {B : Submodule k S} {s t : S} (hs : s ∈ B) (ht : t ∈ B) {p : M}
    (hp : p ∈ P) : A s (A t p) - A t (A s p) ∈ relSpace z A P R1 B :=
  (le_sup_right : span k {m | ∃ s ∈ B, ∃ t ∈ B, ∃ p ∈ P, m = A s (A t p) - A t (A s p)} ≤
    relSpace z A P R1 B) (subset_span ⟨s, hs, t, ht, p, hp, rfl⟩)

/-- A commutator of operators from `B` maps `P + zP` into `H(B) + z H(B)`. -/
theorem comm_mem_sup (hz : ∀ s m, A s (z m) = z (A s m)) {B : Submodule k S} {s t : S}
    (hs : s ∈ B) (ht : t ∈ B) {m : M} (hm : m ∈ P ⊔ P.map z) :
    A s (A t m) - A t (A s m) ∈ relSpace z A P R1 B ⊔ (relSpace z A P R1 B).map z := by
  obtain ⟨p, hp, q, ⟨p', hp', rfl⟩, rfl⟩ := mem_sup.1 hm
  have e : A s (A t (p + z p')) - A t (A s (p + z p')) =
      (A s (A t p) - A t (A s p)) + z (A s (A t p') - A t (A s p')) := by
    simp only [map_add, map_sub, hz]; abel
  rw [e]
  exact add_mem (mem_sup_left (comm_mem_relSpace hs ht hp))
    (mem_sup_right (mem_map_of_mem (comm_mem_relSpace hs ht hp')))

variable (z A P R1)

/-- The second restriction, by strong induction on `dim B`. -/
theorem restrict_aux (hz : ∀ s m, A s (z m) = z (A s m)) (one x : S)
    (hone : ∀ m, A one m = m) (hx : ∀ m, A x m = z m)
    (hAP : ∀ s, ∀ p ∈ P, A s p ∈ P ⊔ P.map z) (hR1 : R1 ≤ P ⊔ P.map z)
    [FiniteDimensional k (relSpace z A P R1 ⊤)] :
    ∀ n : ℕ, ∀ B : Submodule k S, finrank k B = n → one ∈ B → x ∈ B →
      ∃ S' ≤ B, one ∈ S' ∧ x ∈ S' ∧ RelClosed z A P R1 S' ∧
        finrank k B + finrank k (relSpace z A P R1 S') ≤
          finrank k S' + finrank k (relSpace z A P R1 B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hBn h1 hxB
  have hFD : ∀ B' : Submodule k S, FiniteDimensional k (relSpace z A P R1 B') := fun B' =>
    Submodule.finiteDimensional_of_le (relSpace_mono z A P R1 le_top)
  by_cases hc : RelClosed z A P R1 B
  · exact ⟨B, le_rfl, h1, hxB, hc, le_rfl⟩
  simp only [RelClosed, not_forall] at hc
  obtain ⟨s, hs, h, hh, hnot⟩ := hc
  set H := relSpace z A P R1 B with hH
  obtain ⟨φ, hφv, hφker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφ : ∀ m ∈ H ⊔ H.map z, φ m = 0 := by
    intro m hm
    have : φ m ∈ (H ⊔ H.map z).map φ := ⟨m, hm, rfl⟩
    rw [hφker] at this
    exact (mem_bot k).1 this
  have hφH : ∀ m ∈ H, φ m = 0 := fun m hm => hφ m (mem_sup_left hm)
  have hφzH : ∀ m ∈ H, φ (z m) = 0 := fun m hm => hφ _ (mem_sup_right (mem_map_of_mem hm))
  -- the restricted space `B₁`
  let B1 : Submodule k S :=
    { carrier := {t | t ∈ B ∧ ∀ w ∈ H, φ (A t w) = 0}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨add_mem ha hb, fun w hw => ?_⟩
        simp only [map_add, LinearMap.add_apply, ha' w hw, hb' w hw, add_zero]
      zero_mem' := ⟨zero_mem _, fun w _ => by simp⟩
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        refine ⟨smul_mem _ c ha, fun w hw => ?_⟩
        simp only [map_smul, LinearMap.smul_apply, ha' w hw, smul_zero] }
  have hB1B : B1 ≤ B := fun t ht => ht.1
  have h1B1 : one ∈ B1 := ⟨h1, fun w hw => by rw [hone]; exact hφH w hw⟩
  have hxB1 : x ∈ B1 := ⟨hxB, fun w hw => by rw [hx]; exact hφzH w hw⟩
  have hsB1 : s ∉ B1 := fun hs1 => hφv (hs1.2 h hh)
  have hlt : B1 < B := lt_of_le_of_ne hB1B (fun he => hsB1 (he ▸ hs))
  have hdim : finrank k B1 < n := hBn ▸ Submodule.finrank_lt_finrank_of_lt hlt
  -- the subspace `K` of `H` killed by all `C(t)`
  let K : Submodule k M :=
    { carrier := {w | w ∈ H ∧ ∀ t ∈ B, φ (A t w) = 0}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨add_mem ha hb, fun t ht => ?_⟩
        simp only [map_add, ha' t ht, hb' t ht, add_zero]
      zero_mem' := ⟨zero_mem _, fun t _ => by simp⟩
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        refine ⟨smul_mem _ c ha, fun t ht => ?_⟩
        simp only [map_smul, ha' t ht, smul_zero] }
  have hKH : K ≤ H := fun w hw => hw.1
  have : FiniteDimensional k H := hFD B
  have : FiniteDimensional k K := Submodule.finiteDimensional_of_le hKH
  -- the main claim: `H(B₁) ≤ K`
  have hcomm : ∀ a b : S, a ∈ B → b ∈ B → ∀ m ∈ P ⊔ P.map z,
      φ (A a (A b m) - A b (A a m)) = 0 :=
    fun a b ha hb m hm => hφ _ (comm_mem_sup hz ha hb hm)
  have hclaim : relSpace z A P R1 B1 ≤ K := by
    refine sup_le (sup_le (sup_le ?_ ?_) (span_le.2 ?_)) (span_le.2 ?_)
    · intro r hr
      exact ⟨R1_le_relSpace B hr, fun t ht => hφH _ (A_mem_relSpace ht hr)⟩
    · rintro m ⟨r, hr, rfl⟩
      refine ⟨z_mem_relSpace B hr, fun t ht => ?_⟩
      rw [hz]; exact hφzH _ (A_mem_relSpace ht hr)
    · rintro m ⟨a, ha, r, hr, rfl⟩
      refine ⟨A_mem_relSpace (hB1B ha) hr, fun t ht => ?_⟩
      have e : A t (A a r) = A a (A t r) - (A a (A t r) - A t (A a r)) := by abel
      rw [e, map_sub, ha.2 _ (A_mem_relSpace ht hr), hcomm a t (hB1B ha) ht r (hR1 hr),
        sub_zero]
    · rintro m ⟨a, ha, b, hb, p, hp, rfl⟩
      refine ⟨comm_mem_relSpace (hB1B ha) (hB1B hb) hp, fun t ht => ?_⟩
      -- Jacobi identity, applied to `p`
      have e : A t (A a (A b p) - A b (A a p)) =
          -(A a (A b (A t p) - A t (A b p))) + (A b (A t (A a p)) - A t (A b (A a p))) -
            A b (A t (A a p) - A a (A t p)) + (A t (A a (A b p)) - A a (A t (A b p))) +
            (A a (A b (A t p)) - A b (A a (A t p))) := by
        simp only [map_sub]; abel
      have key : φ (A t (A a (A b p) - A b (A a p))) =
          -φ (A a (A b (A t p) - A t (A b p))) + φ (A b (A t (A a p)) - A t (A b (A a p))) -
            φ (A b (A t (A a p) - A a (A t p))) + φ (A t (A a (A b p)) - A a (A t (A b p))) +
            φ (A a (A b (A t p)) - A b (A a (A t p))) := by
        rw [e, map_add, map_add, map_sub, map_add, map_neg]
      rw [key, ha.2 _ (comm_mem_relSpace (hB1B hb) ht hp),
        hb.2 _ (comm_mem_relSpace ht (hB1B ha) hp),
        hcomm b t (hB1B hb) ht _ (hAP a p hp), hcomm t a ht (hB1B ha) _ (hAP b p hp),
        hcomm a b (hB1B ha) (hB1B hb) _ (hAP t p hp)]
      simp
  -- rank count via the pairing `B × H → k`
  have hrank : finrank k B1 + finrank k H = finrank k K + finrank k B := by
    let β : B →ₗ[k] H →ₗ[k] k :=
      LinearMap.mk₂ k (fun t w => φ (A (t : S) (w : M)))
        (fun a b w => by simp [map_add])
        (fun c a w => by simp [map_smul])
        (fun t a b => by simp [map_add])
        (fun c t w => by simp [map_smul])
    have h := finrank_ker_add_eq_flip β
    have hB1 : (LinearMap.ker β).map B.subtype = B1 := by
      ext t
      simp only [mem_map, LinearMap.mem_ker, subtype_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u.2, fun w hw => ?_⟩
        have := LinearMap.congr_fun hu ⟨w, hw⟩
        simpa [β] using this
      · rintro ⟨htB, ht0⟩
        refine ⟨⟨t, htB⟩, ?_, rfl⟩
        ext w
        simpa [β] using ht0 w w.2
    have hK : (LinearMap.ker β.flip).map H.subtype = K := by
      ext w
      simp only [mem_map, LinearMap.mem_ker, subtype_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u.2, fun t ht => ?_⟩
        have := LinearMap.congr_fun hu ⟨t, ht⟩
        simpa [β] using this
      · rintro ⟨hwH, hw0⟩
        refine ⟨⟨w, hwH⟩, ?_, rfl⟩
        ext t
        simpa [β] using hw0 t t.2
    have e1 : finrank k B1 = finrank k (LinearMap.ker β) := by
      rw [← hB1, Submodule.finrank_map_subtype_eq]
    have e2 : finrank k K = finrank k (LinearMap.ker β.flip) := by
      rw [← hK, Submodule.finrank_map_subtype_eq]
    omega
  have hK1 : finrank k (relSpace z A P R1 B1) ≤ finrank k K :=
    Submodule.finrank_mono hclaim
  obtain ⟨S', hS'B1, h1', hx', hcl, hS'⟩ := ih _ hdim B1 rfl h1B1 hxB1
  exact ⟨S', hS'B1.trans hB1B, h1', hx', hcl, by omega⟩

/-- **The second restriction of Lemma `pc:second`.** -/
theorem pc_restrict (hz : ∀ s m, A s (z m) = z (A s m)) (one x : S)
    (hone : ∀ m, A one m = m) (hx : ∀ m, A x m = z m)
    (hAP : ∀ s, ∀ p ∈ P, A s p ∈ P ⊔ P.map z) (hR1 : R1 ≤ P ⊔ P.map z)
    [FiniteDimensional k (relSpace z A P R1 ⊤)] :
    ∃ S' : Submodule k S, one ∈ S' ∧ x ∈ S' ∧ RelClosed z A P R1 S' ∧
      finrank k S + finrank k (relSpace z A P R1 S') ≤
        finrank k S' + finrank k (relSpace z A P R1 ⊤) := by
  obtain ⟨S', -, h1, hx', hcl, h⟩ := restrict_aux z A P R1 hz one x hone hx hAP hR1 _ ⊤ rfl
    trivial trivial
  rw [finrank_top] at h
  exact ⟨S', h1, hx', hcl, h⟩

end Restrict

end Castelnuovo
