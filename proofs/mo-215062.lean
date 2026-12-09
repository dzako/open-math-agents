import OMAStatements.S_mo_215062
import Mathlib

/-!
# Generalized coupon collector inclusion-exclusion count (MathOverflow 215062)

We prove the counting identity for `k` draws of `N`-element coupon subsets from `Fin T ⊕ Fin S`
covering all `T` numbered coupons (`Sum.inl j`). Representing the emptiness of the missed numbered
coupon set `miss x` via the alternating powerset sum `∑ I ∈ (miss x).powerset, (-1) ^ I.card`,
swapping sums, identifying `{x ∈ U | I ⊆ miss x}` with `k`-tuples of `N`-subsets of the remaining
`T - I.card + S` coupons via `Fintype.piFinset`, and grouping `I` by `I.card` yields the formula.
-/

namespace OMA.P215062

private lemma powerset_alt_sum {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ I ∈ s.powerset, (-1 : ℤ) ^ I.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · simp only [Finset.insert_ne_empty, ↓reduceIte] at *
        have hstep : ∀ I ∈ s.powerset, (-1 : ℤ) ^ (insert a I).card = -((-1 : ℤ) ^ I.card) := by
          intro I hI
          have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
          rw [Finset.card_insert_of_notMem haI, pow_succ]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib, add_neg_cancel]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        ext z
        by_cases hz : z = a
        · subst hz; exact iff_of_false hax hay
        · have hz_mem := Finset.ext_iff.mp hxy z
          simpa [Finset.mem_insert, hz] using hz_mem
    · rw [Finset.disjoint_left]
      intro I hI1 hI2
      rw [Finset.mem_image] at hI2
      obtain ⟨J, _, rfl⟩ := hI2
      exact ha (Finset.mem_powerset.mp hI1 (Finset.mem_insert_self a J))

end OMA.P215062

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  intro T S N k
  let U : Finset (Fin k → Finset (Fin T ⊕ Fin S)) :=
    Finset.univ.filter (fun x => ∀ t, (x t).card = N)
  let miss : (Fin k → Finset (Fin T ⊕ Fin S)) → Finset (Fin T) :=
    fun x => Finset.univ.filter (fun j => ∀ t, Sum.inl j ∉ x t)
  have hgood : ∀ x, OMA.S_mo_215062.Good T S N k x ↔ x ∈ U ∧ miss x = ∅ := by
    intro x
    simp only [OMA.S_mo_215062.Good, U, miss, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.eq_empty_iff_forall_notMem]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      obtain ⟨t, ht⟩ := h2 j
      exact hj t ht
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j => ?_⟩
      have hnot := h2 j
      push Not at hnot
      exact hnot
  have hcard : Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // OMA.S_mo_215062.Good T S N k x} =
      (U.filter (fun x => miss x = ∅)).card := by
    let eqv : {x : Fin k → Finset (Fin T ⊕ Fin S) // OMA.S_mo_215062.Good T S N k x} ≃
        ↥(U.filter (fun x => miss x = ∅)) :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ((hgood x).mp hx)⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (hgood x).mpr (Finset.mem_filter.mp hx)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsum1 : (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // OMA.S_mo_215062.Good T S N k x} : ℤ) =
      ∑ x ∈ U, ∑ I ∈ (miss x).powerset, (-1 : ℤ) ^ I.card := by
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [OMA.P215062.powerset_alt_sum]
    split_ifs <;> simp
  have hsum2 : (∑ x ∈ U, ∑ I ∈ (miss x).powerset, (-1 : ℤ) ^ I.card) =
      ∑ I : Finset (Fin T), (-1 : ℤ) ^ I.card * ((U.filter (fun x => I ⊆ miss x)).card : ℤ) := by
    calc (∑ x ∈ U, ∑ I ∈ (miss x).powerset, (-1 : ℤ) ^ I.card)
        = ∑ x ∈ U, ∑ I : Finset (Fin T), if I ⊆ miss x then (-1 : ℤ) ^ I.card else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext I
          simp [Finset.mem_powerset]
      _ = ∑ I : Finset (Fin T), ∑ x ∈ U, if I ⊆ miss x then (-1 : ℤ) ^ I.card else 0 :=
          Finset.sum_comm
      _ = ∑ I : Finset (Fin T), (-1 : ℤ) ^ I.card * ((U.filter (fun x => I ⊆ miss x)).card : ℤ) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfiber : ∀ I : Finset (Fin T),
      (U.filter (fun x => I ⊆ miss x)).card = ((T - I.card + S).choose N) ^ k := by
    intro I
    let allowed : Finset (Fin T ⊕ Fin S) := Finset.univ \ I.image Sum.inl
    have hallow_card : allowed.card = T - I.card + S := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, Finset.card_image_of_injective _ Sum.inl_injective]
      have hIle : I.card ≤ T := by
        simpa [Fintype.card_fin] using Finset.card_le_univ I
      omega
    have heq : U.filter (fun x => I ⊆ miss x) =
        Fintype.piFinset (fun _ : Fin k => allowed.powersetCard N) := by
      ext x
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_iff, allowed, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hcard_x, hI_sub⟩ t
        refine ⟨fun a ha => ?_, hcard_x t⟩
        rintro ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp (hI_sub hj)).2 t ha
      · intro hx
        refine ⟨fun t => (hx t).2, fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun t ha => ?_⟩⟩
        exact (hx t).1 ha ⟨j, hj, rfl⟩
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
      Finset.card_powersetCard, hallow_card]
  have hsum3 : (∑ I : Finset (Fin T), (-1 : ℤ) ^ I.card *
        ((U.filter (fun x => I ⊆ miss x)).card : ℤ)) =
      ∑ i ∈ Finset.range (T + 1),
        (-1 : ℤ) ^ i * (T.choose i : ℤ) * ((T - i + S).choose N : ℤ) ^ k := by
    have hrewrite : (∑ I : Finset (Fin T), (-1 : ℤ) ^ I.card *
          ((U.filter (fun x => I ⊆ miss x)).card : ℤ)) =
        ∑ I : Finset (Fin T), (-1 : ℤ) ^ I.card * ((T - I.card + S).choose N : ℤ) ^ k := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hfiber I, Nat.cast_pow]
    rw [hrewrite]
    have hmaps : ∀ I ∈ (Finset.univ : Finset (Finset (Fin T))),
        I.card ∈ Finset.range (T + 1) := by
      intro I _
      rw [Finset.mem_range]
      have hIle : I.card ≤ T := by
        simpa [Fintype.card_fin] using Finset.card_le_univ I
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin T) => I.card = i),
          (-1 : ℤ) ^ I.card * ((T - I.card + S).choose N : ℤ) ^ k =
        ∑ _ ∈ Finset.univ.filter (fun I : Finset (Fin T) => I.card = i),
          (-1 : ℤ) ^ i * ((T - i + S).choose N : ℤ) ^ k := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIi : I.card = i := (Finset.mem_filter.mp hI).2
      rw [hIi]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun I : Finset (Fin T) => I.card = i)).card = T.choose i := by
      have hset : Finset.univ.filter (fun I : Finset (Fin T) => I.card = i) =
          (Finset.univ : Finset (Fin T)).powersetCard i := by
        ext I
        simp [Finset.mem_powersetCard]
      rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hfilt]
    ring
  exact hsum1.trans (hsum2.trans hsum3)
