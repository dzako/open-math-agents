import OMAStatements.S_erdos_187

-- Erdos Problem 187: Monochromatic arithmetic progressions by common difference
-- Upstream: formal-conjectures statements/erdos-187.lean:0 (declaration OMA.S_erdos_187.main)
-- Credit: @kent234535
-- Self-contained proof of both Beck's upper bound (Asymmetric LLL + Tychonoff compactness)
-- and van der Waerden's lower bound (polychromatic fan induction + disjoint scaled intervals).

namespace Erdos187Proof

open OMA.S_erdos_187 Filter

/-! ### Part 1: Beck's Upper Bound via Finite Asymmetric LLL and Compactness -/

section BeckUpper

private noncomputable def uProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

private lemma uProb_eq {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uProb
  congr 2
  apply congrArg Finset.card
  ext ω
  simp

private lemma uProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ uProb P := by
  classical
  rw [uProb_eq]; positivity

private lemma uProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) :
    uProb P ≤ uProb Q := by
  classical
  rw [uProb_eq, uProb_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω

private lemma uProb_split {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    uProb Q = uProb (fun ω => P ω ∧ Q ω) + uProb (fun ω => ¬ P ω ∧ Q ω) := by
  classical
  rw [uProb_eq, uProb_eq, uProb_eq, ← add_div]
  congr 1
  have hdisj : Disjoint (Finset.univ.filter (fun ω => P ω ∧ Q ω))
      (Finset.univ.filter (fun ω => ¬ P ω ∧ Q ω)) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  have hunion : Finset.univ.filter Q =
      (Finset.univ.filter (fun ω => P ω ∧ Q ω)) ∪
      (Finset.univ.filter (fun ω => ¬ P ω ∧ Q ω)) := by
    ext ω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

private lemma prod_le_prod_of_subset_unit {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℝ} (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (hst hi)
  have hdiff_le : ∏ i ∈ t \ s, f i ≤ 1 := by
    calc ∏ i ∈ t \ s, f i ≤ ∏ _i ∈ t \ s, (1 : ℝ) :=
          Finset.prod_le_prod (fun i hi => hf0 i (Finset.mem_sdiff.mp hi).1)
            (fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1)
      _ = 1 := Finset.prod_const_one
  nlinarith

/-- Finite Asymmetric Lovasz Local Lemma (pure `Finset` counting, zero measure theory). -/
private theorem finite_asymmetric_lll
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
    (E : I → Ω → Prop)
    (adj : I → Finset I) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hindep : ∀ (i : I) (S : Finset I), i ∉ S → Disjoint S (adj i) →
      uProb (fun ω => E i ω ∧ ∀ j ∈ S, ¬ E j ω) =
        uProb (E i) * uProb (fun ω => ∀ j ∈ S, ¬ E j ω))
    (hlll : ∀ i, uProb (E i) ≤ x i * ∏ j ∈ adj i, (1 - x j)) :
    ∃ ω : Ω, ∀ i : I, ¬ E i ω := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmain : ∀ n : ℕ, ∀ S : Finset I, S.card = n →
      0 < uProb (fun ω => ∀ j ∈ S, ¬ E j ω) ∧
      ∀ i : I, i ∉ S →
        uProb (fun ω => E i ω ∧ ∀ j ∈ S, ¬ E j ω) ≤
          x i * uProb (fun ω => ∀ j ∈ S, ¬ E j ω) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      have hpos_S : 0 < uProb (fun ω => ∀ j ∈ S, ¬ E j ω) := by
        by_cases hSe : S = ∅
        · subst hSe
          rw [uProb_eq]
          have hfilt : Finset.univ.filter (fun ω : Ω => ∀ j ∈ (∅ : Finset I), ¬ E j ω) =
              (Finset.univ : Finset Ω) := by ext ω; simp
          rw [hfilt, Finset.card_univ, div_self (ne_of_gt hcard_pos)]
          exact zero_lt_one
        · obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          let S' := S.erase a
          have hS'card : S'.card < n := by
            rw [← hScard]; exact Finset.card_erase_lt_of_mem haS
          have ⟨hpos', hbound'⟩ := ih S'.card hS'card S' rfl
          have ha_not : a ∉ S' := Finset.notMem_erase a S
          have hba := hbound' a ha_not
          have heq_avoid : (fun ω : Ω => ¬ E a ω ∧ ∀ j ∈ S', ¬ E j ω) =
              (fun ω : Ω => ∀ j ∈ S, ¬ E j ω) := by
            ext ω; simp only [S', Finset.mem_erase]
            constructor
            · rintro ⟨hna, hrest⟩ j hj
              by_cases hja : j = a
              · subst hja; exact hna
              · exact hrest j ⟨hja, hj⟩
            · intro hall
              exact ⟨hall a haS, fun j hj => hall j hj.2⟩
          have hsp := uProb_split (E a) (fun ω => ∀ j ∈ S', ¬ E j ω)
          have hsp' : uProb (fun ω => ∀ j ∈ S', ¬ E j ω) =
              uProb (fun ω => E a ω ∧ ∀ j ∈ S', ¬ E j ω) +
              uProb (fun ω => ∀ j ∈ S, ¬ E j ω) := by
            simpa only [heq_avoid] using hsp
          have h1mx : 0 < 1 - x a := by linarith [hx1 a]
          nlinarith
      refine ⟨hpos_S, fun i hiS => ?_⟩
      let S₁ := S ∩ adj i
      let S₂ := S \ adj i
      have hS12_union : S₁ ∪ S₂ = S := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hS12_disj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [S₁, S₂, Finset.mem_inter, Finset.mem_sdiff] at h1 h2
        exact h2.2 h1.2
      have hS2_sub : S₂ ⊆ S := Finset.sdiff_subset
      have hiS2 : i ∉ S₂ := fun h => hiS (hS2_sub h)
      have hS2_disj_adj : Disjoint S₂ (adj i) := Finset.sdiff_disjoint
      -- Numerator bound via independence from S₂
      have hnum : uProb (fun ω => E i ω ∧ ∀ j ∈ S, ¬ E j ω) ≤
          uProb (E i) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω) := by
        calc uProb (fun ω => E i ω ∧ ∀ j ∈ S, ¬ E j ω)
            ≤ uProb (fun ω => E i ω ∧ ∀ j ∈ S₂, ¬ E j ω) :=
              uProb_mono fun ω ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (hS2_sub hj)⟩
          _ = uProb (E i) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω) :=
              hindep i S₂ hiS2 hS2_disj_adj
      -- Denominator lower bound via telescoping over S₁
      have hden_T : ∀ T : Finset I, T ⊆ S₁ →
          (∏ j ∈ T, (1 - x j)) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω) ≤
            uProb (fun ω => ∀ j ∈ T ∪ S₂, ¬ E j ω) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _; simp
        | @insert a T haT ihT =>
          intro hTsub
          have haS1 : a ∈ S₁ := hTsub (Finset.mem_insert_self a T)
          have hTsub' : T ⊆ S₁ := fun j hj => hTsub (Finset.mem_insert_of_mem hj)
          have ha_not_S2 : a ∉ S₂ := Finset.disjoint_left.mp hS12_disj haS1
          have ha_not_TS2 : a ∉ T ∪ S₂ := by
            simp only [Finset.mem_union, not_or]; exact ⟨haT, ha_not_S2⟩
          have hTS2_sub : T ∪ S₂ ⊆ S := by
            rw [← hS12_union]; exact Finset.union_subset_union_left hTsub'
          have hTS2_card : (T ∪ S₂).card < n := by
            rw [← hScard]
            exact Finset.card_lt_card ⟨hTS2_sub, fun h => ha_not_TS2 (h (Finset.mem_inter.mp haS1).1)⟩
          have ⟨_, hba⟩ := ih (T ∪ S₂).card hTS2_card (T ∪ S₂) rfl
          have hbound_a := hba a ha_not_TS2
          have heq_ins : (fun ω : Ω => ¬ E a ω ∧ ∀ j ∈ T ∪ S₂, ¬ E j ω) =
              (fun ω : Ω => ∀ j ∈ insert a T ∪ S₂, ¬ E j ω) := by
            ext ω; simp only [Finset.insert_union, Finset.mem_insert]
            constructor
            · rintro ⟨hna, hrest⟩ j (rfl | hj)
              · exact hna
              · exact hrest j hj
            · intro hall; exact ⟨hall a (Or.inl rfl), fun j hj => hall j (Or.inr hj)⟩
          have hsp := uProb_split (E a) (fun ω => ∀ j ∈ T ∪ S₂, ¬ E j ω)
          have hsp' : uProb (fun ω => ∀ j ∈ T ∪ S₂, ¬ E j ω) =
              uProb (fun ω => E a ω ∧ ∀ j ∈ T ∪ S₂, ¬ E j ω) +
              uProb (fun ω => ∀ j ∈ insert a T ∪ S₂, ¬ E j ω) := by
            simpa only [heq_ins] using hsp
          have hstep : (1 - x a) * uProb (fun ω => ∀ j ∈ T ∪ S₂, ¬ E j ω) ≤
              uProb (fun ω => ∀ j ∈ insert a T ∪ S₂, ¬ E j ω) := by linarith
          have h1mx_nn : 0 ≤ 1 - x a := by linarith [hx1 a]
          calc (∏ j ∈ insert a T, (1 - x j)) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω)
              = (1 - x a) * ((∏ j ∈ T, (1 - x j)) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω)) := by
                rw [Finset.prod_insert haT]; ring
            _ ≤ (1 - x a) * uProb (fun ω => ∀ j ∈ T ∪ S₂, ¬ E j ω) :=
                mul_le_mul_of_nonneg_left (ihT hTsub') h1mx_nn
            _ ≤ uProb (fun ω => ∀ j ∈ insert a T ∪ S₂, ¬ E j ω) := hstep
      have hden_S1 := hden_T S₁ (Finset.Subset.refl _)
      rw [hS12_union] at hden_S1
      have hprod_le : ∏ j ∈ adj i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
        prod_le_prod_of_subset_unit Finset.inter_subset_right
          (fun j _ => by linarith [hx1 j]) (fun j _ => by linarith [hx0 j])
      have hden : (∏ j ∈ adj i, (1 - x j)) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω) ≤
          uProb (fun ω => ∀ j ∈ S, ¬ E j ω) :=
        le_trans (mul_le_mul_of_nonneg_right hprod_le (uProb_nonneg _)) hden_S1
      calc uProb (fun ω => E i ω ∧ ∀ j ∈ S, ¬ E j ω)
          ≤ uProb (E i) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω) := hnum
        _ ≤ (x i * ∏ j ∈ adj i, (1 - x j)) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω) :=
            mul_le_mul_of_nonneg_right (hlll i) (uProb_nonneg _)
        _ = x i * ((∏ j ∈ adj i, (1 - x j)) * uProb (fun ω => ∀ j ∈ S₂, ¬ E j ω)) := by ring
        _ ≤ x i * uProb (fun ω => ∀ j ∈ S, ¬ E j ω) :=
            mul_le_mul_of_nonneg_left hden (hx0 i)
  have hpos_all := (hmain (Finset.univ : Finset I).card Finset.univ rfl).1
  rw [uProb_eq] at hpos_all
  have hcard_filt_pos : (0 : ℝ) < ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset I), ¬ E j ω)).card : ℝ) := by
    by_contra hle; push Not at hle
    have : ((Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset I), ¬ E j ω)).card : ℝ) /
        (Fintype.card Ω : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hcard_pos)
    linarith
  have hne : (Finset.univ.filter (fun ω : Ω => ∀ j ∈ (Finset.univ : Finset I), ¬ E j ω)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hcard_filt_pos)
  obtain ⟨ω, hω⟩ := hne
  exact ⟨ω, fun i => (Finset.mem_filter.mp hω).2 i (Finset.mem_univ i)⟩

/-! ### Uniform `Bool` coloring product independence & AP probability -/

/-- If `P` depends only on coordinates in `S` and `Q` depends only on coordinates outside `S`,
then `P` and `Q` are independent under the uniform distribution on `Fin M → Bool`. -/
private lemma uProb_indep_disjoint_coords {M : ℕ} (S : Finset (Fin M))
    (P Q : (Fin M → Bool) → Prop)
    (hP : ∀ c₁ c₂ : Fin M → Bool, (∀ v ∈ S, c₁ v = c₂ v) → (P c₁ ↔ P c₂))
    (hQ : ∀ c₁ c₂ : Fin M → Bool, (∀ v ∉ S, c₁ v = c₂ v) → (Q c₁ ↔ Q c₂)) :
    uProb (fun c => P c ∧ Q c) = uProb P * uProb Q := by
  classical
  let e : (Fin M → Bool) ≃ ({v : Fin M // v ∈ S} → Bool) × ({v : Fin M // v ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v : Fin M => v ∈ S) (fun _ => Bool)
  let P₁ : ({v : Fin M // v ∈ S} → Bool) → Prop :=
    fun f => P (fun v => if h : v ∈ S then f ⟨v, h⟩ else false)
  let Q₁ : ({v : Fin M // v ∉ S} → Bool) → Prop :=
    fun g => Q (fun v => if h : v ∈ S then false else g ⟨v, h⟩)
  have hP_iff : ∀ c : Fin M → Bool, P c ↔ P₁ (e c).1 := fun c =>
    hP c _ fun v hv => by simp [e, hv]
  have hQ_iff : ∀ c : Fin M → Bool, Q c ↔ Q₁ (e c).2 := fun c =>
    hQ c _ fun v hv => by simp [e, hv]
  let A : Finset ({v : Fin M // v ∈ S} → Bool) := Finset.univ.filter P₁
  let B : Finset ({v : Fin M // v ∉ S} → Bool) := Finset.univ.filter Q₁
  have hcard_and : (Finset.univ.filter (fun c => P c ∧ Q c)).card = A.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hP_iff c).mp hc.1, (hQ_iff c).mp hc.2⟩
    · intro c₁ _ c₂ _ heq; exact e.injective heq
    · intro fg hfg
      refine ⟨e.symm fg, ?_, e.apply_symm_apply fg⟩
      simp only [Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hfg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hP_iff (e.symm fg)).mpr (by rw [e.apply_symm_apply]; exact hfg.1),
             (hQ_iff (e.symm fg)).mpr (by rw [e.apply_symm_apply]; exact hfg.2)⟩
  have hcard_P : (Finset.univ.filter P).card = A.card * Fintype.card ({v : Fin M // v ∉ S} → Bool) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact (hP_iff c).mp hc
    · intro c₁ _ c₂ _ heq; exact e.injective heq
    · intro fg hfg
      refine ⟨e.symm fg, ?_, e.apply_symm_apply fg⟩
      simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hfg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hP_iff (e.symm fg)).mpr (by rw [e.apply_symm_apply]; exact hfg)
  have hcard_Q : (Finset.univ.filter Q).card = Fintype.card ({v : Fin M // v ∈ S} → Bool) * B.card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_product, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQ_iff c).mp hc
    · intro c₁ _ c₂ _ heq; exact e.injective heq
    · intro fg hfg
      refine ⟨e.symm fg, ?_, e.apply_symm_apply fg⟩
      simp only [Finset.mem_product, B, Finset.mem_filter, Finset.mem_univ, true_and] at hfg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQ_iff (e.symm fg)).mpr (by rw [e.apply_symm_apply]; exact hfg)
  have hcard_tot : Fintype.card (Fin M → Bool) =
      Fintype.card ({v : Fin M // v ∈ S} → Bool) * Fintype.card ({v : Fin M // v ∉ S} → Bool) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  have htot_ne : (Fintype.card (Fin M → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Fin M → Bool)).ne'
  rw [uProb_eq, uProb_eq, uProb_eq, hcard_and, hcard_P, hcard_Q]
  have htotR : (Fintype.card (Fin M → Bool) : ℝ) =
      (Fintype.card ({v : Fin M // v ∈ S} → Bool) : ℝ) *
      (Fintype.card ({v : Fin M // v ∉ S} → Bool) : ℝ) := by exact_mod_cast hcard_tot
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff htot_ne (mul_ne_zero htot_ne htot_ne), htotR]
  ring

/-- Probability that a uniform random `Bool` coloring is monochromatic on a nonempty `S ⊆ Fin M`. -/
private lemma uProb_mono_on {M : ℕ} (S : Finset (Fin M)) (hSne : S.Nonempty) :
    uProb (fun c : Fin M → Bool => ∃ b : Bool, ∀ v ∈ S, c v = b) =
      2 / (2 : ℝ) ^ S.card := by
  classical
  let e : (Fin M → Bool) ≃ ({v : Fin M // v ∈ S} → Bool) × ({v : Fin M // v ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v : Fin M => v ∈ S) (fun _ => Bool)
  let A : Finset ({v : Fin M // v ∈ S} → Bool) := {fun _ => false, fun _ => true}
  have hne_const : (fun _ : {v : Fin M // v ∈ S} => false) ≠ (fun _ => true) := by
    rcases hSne with ⟨v₀, hv₀⟩
    intro h
    have := congrFun h ⟨v₀, hv₀⟩
    simp at this
  have hA_card : A.card = 2 := by simp [A, hne_const]
  have hcard_filt : (Finset.univ.filter (fun c : Fin M → Bool => ∃ b : Bool, ∀ v ∈ S, c v = b)).card =
      2 * Fintype.card ({v : Fin M // v ∉ S} → Bool) := by
    rw [← hA_card, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨b, hb⟩
      simp only [Finset.mem_product, A, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
      cases b
      · left; ext ⟨v, hv⟩; exact hb v hv
      · right; ext ⟨v, hv⟩; exact hb v hv
    · intro c₁ _ c₂ _ heq; exact e.injective heq
    · intro fg hfg
      refine ⟨e.symm fg, ?_, e.apply_symm_apply fg⟩
      simp only [Finset.mem_product, A, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at hfg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hfg with h | h
      · refine ⟨false, fun v hv => ?_⟩
        have := congrFun h ⟨v, hv⟩
        simpa [e, hv] using this
      · refine ⟨true, fun v hv => ?_⟩
        have := congrFun h ⟨v, hv⟩
        simpa [e, hv] using this
  have hcard_tot : Fintype.card (Fin M → Bool) =
      Fintype.card ({v : Fin M // v ∈ S} → Bool) * Fintype.card ({v : Fin M // v ∉ S} → Bool) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  have hcard_S : Fintype.card ({v : Fin M // v ∈ S} → Bool) = 2 ^ S.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hrest_ne : (Fintype.card ({v : Fin M // v ∉ S} → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := {v : Fin M // v ∉ S} → Bool)).ne'
  rw [uProb_eq, hcard_filt, hcard_tot, hcard_S]
  push_cast
  field_simp [hrest_ne]

/-! ### Elementary analytic inequalities for Beck's LLL weights -/

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos : 0 < 1 + 2 * u := by linarith
  have hmul : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hinv1 : (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ := inv_anti₀ hpos h1
  have hinv2 : (1 + 2 * u)⁻¹ ≤ 1 - u := by
    rw [inv_le_iff_one_le_mul₀ hpos]; linarith
  have hneg : Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
  rw [hneg]; exact le_trans hinv1 hinv2

private lemma geom_sum_Ico_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m₀ K : ℕ) :
    ∑ m ∈ Finset.Ico m₀ (m₀ + K), r ^ m ≤ r ^ m₀ / (1 - r) := by
  have htel : (1 - r) * ∑ m ∈ Finset.Ico m₀ (m₀ + K), r ^ m = r ^ m₀ - r ^ (m₀ + K) := by
    induction K with
    | zero => simp
    | succ K ih =>
      have hsplit : Finset.Ico m₀ (m₀ + (K + 1)) =
          insert (m₀ + K) (Finset.Ico m₀ (m₀ + K)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m₀ + K ∉ Finset.Ico m₀ (m₀ + K) := by simp
      rw [hsplit, Finset.sum_insert hnot, mul_add, ih,
        show m₀ + (K + 1) = (m₀ + K) + 1 by omega, pow_succ]
      ring
  have h1mr : 0 < 1 - r := by linarith
  have hrK_nn : 0 ≤ r ^ (m₀ + K) := pow_nonneg hr0 _
  rw [le_div_iff₀ h1mr]
  linarith

private lemma beck_upper_bound :
    ∀ f : ℕ → ℕ, Works f → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ d : ℕ in atTop, (f d : ℝ) ≤ (1 + ε) * Real.logb 2 d := by
  intro f hworks ε hε
  by_contra hnot_freq
  rw [Filter.frequently_atTop] at hnot_freq
  push Not at hnot_freq
  obtain ⟨D₀, hD₀⟩ := hnot_freq
  -- Set ε' = min ε 1 ∈ (0, 1], δ = ε'/4 ∈ (0, 1/4]
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let δ : ℝ := ε' / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mδ_prod : 1 + 2 * δ ≤ (1 - δ) * (1 + ε') := by dsimp [δ]; nlinarith
  -- Target progression length L d = floor ((1 + ε') * logb 2 d) + 1
  let L (d : ℕ) : ℕ := Nat.floor ((1 + ε') * Real.logb 2 d) + 1
  have hL_gt : ∀ d : ℕ, 2 ≤ d → (1 + ε') * Real.logb 2 d < (L d : ℝ) := by
    intro d _
    dsimp [L]; push_cast
    exact Nat.lt_floor_add_one _
  have hL_le_f : ∀ d : ℕ, max D₀ 2 ≤ d → L d ≤ f d := by
    intro d hd
    have hdD0 : D₀ ≤ d := le_trans (le_max_left _ _) hd
    have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
    have hlog_nn : 0 ≤ Real.logb 2 d :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
    have hlt_f : (1 + ε') * Real.logb 2 d < (f d : ℝ) := by
      have := hD₀ d hdD0
      nlinarith
    dsimp [L]
    have hfl : Nat.floor ((1 + ε') * Real.logb 2 d) < f d :=
      (Nat.floor_lt (by positivity)).mpr hlt_f
    omega
  -- Choose dyadic threshold m₀ so that:
  -- (i) 2 ≤ m₀, (ii) D₀ ≤ 2 ^ m₀, (iii) 2 / δ ≤ m₀,
  -- (iv) 2 * (5 / (δ * log 2)) * (2^{-δ})^{m₀} / (1 - 2^{-δ}) ≤ δ * log 2 / 2.
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h1mr_pos : 0 < 1 - r := by linarith
  let B : ℝ := 20 / (δ ^ 2 * (Real.log 2) ^ 2 * (1 - r))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let m₀ : ℕ := max (max 2 D₀) (max (Nat.ceil (2 / δ)) (Nat.ceil (B / (δ * Real.log 2)) + 1))
  have hm₀_ge2 : 2 ≤ m₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm₀_geD0 : D₀ ≤ m₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm₀_ge_invδ : 2 / δ ≤ (m₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
  have hm₀_ge_B : B / (δ * Real.log 2) ≤ (m₀ : ℝ) := by
    have h1 : B / (δ * Real.log 2) ≤ (Nat.ceil (B / (δ * Real.log 2)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (B / (δ * Real.log 2)) ≤ m₀ := by
      dsimp [m₀]; omega
    exact le_trans h1 (by exact_mod_cast h2)
  let D₁ : ℕ := 2 ^ m₀
  have hD₁_geD0 : D₀ ≤ D₁ := le_trans hm₀_geD0 (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hD₁_ge4 : 4 ≤ D₁ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m₀ := Nat.pow_le_pow_right (by omega) hm₀_ge2
  -- Key bound on the dyadic block sum: for every K : ℕ,
  -- 2 * ∑_{d' ∈ Ico D₁ (2^(m₀+K))} L d' * 2^(-(1-δ)*L d') ≤ δ * log 2 / 2
  let xW (d : ℕ) : ℝ := (2 : ℝ) ^ (-(1 - δ) * (L d : ℝ))
  have hdyadic_sum : ∀ K : ℕ,
      2 * (∑ d' ∈ Finset.Ico D₁ (2 ^ (m₀ + K)), (L d' : ℝ) * xW d') ≤ δ * Real.log 2 / 2 := by
    intro K
    -- Bound on a single dyadic block [2^m, 2^(m+1)) for m ≥ 1
    have hblock : ∀ m : ℕ, 1 ≤ m →
        ∑ d' ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (L d' : ℝ) * xW d' ≤
          (5 / (δ * Real.log 2)) * r ^ m := by
      intro m hm1
      have hterm_le : ∀ d' ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (L d' : ℝ) * xW d' ≤ ((2 * (m : ℝ) + 3) * (2 : ℝ) ^ (-(1 + 2 * δ) * (m : ℝ))) := by
        intro d' hd'
        rw [Finset.mem_Ico] at hd'
        have hd'_pos : (0 : ℝ) < (d' : ℝ) := by
          have : 0 < 2 ^ m := Nat.two_pow_pos m
          exact_mod_cast lt_of_lt_of_le this hd'.1
        have hlog_lt : Real.logb 2 (d' : ℝ) < (m : ℝ) + 1 := by
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) hd'_pos]
          have hpow : (2 : ℝ) ^ ((m : ℝ) + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; norm_cast
          rw [hpow]; exact_mod_cast hd'.2
        have hlog_ge : (m : ℝ) ≤ Real.logb 2 (d' : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) hd'_pos]
          rw [Real.rpow_natCast]; exact_mod_cast hd'.1
        have hL_le : (L d' : ℝ) ≤ 2 * (m : ℝ) + 3 := by
          dsimp [L]; push_cast
          have hfl : (Nat.floor ((1 + ε') * Real.logb 2 d') : ℝ) ≤ (1 + ε') * Real.logb 2 d' :=
            Nat.floor_le (by
              have : 0 ≤ Real.logb 2 (d' : ℝ) := le_trans (Nat.cast_nonneg m) hlog_ge
              positivity)
          nlinarith
        have hxW_le : xW d' ≤ (2 : ℝ) ^ (-(1 + 2 * δ) * (m : ℝ)) := by
          dsimp [xW]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hLgt : (1 + ε') * Real.logb 2 (d' : ℝ) < (L d' : ℝ) := hL_gt d' (by
            have : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
            omega)
          have hprod : (1 + 2 * δ) * (m : ℝ) ≤ (1 - δ) * (L d' : ℝ) := by nlinarith
          linarith
        exact mul_le_mul hL_le hxW_le (Real.rpow_nonneg two_pos.le _) (by positivity)
      have hcard : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Ico, pow_succ]; omega
      calc ∑ d' ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (L d' : ℝ) * xW d'
          ≤ ∑ _d' ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
              ((2 * (m : ℝ) + 3) * (2 : ℝ) ^ (-(1 + 2 * δ) * (m : ℝ))) :=
            Finset.sum_le_sum hterm_le
        _ = ((2 ^ m : ℕ) : ℝ) * ((2 * (m : ℝ) + 3) * (2 : ℝ) ^ (-(1 + 2 * δ) * (m : ℝ))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (2 * (m : ℝ) + 3) * ((2 : ℝ) ^ (-δ * (m : ℝ)) * r ^ m) := by
            have hpowm : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
              rw [Real.rpow_natCast]; norm_cast
            have hrm : r ^ m = (2 : ℝ) ^ (-δ * (m : ℝ)) := by
              dsimp [r]; rw [← Real.rpow_mul_natCast two_pos.le]
            rw [hpowm, hrm]
            calc (2 : ℝ) ^ (m : ℝ) * ((2 * (m : ℝ) + 3) * (2 : ℝ) ^ (-(1 + 2 * δ) * (m : ℝ)))
                = (2 * (m : ℝ) + 3) * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(1 + 2 * δ) * (m : ℝ))) := by ring
              _ = (2 * (m : ℝ) + 3) * (2 : ℝ) ^ ((m : ℝ) + -(1 + 2 * δ) * (m : ℝ)) := by
                  rw [← Real.rpow_add two_pos]
              _ = (2 * (m : ℝ) + 3) * (2 : ℝ) ^ (-δ * (m : ℝ) + -δ * (m : ℝ)) := by
                  congr 2; ring
              _ = (2 * (m : ℝ) + 3) * ((2 : ℝ) ^ (-δ * (m : ℝ)) * (2 : ℝ) ^ (-δ * (m : ℝ))) := by
                  rw [Real.rpow_add two_pos]
        _ ≤ (5 / (δ * Real.log 2)) * r ^ m := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr_pos.le _)
            have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            have hexp_ge : δ * Real.log 2 * (m : ℝ) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) := by
              rw [Real.rpow_def_of_pos two_pos]
              have := Real.add_one_le_exp (Real.log 2 * (δ * (m : ℝ)))
              linarith
            have h2m3 : 2 * (m : ℝ) + 3 ≤ 5 * (m : ℝ) := by linarith
            have hpos_den : 0 < (2 : ℝ) ^ (δ * (m : ℝ)) := Real.rpow_pos_of_pos two_pos _
            have hinv : (2 : ℝ) ^ (-δ * (m : ℝ)) = ((2 : ℝ) ^ (δ * (m : ℝ)))⁻¹ := by
              rw [show -δ * (m : ℝ) = -(δ * (m : ℝ)) by ring, Real.rpow_neg two_pos.le]
            rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos_den, div_mul_eq_mul_div,
              le_div_iff₀ (mul_pos hδ_pos hlog2_pos)]
            nlinarith
    -- Split [2^{m₀}, 2^{m₀+K}) into K dyadic blocks by induction on K
    have hsplit_sum : ∑ d' ∈ Finset.Ico D₁ (2 ^ (m₀ + K)), (L d' : ℝ) * xW d' ≤
        ∑ m ∈ Finset.Ico m₀ (m₀ + K), ((5 / (δ * Real.log 2)) * r ^ m) := by
      induction K with
      | zero => simp [D₁]
      | succ K ihK =>
        have hIco_split : ∑ d' ∈ Finset.Ico D₁ (2 ^ (m₀ + (K + 1))), (L d' : ℝ) * xW d' =
            (∑ d' ∈ Finset.Ico D₁ (2 ^ (m₀ + K)), (L d' : ℝ) * xW d') +
            (∑ d' ∈ Finset.Ico (2 ^ (m₀ + K)) (2 ^ (m₀ + K + 1)), (L d' : ℝ) * xW d') := by
          have hle1 : D₁ ≤ 2 ^ (m₀ + K) := Nat.pow_le_pow_right (by omega) (by omega)
          have hle2 : 2 ^ (m₀ + K) ≤ 2 ^ (m₀ + K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hunion : Finset.Ico D₁ (2 ^ (m₀ + (K + 1))) =
              Finset.Ico D₁ (2 ^ (m₀ + K)) ∪ Finset.Ico (2 ^ (m₀ + K)) (2 ^ (m₀ + K + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_union]
            rw [show m₀ + (K + 1) = m₀ + K + 1 by omega]; omega
          have hdisj : Disjoint (Finset.Ico D₁ (2 ^ (m₀ + K)))
              (Finset.Ico (2 ^ (m₀ + K)) (2 ^ (m₀ + K + 1))) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_Ico] at h1 h2; omega
          rw [hunion, Finset.sum_union hdisj]
        have hIco_m : ∑ m ∈ Finset.Ico m₀ (m₀ + (K + 1)), ((5 / (δ * Real.log 2)) * r ^ m) =
            (∑ m ∈ Finset.Ico m₀ (m₀ + K), ((5 / (δ * Real.log 2)) * r ^ m)) +
            (5 / (δ * Real.log 2)) * r ^ (m₀ + K) := by
          have hins : Finset.Ico m₀ (m₀ + (K + 1)) =
              insert (m₀ + K) (Finset.Ico m₀ (m₀ + K)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : m₀ + K ∉ Finset.Ico m₀ (m₀ + K) := by simp
          rw [hins, Finset.sum_insert hnot, add_comm]
        rw [hIco_split, hIco_m]
        exact add_le_add ihK (hblock (m₀ + K) (by omega))
    have hrm0 : r ^ m₀ ≤ 1 / B := by
      have hpow_ge : B ≤ (2 : ℝ) ^ (δ * (m₀ : ℝ)) := by
        rw [Real.rpow_def_of_pos two_pos]
        have h1 := Real.add_one_le_exp (Real.log 2 * (δ * (m₀ : ℝ)))
        have h2 := (div_le_iff₀ (mul_pos hδ_pos hlog2_pos)).mp hm₀_ge_B
        linarith
      have hrm_eq : r ^ m₀ = ((2 : ℝ) ^ (δ * (m₀ : ℝ)))⁻¹ := by
        dsimp [r]; rw [← Real.rpow_mul_natCast two_pos.le,
          show -δ * (m₀ : ℝ) = -(δ * (m₀ : ℝ)) by ring, Real.rpow_neg two_pos.le]
      rw [hrm_eq, one_div]
      exact inv_anti₀ hB_pos hpow_ge
    calc 2 * (∑ d' ∈ Finset.Ico D₁ (2 ^ (m₀ + K)), (L d' : ℝ) * xW d')
        ≤ 2 * (∑ m ∈ Finset.Ico m₀ (m₀ + K), ((5 / (δ * Real.log 2)) * r ^ m)) :=
          mul_le_mul_of_nonneg_left hsplit_sum zero_le_two
      _ = 2 * ((5 / (δ * Real.log 2)) * ∑ m ∈ Finset.Ico m₀ (m₀ + K), r ^ m) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ((5 / (δ * Real.log 2)) * (r ^ m₀ / (1 - r))) := by
          apply mul_le_mul_of_nonneg_left _ zero_le_two
          exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le hr_pos.le hr_lt1 m₀ K) (by positivity)
      _ ≤ 2 * ((5 / (δ * Real.log 2)) * ((1 / B) / (1 - r))) := by
          apply mul_le_mul_of_nonneg_left _ zero_le_two
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hrm0 h1mr_pos.le
      _ = δ * Real.log 2 / 2 := by
          dsimp [B]; field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos, ne_of_gt h1mr_pos]; ring
  -- For every N : ℕ, construct a good coloring of [-N, N] via Finite Asymmetric LLL!
  let Kset (N : ℕ) : Set (ℤ → Bool) :=
    {c | ∀ d : ℕ, D₁ ≤ d → ∀ a : ℤ,
      (∀ i : ℕ, i < L d → -(N : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) ≤ (N : ℤ)) →
      ¬ ∃ b : Bool, ∀ i : ℕ, i < L d → c (a + (i : ℤ) * (d : ℤ)) = b}
  have hK_nonempty : ∀ N : ℕ, (Kset N).Nonempty := by
    intro N
    let M : ℕ := 2 * N + 1
    let BadIdx : Finset (Fin M × Fin (M + 1)) :=
      Finset.univ.filter (fun p => D₁ ≤ p.2.val ∧ p.1.val + (L p.2.val - 1) * p.2.val < M)
    let I := {p : Fin M × Fin (M + 1) // p ∈ BadIdx}
    let supp (A : I) : Finset (Fin M) :=
      (Finset.range (L A.val.2.val)).attach.image fun ⟨i, hi⟩ =>
        ⟨A.val.1.val + i * A.val.2.val, by
          have hmem := (Finset.mem_filter.mp A.property).2
          have hi_lt : i < L A.val.2.val := Finset.mem_range.mp hi
          have hL_pos : 1 ≤ L A.val.2.val := by dsimp [L]; omega
          have hi_le : i ≤ L A.val.2.val - 1 := by omega
          have hmul : i * A.val.2.val ≤ (L A.val.2.val - 1) * A.val.2.val :=
            Nat.mul_le_mul_right _ hi_le
          omega⟩
    have hsupp_card : ∀ A : I, (supp A).card = L A.val.2.val := by
      intro A
      have hd_pos : 0 < A.val.2.val := by
        have := (Finset.mem_filter.mp A.property).2.1; omega
      dsimp [supp]
      rw [Finset.card_image_of_injective]
      · simp
      · intro ⟨i₁, _⟩ ⟨i₂, _⟩ heq
        have hval := congrArg Fin.val heq
        simp only at hval
        have hmul : i₁ * A.val.2.val = i₂ * A.val.2.val := by omega
        exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hd_pos hmul)
    let E (A : I) (c : Fin M → Bool) : Prop := ∃ b : Bool, ∀ v ∈ supp A, c v = b
    let adj (A : I) : Finset I :=
      Finset.univ.filter (fun B : I => B ≠ A ∧ ¬ Disjoint (supp A) (supp B))
    let x (A : I) : ℝ := xW A.val.2.val
    have hx0 : ∀ A : I, 0 ≤ x A := fun A => Real.rpow_nonneg two_pos.le _
    have hx_half : ∀ A : I, x A ≤ 1 / 2 := by
      intro A
      have hd_ge4 : 4 ≤ A.val.2.val := le_trans hD₁_ge4 (Finset.mem_filter.mp A.property).2.1
      have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (A.val.2.val : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < A.val.2.val))]
        norm_num; exact_mod_cast hd_ge4
      have hL_ge2 : (2 : ℝ) ≤ (L A.val.2.val : ℝ) := by
        have := hL_gt A.val.2.val (by omega); nlinarith
      dsimp [x, xW]
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    have hx1 : ∀ A : I, x A < 1 := fun A => lt_of_le_of_lt (hx_half A) (by norm_num)
    have hindep : ∀ (A : I) (S : Finset I), A ∉ S → Disjoint S (adj A) →
        uProb (fun c => E A c ∧ ∀ B ∈ S, ¬ E B c) =
          uProb (E A) * uProb (fun c => ∀ B ∈ S, ¬ E B c) := by
      intro A S hAS hSdisj
      apply uProb_indep_disjoint_coords (supp A) (E A) (fun c => ∀ B ∈ S, ¬ E B c)
      · intro c₁ c₂ hagree
        simp only [E]
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b, fun v hv => by rw [← hagree v hv]; exact hb v hv⟩
        · rintro ⟨b, hb⟩; exact ⟨b, fun v hv => by rw [hagree v hv]; exact hb v hv⟩
      · intro c₁ c₂ hagree
        have hdisj_B : ∀ B ∈ S, Disjoint (supp A) (supp B) := by
          intro B hBS
          have hBnot : B ∉ adj A := Finset.disjoint_left.mp hSdisj hBS
          simp only [adj, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hBnot
          exact hBnot (fun hBA => hAS (hBA ▸ hBS))
        constructor
        · intro h1 B hBS ⟨b, hb⟩
          apply h1 B hBS
          refine ⟨b, fun v hv => ?_⟩
          have hv_not : v ∉ supp A := Finset.disjoint_right.mp (hdisj_B B hBS) hv
          rw [hagree v hv_not]; exact hb v hv
        · intro h2 B hBS ⟨b, hb⟩
          apply h2 B hBS
          refine ⟨b, fun v hv => ?_⟩
          have hv_not : v ∉ supp A := Finset.disjoint_right.mp (hdisj_B B hBS) hv
          rw [← hagree v hv_not]; exact hb v hv
    have hlll : ∀ A : I, uProb (E A) ≤ x A * ∏ B ∈ adj A, (1 - x B) := by
      intro A
      have hdA : D₁ ≤ A.val.2.val := (Finset.mem_filter.mp A.property).2.1
      have hLA_pos : 1 ≤ L A.val.2.val := by dsimp [L]; omega
      have hsupp_ne : (supp A).Nonempty := Finset.card_pos.mp (by rw [hsupp_card A]; omega)
      have hprob_A : uProb (E A) = 2 / (2 : ℝ) ^ (L A.val.2.val) := by
        rw [uProb_mono_on (supp A) hsupp_ne, hsupp_card A]
      -- Count neighbors of A with a fixed difference d'
      have hcnt_d' : ∀ d' : ℕ,
          ((adj A).filter (fun B : I => B.val.2.val = d')).card ≤ L A.val.2.val * L d' := by
        intro d'
        let T := (adj A).filter (fun B : I => B.val.2.val = d')
        -- Map each B ∈ T to a pair (i, j) ∈ range (L dA) × range (L d') with a_B + j*d' = a_A + i*dA
        have hex_pair : ∀ B ∈ T, ∃ ij : ℕ × ℕ,
            ij ∈ Finset.range (L A.val.2.val) ×ˢ Finset.range (L d') ∧
            B.val.1.val + ij.2 * d' = A.val.1.val + ij.1 * A.val.2.val := by
          intro B hBT
          have hBadj : B ∈ adj A := (Finset.mem_filter.mp hBT).1
          have hBd' : B.val.2.val = d' := (Finset.mem_filter.mp hBT).2
          have hndisj : ¬ Disjoint (supp A) (supp B) := (Finset.mem_filter.mp hBadj).2.2
          rw [Finset.not_disjoint_iff] at hndisj
          rcases hndisj with ⟨v, hvA, hvB⟩
          rcases Finset.mem_image.mp hvA with ⟨⟨i, hi⟩, _, hvi⟩
          rcases Finset.mem_image.mp hvB with ⟨⟨j, hj⟩, _, hvj⟩
          have heq_val : A.val.1.val + i * A.val.2.val = B.val.1.val + j * B.val.2.val := by
            have := congrArg Fin.val (hvi.trans hvj.symm)
            simpa using this
          refine ⟨(i, j), Finset.mem_product.mpr ⟨hi, by rw [← hBd']; exact hj⟩, ?_⟩
          rw [← hBd']; exact heq_val.symm
        classical
        choose f_ij hf_mem hf_eq using hex_pair
        have hinj : ∀ B₁ (h₁ : B₁ ∈ T) B₂ (h₂ : B₂ ∈ T), f_ij B₁ h₁ = f_ij B₂ h₂ → B₁ = B₂ := by
          intro B₁ h₁ B₂ h₂ hfeq
          have hd1 : B₁.val.2.val = d' := (Finset.mem_filter.mp h₁).2
          have hd2 : B₂.val.2.val = d' := (Finset.mem_filter.mp h₂).2
          have he1 := hf_eq B₁ h₁
          have he2 := hf_eq B₂ h₂
          rw [hfeq] at he1
          have ha_eq : B₁.val.1.val = B₂.val.1.val := by omega
          exact Subtype.ext (Prod.ext (Fin.ext ha_eq) (Fin.ext (hd1.trans hd2.symm)))
        have hle : T.card ≤ (Finset.range (L A.val.2.val) ×ˢ Finset.range (L d')).card :=
          Finset.card_le_card_of_injOn (fun B => if h : B ∈ T then f_ij B h else (0, 0))
            (fun B hB => by
              have hBT : B ∈ T := Finset.mem_coe.mp hB
              dsimp only
              rw [Finset.mem_coe, dif_pos hBT]
              exact hf_mem B hBT)
            (fun B₁ h₁ B₂ h₂ heq => by
              have h1 : B₁ ∈ T := Finset.mem_coe.mp h₁
              have h2 : B₂ ∈ T := Finset.mem_coe.mp h₂
              dsimp only at heq
              rw [dif_pos h1, dif_pos h2] at heq
              exact hinj B₁ h1 B₂ h2 heq)
        simpa [Finset.card_product, Finset.card_range] using hle
      -- Sum weights x B over B ∈ adj A using dyadic bound
      have hM_le_pow : M + 1 ≤ 2 ^ (m₀ + (M + 1)) := by
        calc M + 1 ≤ 2 ^ (M + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ 2 ^ (m₀ + (M + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsum_adj : ∑ B ∈ adj A, x B ≤
          (L A.val.2.val : ℝ) * ∑ d' ∈ Finset.Ico D₁ (2 ^ (m₀ + (M + 1))), (L d' : ℝ) * xW d' := by
        have hmaps : ∀ B ∈ adj A, B.val.2.val ∈ Finset.Ico D₁ (2 ^ (m₀ + (M + 1))) := by
          intro B _
          rw [Finset.mem_Ico]
          have hBprop := (Finset.mem_filter.mp B.property).2.1
          have hBlt : B.val.2.val < M + 1 := B.val.2.isLt
          exact ⟨hBprop, lt_of_lt_of_le hBlt hM_le_pow⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps x]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d' _ => ?_
        have hcongr : ∑ B ∈ (adj A).filter (fun B => B.val.2.val = d'), x B =
            (((adj A).filter (fun B => B.val.2.val = d')).card : ℝ) * xW d' := by
          have : ∑ B ∈ (adj A).filter (fun B => B.val.2.val = d'), x B =
              ∑ _B ∈ (adj A).filter (fun B => B.val.2.val = d'), xW d' :=
            Finset.sum_congr rfl fun B hB => by dsimp [x]; rw [(Finset.mem_filter.mp hB).2]
          rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [hcongr, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg two_pos.le _)
        exact_mod_cast hcnt_d' d'
      -- Bound product ∏ (1 - x B) ≥ exp (-2 ∑ x B)
      have hprod_ge : Real.exp (-2 * ∑ B ∈ adj A, x B) ≤ ∏ B ∈ adj A, (1 - x B) := by
        rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_le_prod (fun B _ => (Real.exp_pos _).le)
          (fun B _ => exp_neg_two_mul_le_one_sub (hx0 B) (hx_half B))
      have h2sum_le : 2 * ∑ B ∈ adj A, x B ≤ (δ * Real.log 2 / 2) * (L A.val.2.val : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_adj zero_le_two
        have h2 := hdyadic_sum (M + 1)
        have hLnn : (0 : ℝ) ≤ (L A.val.2.val : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hexp_ge : (2 : ℝ) ^ (-(δ / 2) * (L A.val.2.val : ℝ)) ≤ ∏ B ∈ adj A, (1 - x B) := by
        have hpow_exp : (2 : ℝ) ^ (-(δ / 2) * (L A.val.2.val : ℝ)) =
            Real.exp (-(δ * Real.log 2 / 2) * (L A.val.2.val : ℝ)) := by
          rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
        rw [hpow_exp]
        exact le_trans (Real.exp_le_exp.mpr (by linarith)) hprod_ge
      -- Check 2 ≤ 2^((δ/2) * L dA)
      have hL_ge_2δ : 2 / δ ≤ (L A.val.2.val : ℝ) := by
        have hlog_ge : (m₀ : ℝ) ≤ Real.logb 2 (A.val.2.val : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < A.val.2.val))]
          rw [Real.rpow_natCast]; exact_mod_cast hdA
        have hgt := hL_gt A.val.2.val (by omega)
        nlinarith
      have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((δ / 2) * (L A.val.2.val : ℝ)) := by
        conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : 1 ≤ (δ / 2) * (2 / δ) := by field_simp [ne_of_gt hδ_pos]; linarith
        nlinarith
      rw [hprob_A]
      have hdiv_rpow : 2 / (2 : ℝ) ^ (L A.val.2.val) = 2 * (2 : ℝ) ^ (-(L A.val.2.val : ℝ)) := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, div_eq_mul_inv]
      rw [hdiv_rpow]
      calc 2 * (2 : ℝ) ^ (-(L A.val.2.val : ℝ))
          ≤ (2 : ℝ) ^ ((δ / 2) * (L A.val.2.val : ℝ)) * (2 : ℝ) ^ (-(L A.val.2.val : ℝ)) :=
            mul_le_mul_of_nonneg_right h2_le_pow (Real.rpow_nonneg two_pos.le _)
        _ = x A * (2 : ℝ) ^ (-(δ / 2) * (L A.val.2.val : ℝ)) := by
            dsimp [x, xW]
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
        _ ≤ x A * ∏ B ∈ adj A, (1 - x B) :=
            mul_le_mul_of_nonneg_left hexp_ge (hx0 A)
    obtain ⟨c_fin, hc_fin⟩ := finite_asymmetric_lll E adj x hx0 hx1 hindep hlll
    -- Extend c_fin to ℤ → Bool
    let c_Z : ℤ → Bool := fun z =>
      if h : -(N : ℤ) ≤ z ∧ z ≤ (N : ℤ) then
        c_fin ⟨(z + (N : ℤ)).toNat, by dsimp [M]; omega⟩
      else false
    refine ⟨c_Z, fun d hd a hbox ⟨b, hb⟩ => ?_⟩
    have hL_pos : 1 ≤ L d := by dsimp [L]; omega
    have h0_box := hbox 0 (by omega)
    have hlast_box := hbox (L d - 1) (by omega)
    have hd_lt_M1 : d < M + 1 := by
      have h1_box := hbox 1 (by
        have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < d))]
          norm_num; exact_mod_cast le_trans hD₁_ge4 hd
        have := hL_gt d (by omega)
        have hL2 : (2 : ℝ) < (L d : ℝ) := by nlinarith
        have : 2 < L d := by exact_mod_cast hL2
        omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0_box
      simp only [Nat.cast_one, one_mul] at h1_box
      omega
    let a_nat : ℕ := (a + (N : ℤ)).toNat
    have ha_eq : (a_nat : ℤ) = a + (N : ℤ) := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0_box
      exact Int.toNat_of_nonneg (by omega)
    have ha_lt_M : a_nat < M := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0_box; dsimp [a_nat, M]; omega
    have ha_last_lt : a_nat + (L d - 1) * d < M := by
      have hcast_last : ((a_nat + (L d - 1) * d : ℕ) : ℤ) =
          a + ((L d - 1 : ℕ) : ℤ) * (d : ℤ) + (N : ℤ) := by
        push_cast; linarith [ha_eq]
      have hM_cast : (M : ℤ) = 2 * (N : ℤ) + 1 := by simp [M]
      have hlt_Z : ((a_nat + (L d - 1) * d : ℕ) : ℤ) < (M : ℤ) := by
        linarith [hlast_box.2, hcast_last, hM_cast]
      exact_mod_cast hlt_Z
    let A : I := ⟨(⟨a_nat, ha_lt_M⟩, ⟨d, hd_lt_M1⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, ha_last_lt⟩⟩
    apply hc_fin A
    refine ⟨b, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨⟨i, hi⟩, _, rfl⟩
    have hi_lt : i < L d := Finset.mem_range.mp hi
    have hbi := hb i hi_lt
    have hbi_box := hbox i hi_lt
    have hidx_Z : ((a_nat + i * d : ℕ) : ℤ) = a + (i : ℤ) * (d : ℤ) + (N : ℤ) := by
      push_cast; linarith [ha_eq]
    have hidx : (a + (i : ℤ) * (d : ℤ) + (N : ℤ)).toNat = a_nat + i * d := by
      rw [← hidx_Z, Int.toNat_natCast]
    dsimp [c_Z] at hbi
    rw [dif_pos hbi_box] at hbi
    rw [← hbi]
    congr 1
    exact Fin.ext hidx.symm
  -- Apply Tychonoff compactness on ℤ → Bool to get a global coloring c ∈ ⋂ N, Kset N!
  have hK_closed : ∀ N : ℕ, IsClosed (Kset N) := by
    intro N
    have heq : Kset N =
        ⋂ (d : ℕ), ⋂ (_hd : D₁ ≤ d), ⋂ (a : ℤ),
        ⋂ (_hbox : ∀ i : ℕ, i < L d → -(N : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) ≤ (N : ℤ)),
        ⋂ (b : Bool),
        ⋃ (i : Fin (L d)), {c : ℤ → Bool | c (a + (i.val : ℤ) * (d : ℤ)) ≠ b} := by
      ext c
      simp only [Kset, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, not_exists, not_forall]
      constructor
      · intro h d hd a hbox b
        obtain ⟨i, hi, hne⟩ := h d hd a hbox b
        exact ⟨⟨i, hi⟩, hne⟩
      · intro h d hd a hbox b
        obtain ⟨⟨i, hi⟩, hne⟩ := h d hd a hbox b
        exact ⟨i, hi, hne⟩
    rw [heq]
    refine isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_iInter fun a =>
      isClosed_iInter fun _ => isClosed_iInter fun b => isClosed_iUnion_of_finite fun i => ?_
    have hset : {c : ℤ → Bool | c (a + (i.val : ℤ) * (d : ℤ)) ≠ b} =
        (fun c : ℤ → Bool => c (a + (i.val : ℤ) * (d : ℤ))) ⁻¹' ({b}ᶜ) := rfl
    rw [hset]
    exact (isClosed_discrete ({b}ᶜ)).preimage (continuous_apply (a + (i.val : ℤ) * (d : ℤ)))
  have hK_anti : ∀ N : ℕ, Kset (N + 1) ⊆ Kset N := by
    intro N c hc d hd a hbox
    exact hc d hd a fun i hi => by
      have := hbox i hi
      constructor <;> omega
  have hK_inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Kset hK_anti hK_nonempty (hK_closed 0).isCompact hK_closed
  obtain ⟨c, hc_inter⟩ := hK_inter
  have hc_K : ∀ N : ℕ, c ∈ Kset N := Set.mem_iInter.mp hc_inter
  -- Contradict Works f: every d with HasMonoAP c d (f d) must satisfy d < D₁!
  have hsub_fin : {d : ℕ | 0 < d ∧ HasMonoAP c d (f d)} ⊆ (Finset.range D₁ : Set ℕ) := by
    intro d ⟨_, a, b, hb⟩
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hdD1 : D₁ ≤ d := not_lt.mp hge
    have hLf : L d ≤ f d := hL_le_f d (max_le (le_trans hD₁_geD0 hdD1) (by omega))
    let N : ℕ := a.natAbs + L d * d
    have hbox : ∀ i : ℕ, i < L d → -(N : ℤ) ≤ a + (i : ℤ) * (d : ℤ) ∧ a + (i : ℤ) * (d : ℤ) ≤ (N : ℤ) := by
      intro i hi
      have hmul : (i : ℤ) * (d : ℤ) ≤ (L d : ℤ) * (d : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hi) (Nat.cast_nonneg d)
      have ha_le : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by
        have := Int.natAbs_eq a
        rcases this with h | h <;> omega
      have hLd_nn : (0 : ℤ) ≤ (L d : ℤ) * (d : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hid_nn : (0 : ℤ) ≤ (i : ℤ) * (d : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hN_cast : (N : ℤ) = (a.natAbs : ℤ) + (L d : ℤ) * (d : ℤ) := by
        simp [N]
      rw [hN_cast]; constructor <;> linarith
    exact hc_K N d hdD1 a hbox ⟨b, fun i hi => hb i (lt_of_lt_of_le hi hLf)⟩
  exact hworks c ((Finset.finite_toSet (Finset.range D₁)).subset hsub_fin)

end BeckUpper

/-! ### Part 2: Van der Waerden's Theorem and Lower Bound -/

section VdWLower

/-- A monochromatic `k`-AP in `c : ℕ → Fin r` inside `[0, N)` with step `0 < d < N`. -/
private def HasFinMonoAP {r : ℕ} (c : ℕ → Fin r) (N k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ d < N ∧ a + (k - 1) * d < N ∧ ∀ i : ℕ, i < k → c (a + i * d) = c a

/-- A polychromatic `(m, k)`-fan in `c : ℕ → Fin r` inside `[0, N)`: `m` monochromatic `k`-APs
of pairwise distinct colors sharing a common focus `a + k * ∑ d_l < N`. -/
private def HasFan {r : ℕ} (c : ℕ → Fin r) (N k m : ℕ) : Prop :=
  ∃ (a : ℕ) (d : Fin m → ℕ) (col : Fin m → Fin r),
    (∀ j : Fin m, 0 < d j) ∧
    a + k * (∑ j : Fin m, d j) < N ∧
    Function.Injective col ∧
    ∀ (j : Fin m) (i : ℕ), i < k →
      c (a + k * (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j), d l) +
          i * (∑ l ∈ Finset.univ.filter (fun l : Fin m => j ≤ l), d l)) = col j

/-- Elementary van der Waerden's theorem: for all `k, r : ℕ` with `0 < r`, there exists `N > 0`
such that every `r`-coloring of `ℕ` contains a monochromatic `k`-AP inside `[0, N)`. -/
private theorem vdw_exists : ∀ k : ℕ, ∀ r : ℕ, 0 < r →
    ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → Fin r, HasFinMonoAP c N k := by
  intro k
  induction k with
  | zero =>
    intro r _
    exact ⟨2, by omega, fun c => ⟨0, 1, by omega, by omega, by simp, fun i hi => by omega⟩⟩
  | succ k ihk =>
    -- Inner induction on fan size m: for fixed r > 0 and all m, there exists N > 0
    -- such that every r-coloring has either a mono (k+1)-AP or an (m, k)-fan inside [0, N).
    have hfan : ∀ (r : ℕ), 0 < r → ∀ m : ℕ,
        ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ → Fin r, HasFinMonoAP c N (k + 1) ∨ HasFan c N k m := by
      intro r hr m
      induction m with
      | zero =>
        refine ⟨1, by omega, fun c => Or.inr ⟨0, Fin.elim0, Fin.elim0,
          fun j => j.elim0, by simp, fun j => j.elim0, fun j => j.elim0⟩⟩
      | succ m ihm =>
        obtain ⟨N₁, hN₁_pos, hN₁⟩ := ihm
        -- Color blocks of length N₁ using R = r ^ N₁ colors!
        let eBlock : (Fin N₁ → Fin r) ≃ Fin (r ^ N₁) :=
          Fintype.equivFinOfCardEq (by simp)
        have hR_pos : 0 < r ^ N₁ := Nat.pow_pos hr
        obtain ⟨N₂, hN₂_pos, hN₂⟩ := ihk (r ^ N₁) hR_pos
        -- Total length N := (2 * N₂) * N₁ ensures the k-th block A_0 + k * D_B fits!
        have hN_ge2 : 2 ≤ 2 * N₂ * N₁ := by
          rw [mul_assoc]
          have : 1 ≤ N₂ * N₁ := Nat.mul_pos hN₂_pos hN₁_pos
          omega
        refine ⟨2 * N₂ * N₁, by omega, fun c => ?_⟩
        by_cases hk0 : k = 0
        · subst hk0
          left
          refine ⟨0, 1, by omega, by omega, by simp; omega, fun i hi => by
            have : i = 0 := by omega
            subst this; simp⟩
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        -- Define block coloring C(t) = color pattern of block [t * N₁, (t + 1) * N₁)
        let C : ℕ → Fin (r ^ N₁) := fun t => eBlock (fun u : Fin N₁ => c (t * N₁ + u.val))
        obtain ⟨A, D, hD_pos, hD_lt, hAD_lt, hC_mono⟩ := hN₂ C
        -- Blocks A, A + D, ..., A + (k - 1) * D all have identical colorings!
        have hblock_eq : ∀ i : ℕ, i < k → ∀ u : ℕ, u < N₁ →
            c ((A + i * D) * N₁ + u) = c (A * N₁ + u) := by
          intro i hi u hu
          have hCe : C (A + i * D) = C A := hC_mono i hi
          have hfun : (fun x : Fin N₁ => c ((A + i * D) * N₁ + x.val)) =
              (fun x : Fin N₁ => c (A * N₁ + x.val)) := eBlock.injective hCe
          exact congrFun hfun ⟨u, hu⟩
        -- Apply ihm inside block A: c_A(u) = c(A * N₁ + u)
        rcases hN₁ (fun u => c (A * N₁ + u)) with hmonoA | hfanA
        · -- Already a mono (k+1)-AP inside block A!
          left
          rcases hmonoA with ⟨a, d, hd_pos, hd_lt_N1, had_lt, hcol⟩
          have hd_lt_tot : d < 2 * N₂ * N₁ := by
            have : N₁ ≤ 2 * N₂ * N₁ := by
              calc N₁ = 1 * N₁ := (one_mul N₁).symm
                _ ≤ (2 * N₂) * N₁ := Nat.mul_le_mul_right N₁ (by omega)
            omega
          refine ⟨A * N₁ + a, d, hd_pos, hd_lt_tot, ?_, fun i hi => ?_⟩
          · have hA_lt : A < N₂ := by omega
            have h1 : A * N₁ + (a + k * d) < (A + 1) * N₁ := by
              rw [add_mul, one_mul]; simp only [Nat.add_sub_cancel] at had_lt; omega
            have h2 : (A + 1) * N₁ ≤ N₂ * N₁ := Nat.mul_le_mul_right N₁ (by omega)
            have h3 : N₂ * N₁ ≤ 2 * N₂ * N₁ := by nlinarith
            simp only [Nat.add_sub_cancel]; omega
          · rw [add_assoc]; exact hcol i hi
        · -- We have an (m, k)-fan inside block A
          rcases hfanA with ⟨a, d, col, hd_pos, hfocus_lt, hcol_inj, hfan_col⟩
          let F : ℕ := a + k * (∑ j : Fin m, d j)
          let cF : Fin r := c (A * N₁ + F)
          by_cases hhit : ∃ j : Fin m, col j = cF
          · -- Focus point matches leg j: gives a mono (k+1)-AP inside block A!
            left
            rcases hhit with ⟨j, hj⟩
            let base : ℕ := a + k * (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j), d l)
            let step : ℕ := ∑ l ∈ Finset.univ.filter (fun l : Fin m => j ≤ l), d l
            have hstep_pos : 0 < step := by
              have hmem : j ∈ Finset.univ.filter (fun l : Fin m => j ≤ l) := by simp
              calc 0 < d j := hd_pos j
                _ ≤ step := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
            have hsum_split : (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j), d l) + step =
                ∑ l : Fin m, d l := by
              dsimp [step]
              rw [← Finset.sum_union]
              · congr 1; ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun _ => trivial, fun _ => lt_or_ge l j⟩
              · rw [Finset.disjoint_left]; intro l h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact not_lt.mpr h2 h1
            have hbase_step : base + k * step = F := by
              dsimp [base, F]; rw [add_assoc, ← mul_add, hsum_split]
            have hstep_lt_tot : step < 2 * N₂ * N₁ := by
              have hle1 : step ≤ k * step := Nat.le_mul_of_pos_left step hk_pos
              have hle2 : N₁ ≤ 2 * N₂ * N₁ := by
                calc N₁ = 1 * N₁ := (one_mul N₁).symm
                  _ ≤ (2 * N₂) * N₁ := Nat.mul_le_mul_right N₁ (by omega)
              omega
            refine ⟨A * N₁ + base, step, hstep_pos, hstep_lt_tot, ?_, fun i hi => ?_⟩
            · have hA_lt : A < N₂ := by omega
              simp only [Nat.add_sub_cancel]
              have h1 : A * N₁ + base + k * step = A * N₁ + F := by omega
              have h2 : A * N₁ + F < (A + 1) * N₁ := by rw [add_mul, one_mul]; omega
              have h3 : (A + 1) * N₁ ≤ 2 * N₂ * N₁ := by nlinarith
              omega
            · have h0_col : c (A * N₁ + base) = col j := by
                have := hfan_col j 0 hk_pos; simpa [base] using this
              rw [h0_col]
              by_cases hik : i < k
              · rw [add_assoc]; exact hfan_col j i hik
              · have hik_eq : i = k := by omega
                subst hik_eq
                rw [add_assoc, hbase_step]; exact hj.symm
          · -- Focus point has a BRAND NEW color: lift to an (m + 1, k)-fan!
            right
            push Not at hhit
            let d' : Fin (m + 1) → ℕ := Fin.snoc d (D * N₁)
            let col' : Fin (m + 1) → Fin r := Fin.snoc col cF
            refine ⟨A * N₁ + a, d', col', ?_, ?_, ?_, ?_⟩
            · intro j
              refine Fin.lastCases ?_ (fun j₀ => ?_) j
              · simp [d']; exact ⟨hD_pos, hN₁_pos⟩
              · simp [d']; exact hd_pos j₀
            · -- Check A * N₁ + a + k * ∑ d' < 2 * N₂ * N₁
              have hsum_d' : ∑ j : Fin (m + 1), d' j = (∑ j : Fin m, d j) + D * N₁ := by
                rw [Fin.sum_univ_castSucc]
                simp [d']
              rw [hsum_d', mul_add]
              have hkD : k * D = (k - 1) * D + D := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega]
                rw [add_mul, one_mul]
              have hAD_bound : A + k * D < 2 * N₂ := by omega
              have h1 : A * N₁ + a + (k * ∑ j : Fin m, d j + k * (D * N₁)) =
                  (A + k * D) * N₁ + F := by dsimp [F]; ring
              rw [h1]
              have h2 : (A + k * D) * N₁ + F < (A + k * D + 1) * N₁ := by
                have : (A + k * D + 1) * N₁ = (A + k * D) * N₁ + N₁ := by ring
                omega
              have h3 : (A + k * D + 1) * N₁ ≤ (2 * N₂) * N₁ :=
                Nat.mul_le_mul_right N₁ (by omega)
              omega
            · intro j₁ j₂
              refine Fin.lastCases ?_ (fun i₁ => ?_) j₁ <;>
                refine Fin.lastCases ?_ (fun i₂ => ?_) j₂ <;> intro heq
              · rfl
              · simp [col'] at heq; exact absurd heq.symm (hhit i₂)
              · simp [col'] at heq; exact absurd heq (hhit i₁)
              · simp [col'] at heq; exact congrArg Fin.castSucc (hcol_inj heq)
            · intro j i hi
              refine Fin.lastCases ?_ (fun j₀ => ?_) j
              · -- j = Fin.last m: leg passes through focus F of blocks A, A+D, ..., A+(k-1)D
                have hlt_sum : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => l < Fin.last m), d' l =
                    ∑ l : Fin m, d l := by
                  have hfilt : Finset.univ.filter (fun l : Fin (m + 1) => l < Fin.last m) =
                      Finset.univ.image Fin.castSucc := by
                    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                    refine Fin.lastCases ?_ (fun l₀ => ?_) l
                    · simp
                    · simp [Fin.castSucc_lt_last]
                  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
                  simp [d']
                have hge_sum : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => Fin.last m ≤ l), d' l =
                    D * N₁ := by
                  have hfilt : Finset.univ.filter (fun l : Fin (m + 1) => Fin.last m ≤ l) = {Fin.last m} := by
                    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun h => le_antisymm (Fin.le_last l) h, fun h => h ▸ le_rfl⟩
                  rw [hfilt, Finset.sum_singleton]; simp [d']
                rw [hlt_sum, hge_sum]
                have harg : A * N₁ + a + k * (∑ l : Fin m, d l) + i * (D * N₁) =
                    (A + i * D) * N₁ + F := by dsimp [F]; ring
                rw [harg, hblock_eq i hi F hfocus_lt]
                simp [col', cF]
              · -- j = j₀.castSucc: leg shifts inside block B_i identically to block B_0!
                have hlt_sum : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => l < j₀.castSucc), d' l =
                    ∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j₀), d l := by
                  have hfilt : Finset.univ.filter (fun l : Fin (m + 1) => l < j₀.castSucc) =
                      (Finset.univ.filter (fun l : Fin m => l < j₀)).image Fin.castSucc := by
                    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                    refine Fin.lastCases ?_ (fun l₀ => ?_) l
                    · simp [not_lt.mpr (Fin.le_last _)]
                    · constructor
                      · intro h; exact ⟨l₀, by simpa using h, rfl⟩
                      · rintro ⟨l₁, hl₁, heq⟩
                        have := Fin.castSucc_injective m heq
                        subst this; simpa using hl₁
                  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
                  simp [d']
                have hge_sum : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => j₀.castSucc ≤ l), d' l =
                    (∑ l ∈ Finset.univ.filter (fun l : Fin m => j₀ ≤ l), d l) + D * N₁ := by
                  have hfilt : Finset.univ.filter (fun l : Fin (m + 1) => j₀.castSucc ≤ l) =
                      insert (Fin.last m) ((Finset.univ.filter (fun l : Fin m => j₀ ≤ l)).image Fin.castSucc) := by
                    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
                    refine Fin.lastCases ?_ (fun l₀ => ?_) l
                    · simp [Fin.le_last]
                    · constructor
                      · intro h; right; exact ⟨l₀, by simpa using h, rfl⟩
                      · rintro (h | ⟨l₁, hl₁, heq⟩)
                        · exact absurd h (Fin.castSucc_ne_last l₀)
                        · have := Fin.castSucc_injective m heq; subst this; simpa using hl₁
                  have hnot : Fin.last m ∉ (Finset.univ.filter (fun l : Fin m => j₀ ≤ l)).image Fin.castSucc := by
                    simp [Fin.castSucc_ne_last]
                  rw [hfilt, Finset.sum_insert hnot,
                    Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
                  simp [d', add_comm]
                rw [hlt_sum, hge_sum]
                let u := a + k * (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j₀), d l) +
                    i * (∑ l ∈ Finset.univ.filter (fun l : Fin m => j₀ ≤ l), d l)
                have hu_lt : u < N₁ := by
                  have hsum_split : (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j₀), d l) +
                      (∑ l ∈ Finset.univ.filter (fun l : Fin m => j₀ ≤ l), d l) =
                      ∑ l : Fin m, d l := by
                    rw [← Finset.sum_union]
                    · congr 1; ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨fun _ => trivial, fun _ => lt_or_ge l j₀⟩
                    · rw [Finset.disjoint_left]; intro l h1 h2
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                      exact not_lt.mpr h2 h1
                  have hle1 : i * (∑ l ∈ Finset.univ.filter (fun l : Fin m => j₀ ≤ l), d l) ≤
                      k * (∑ l ∈ Finset.univ.filter (fun l : Fin m => j₀ ≤ l), d l) :=
                    Nat.mul_le_mul_right _ (le_of_lt hi)
                  have hle2 : u ≤ F := by
                    dsimp [u, F]; nlinarith
                  omega
                have harg : A * N₁ + a + k * (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < j₀), d l) +
                    i * ((∑ l ∈ Finset.univ.filter (fun l : Fin m => j₀ ≤ l), d l) + D * N₁) =
                    (A + i * D) * N₁ + u := by dsimp [u]; ring
                rw [harg, hblock_eq i hi u hu_lt]
                simpa [col', u] using hfan_col j₀ i hi
    -- Take m = r + 1: an (r + 1)-fan is impossible in Fin r!
    intro r hr
    obtain ⟨N, hN_pos, hN⟩ := hfan r hr (r + 1)
    refine ⟨N, hN_pos, fun c => ?_⟩
    rcases hN c with hmono | ⟨_, _, col, _, _, hinj, _⟩
    · exact hmono
    · exfalso
      have := Fintype.card_le_of_injective col hinj
      simp at this

private def vdwScale (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | L + 1 => vdwScale W L * W L + 1

private theorem vdw_lower_bound :
    ∃ f : ℕ → ℕ, Works f ∧ Tendsto f atTop atTop := by
  -- For every L : ℕ, pick W L > 0 from vdw_exists L 2
  have hvdw2 : ∀ L : ℕ, ∃ W : ℕ, 0 < W ∧
      ∀ c : ℤ → Bool, ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ d < W ∧
        ∃ b : Bool, ∀ i : ℕ, i < L → c (a + (i : ℤ) * (d : ℤ)) = b := by
    intro L
    obtain ⟨N, hN_pos, hN⟩ := vdw_exists L 2 (by omega)
    refine ⟨N, hN_pos, fun c => ?_⟩
    let c_fin : ℕ → Fin 2 := fun n => if c (n : ℤ) then ⟨1, by omega⟩ else ⟨0, by omega⟩
    obtain ⟨a, d, hd_pos, hd_lt, _, hcol⟩ := hN c_fin
    refine ⟨(a : ℤ), d, hd_pos, hd_lt, c (a : ℤ), fun i hi => ?_⟩
    have hci := hcol i hi
    dsimp [c_fin] at hci
    cases h1 : c ((a : ℤ) + (i : ℤ) * (d : ℤ)) <;> cases h2 : c (a : ℤ) <;>
      simp [h1, h2] at hci ⊢
  choose W hW_pos hW using hvdw2
  -- Build strictly increasing scale sequence A = vdwScale W with A 0 = 1, A (L + 1) = A L * W L + 1
  let A : ℕ → ℕ := vdwScale W
  have hA_pos : ∀ L, 0 < A L := by
    intro L; induction L with
    | zero => simp [A, vdwScale]
    | succ L ih => change 0 < vdwScale W L * W L + 1; omega
  have hA_lt : ∀ L, A L < A (L + 1) := by
    intro L
    change vdwScale W L < vdwScale W L * W L + 1
    have h1 : vdwScale W L ≤ vdwScale W L * W L := Nat.le_mul_of_pos_right _ (hW_pos L)
    omega
  have hA_strict : StrictMono A := strictMono_nat_of_lt_succ hA_lt
  have hA_ge : ∀ L, L < A L := by
    intro L; induction L with
    | zero => simp [A, vdwScale]
    | succ L ih => have := hA_lt L; omega
  -- Define f(d) = largest L ≤ d with A L ≤ d (and 0 if d = 0)
  have hf_ne : ∀ d : ℕ, 1 ≤ d → ((Finset.range (d + 1)).filter (fun L => A L ≤ d)).Nonempty :=
    fun d hd => ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      change vdwScale W 0 ≤ d; simp [vdwScale]; omega⟩⟩
  let f : ℕ → ℕ := fun d =>
    if h : 1 ≤ d then
      ((Finset.range (d + 1)).filter (fun L => A L ≤ d)).max' (hf_ne d h)
    else 0
  have hf_eq : ∀ L d : ℕ, A L ≤ d → d < A (L + 1) → f d = L := by
    intro L d hle hlt
    have hd1 : 1 ≤ d := le_trans (hA_pos L) hle
    dsimp [f]; rw [dif_pos hd1]
    apply le_antisymm
    · apply Finset.max'_le
      intro L' hL'
      have hAL' : A L' ≤ d := (Finset.mem_filter.mp hL').2
      by_contra hgt
      have hge : L + 1 ≤ L' := not_le.mp hgt
      have := hA_strict.monotone hge
      omega
    · apply Finset.le_max'
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_lt_of_le (hA_ge L) (by omega), hle⟩
  have hf_ge : ∀ M d : ℕ, A M ≤ d → M ≤ f d := by
    intro M d hle
    have hd1 : 1 ≤ d := le_trans (hA_pos M) hle
    dsimp [f]; rw [dif_pos hd1]
    apply Finset.le_max'
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le (hA_ge M) (by omega), hle⟩
  refine ⟨f, ?_, ?_⟩
  · -- Works f: for any coloring c and any L, find d ∈ [A L, A (L+1)) with HasMonoAP c d (f d)
    intro c
    rw [Set.infinite_iff_exists_gt]
    intro N
    let L := N + 1
    obtain ⟨a, d₀, hd₀_pos, hd₀_lt, b, hb⟩ := hW L (fun z => c ((A L : ℤ) * z))
    let d := A L * d₀
    have hd_ge : A L ≤ d := Nat.le_mul_of_pos_right (A L) hd₀_pos
    have hd_lt : d < A (L + 1) := by
      change A L * d₀ < vdwScale W L * W L + 1
      have hmul : A L * d₀ < A L * W L := Nat.mul_lt_mul_of_pos_left hd₀_lt (hA_pos L)
      exact Nat.lt_succ_of_lt hmul
    have hd_gt : N < d := lt_of_lt_of_le (lt_trans (by omega : N < L) (hA_ge L)) hd_ge
    refine ⟨d, ⟨lt_of_lt_of_le (hA_pos L) hd_ge, ?_⟩, hd_gt⟩
    rw [hf_eq L d hd_ge hd_lt]
    refine ⟨(A L : ℤ) * a, b, fun i hi => ?_⟩
    have hbi := hb i hi
    have harg : (A L : ℤ) * (a + (i : ℤ) * (d₀ : ℤ)) = (A L : ℤ) * a + (i : ℤ) * (d : ℤ) := by
      dsimp [d]; push_cast; ring
    rwa [harg] at hbi
  · -- Tendsto f atTop atTop
    rw [Filter.tendsto_atTop_atTop]
    intro M
    exact ⟨A M, fun d hd => hf_ge M d hd⟩

end VdWLower

end Erdos187Proof

theorem OMA.solution : type_of% @OMA.S_erdos_187.main :=
  ⟨Erdos187Proof.beck_upper_bound, Erdos187Proof.vdw_lower_bound⟩
