import OMAStatements.S_mo_178694
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_178694.Proof

open Multiset Filter Topology
open scoped BigOperators

/-! ### Part 1: Trivial case `B < C` -/

section SmallB

private lemma kernel_eq_zero_of_lt {N C B : ℕ} (hBC : B < C) (s t : State N C B) :
    kernel s t = 0 := by
  have hsum : t.val.sum = B := (Finset.mem_filter.mp t.property).2
  have hnot : C ∉ t.val := by
    intro hC
    have hle : C ≤ t.val.sum := Multiset.le_sum_of_mem hC
    omega
  simp [kernel, weight, hnot]

end SmallB

/-! ### Part 2: Combinatorics of `configurations`, `ways`, `total`, and `kernel` -/

section KernelCombinatorics

private lemma mem_configurations (n C : ℕ) (s : Multiset ℕ) :
    s ∈ configurations n C ↔ s.card = n ∧ ∀ x ∈ s, x ≤ C := by
  induction n generalizing s with
  | zero =>
    simp only [configurations, Finset.mem_singleton, Multiset.card_eq_zero]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact h
  | succ n ih =>
    simp only [configurations, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rw [ih] at ht
      refine ⟨by simp [ht.1], fun x hx => ?_⟩
      rcases Multiset.mem_cons.mp hx with rfl | hxt
      · omega
      · exact ht.2 x hxt
    · rintro ⟨hcard, hle⟩
      have hne : s ≠ 0 := by
        intro h0; subst h0; simp at hcard
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      refine ⟨a, Nat.lt_succ_of_le (hle a ha), s.erase a, ?_, Multiset.cons_erase ha⟩
      rw [ih]
      refine ⟨?_, fun x hx => hle x (Multiset.mem_of_mem_erase hx)⟩
      rw [Multiset.card_erase_of_mem ha, hcard]
      rfl

private lemma mem_states (N C B : ℕ) (s : Multiset ℕ) :
    s ∈ states N C B ↔ s.card = N + 1 ∧ (∀ x ∈ s, x ≤ C) ∧ s.sum = B := by
  simp only [states, Finset.mem_filter, mem_configurations, and_assoc]

private lemma sort_cons_minimum_donors {N : ℕ} {s : Multiset ℕ} (hcard : s.card = N + 1) :
    s.sort (· ≤ ·) = minimum s :: donors s := by
  have hlen : (s.sort (· ≤ ·)).length = N + 1 := by
    rw [Multiset.length_sort, hcard]
  cases h : s.sort (· ≤ ·) with
  | nil => simp [h] at hlen
  | cons m ds =>
    simp [minimum, donors, h]

private lemma cons_minimum_donors_eq {N : ℕ} {s : Multiset ℕ} (hcard : s.card = N + 1) :
    (minimum s ::ₘ (donors s : Multiset ℕ)) = s := by
  have h1 : ((s.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = s := Multiset.sort_eq s (· ≤ ·)
  rw [sort_cons_minimum_donors hcard] at h1
  simpa using h1

private lemma donors_length {N : ℕ} {s : Multiset ℕ} (hcard : s.card = N + 1) :
    (donors s).length = N := by
  have hlen : (s.sort (· ≤ ·)).length = N + 1 := by rw [Multiset.length_sort, hcard]
  rw [sort_cons_minimum_donors hcard, List.length_cons] at hlen
  omega

private lemma donors_sum_add_minimum {N : ℕ} {s : Multiset ℕ} (hcard : s.card = N + 1) :
    (donors s).sum + minimum s = s.sum := by
  have h := congrArg Multiset.sum (cons_minimum_donors_eq hcard)
  simp only [Multiset.sum_cons, Multiset.sum_coe] at h
  omega

private lemma minimum_le_mem {N : ℕ} {s : Multiset ℕ} (hcard : s.card = N + 1)
    {x : ℕ} (hx : x ∈ s) : minimum s ≤ x := by
  have hsorted : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort s (· ≤ ·)
  rw [sort_cons_minimum_donors hcard, List.pairwise_cons] at hsorted
  rw [← cons_minimum_donors_eq hcard, Multiset.mem_cons] at hx
  rcases hx with rfl | hxd
  · exact le_rfl
  · exact hsorted.1 x (Multiset.mem_coe.mp hxd)

private lemma minimum_lt_C {N C B : ℕ} (hC : 0 < C) (hBNC : B ≤ N * C) (s : State N C B) :
    minimum s.val < C := by
  have hs := (mem_states N C B s.val).mp s.property
  have hle : (N + 1) * minimum s.val ≤ s.val.sum := by
    have h1 : s.val.card • minimum s.val ≤ s.val.sum :=
      Multiset.card_nsmul_le_sum fun x hx => minimum_le_mem hs.1 hx
    simpa [hs.1, smul_eq_mul] using h1
  rw [hs.2.2] at hle
  nlinarith

private lemma donors_le_C {N C B : ℕ} (s : State N C B) :
    ∀ x ∈ donors s.val, x ≤ C := by
  have hs := (mem_states N C B s.val).mp s.property
  intro x hx
  apply hs.2.1 x
  rw [← cons_minimum_donors_eq hs.1]
  exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)

private lemma sum_choose_range_eq (a b m : ℕ) :
    (∑ j ∈ Finset.range (a + 1), if j ≤ m then a.choose j * b.choose (m - j) else 0) =
      (a + b).choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a.choose i * b.choose j)]
  have h1 : (∑ j ∈ Finset.range (a + 1), if j ≤ m then a.choose j * b.choose (m - j) else 0) =
      ∑ j ∈ Finset.range (min a m + 1), a.choose j * b.choose (m - j) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (a + 1)).filter (· ≤ m) = Finset.range (min a m + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  have h2 : (∑ j ∈ Finset.range (m + 1), a.choose j * b.choose (m - j)) =
      ∑ j ∈ Finset.range (min a m + 1), a.choose j * b.choose (m - j) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnot
    simp only [Finset.mem_range] at hj hnot
    have hgt : a < j := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [h1, h2]

private lemma sum_ways_eq_choose (C : ℕ) : ∀ (as_ : List ℕ), (∀ a ∈ as_, a ≤ C) →
    ∀ m : ℕ, ∑ k ∈ (configurations as_.length C).filter (fun k => k.sum = m), ways as_ k =
      as_.sum.choose m
  | [], _, m => by
    cases m with
    | zero => simp [configurations, ways]
    | succ m =>
      have hemp : (configurations 0 C).filter (fun k => k.sum = m + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, configurations, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl
        simp
      simp [hemp]
  | a :: as_, hle, m => by
    have haC : a ≤ C := hle a (List.mem_cons_self ..)
    have hasC : ∀ x ∈ as_, x ≤ C := fun x hx => hle x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons, ways]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range (a + 1),
        (∑ k ∈ (configurations (as_.length + 1) C).filter (fun k => k.sum = m),
          if j ∈ k then a.choose j * ways as_ (k.erase j) else 0) =
        if j ≤ m then a.choose j * as_.sum.choose (m - j) else 0 := by
      intro j hj
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjC : j ≤ C := le_trans hja haC
      by_cases hjm : j ≤ m
      · simp only [hjm, ↓reduceIte]
        rw [← Finset.sum_filter, ← Finset.mul_sum, ← sum_ways_eq_choose C as_ hasC (m - j)]
        congr 1
        refine Finset.sum_bij (fun k _ => k.erase j) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, mem_configurations] at hk ⊢
          refine ⟨⟨?_, fun x hx => hk.1.1.2 x (Multiset.mem_of_mem_erase hx)⟩, ?_⟩
          · rw [Multiset.card_erase_of_mem hk.2, hk.1.1.1]; rfl
          · have hsum := Multiset.sum_cons j (k.erase j)
            rw [Multiset.cons_erase hk.2, hk.1.2] at hsum
            omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter] at hk₁ hk₂
          rw [← Multiset.cons_erase hk₁.2, ← Multiset.cons_erase hk₂.2, h]
        · intro k' hk'
          simp only [Finset.mem_filter, mem_configurations] at hk'
          refine ⟨j ::ₘ k', ?_, Multiset.erase_cons_head j k'⟩
          simp only [Finset.mem_filter, mem_configurations]
          refine ⟨⟨⟨by simp [hk'.1.1], fun x hx => ?_⟩, ?_⟩, Multiset.mem_cons_self j k'⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hxk'
            · exact hjC
            · exact hk'.1.2 x hxk'
          · simp only [Multiset.sum_cons, hk'.2]; omega
        · intro _ _; rfl
      · simp only [hjm, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter] at hk
        have hnot : j ∉ k := by
          intro hjk
          have := Multiset.le_sum_of_mem hjk
          omega
        simp [hnot]
    rw [Finset.sum_congr rfl hterm, sum_choose_range_eq]

private lemma total_eq_choose {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) :
    total s = (B - minimum s.val).choose (B - C) := by
  have hs := (mem_states N C B s.val).mp s.property
  unfold total weight
  rw [← Finset.sum_filter]
  have hbij : (∑ t ∈ Finset.univ.filter (fun t : State N C B => C ∈ t.val),
        ways (donors s.val) (t.val.erase C)) =
      ∑ k ∈ (configurations N C).filter (fun k => k.sum = B - C), ways (donors s.val) k := by
    refine Finset.sum_bij (fun t _ => t.val.erase C) ?_ ?_ ?_ ?_
    · intro t ht
      have htC : C ∈ t.val := (Finset.mem_filter.mp ht).2
      have hts := (mem_states N C B t.val).mp t.property
      simp only [Finset.mem_filter, mem_configurations]
      refine ⟨⟨?_, fun x hx => hts.2.1 x (Multiset.mem_of_mem_erase hx)⟩, ?_⟩
      · rw [Multiset.card_erase_of_mem htC, hts.1]; rfl
      · have hsum := Multiset.sum_cons C (t.val.erase C)
        rw [Multiset.cons_erase htC, hts.2.2] at hsum
        omega
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : C ∈ t₁.val := (Finset.mem_filter.mp ht₁).2
      have h2 : C ∈ t₂.val := (Finset.mem_filter.mp ht₂).2
      apply Subtype.ext
      rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, h]
    · intro k hk
      simp only [Finset.mem_filter, mem_configurations] at hk
      have hmem : (C ::ₘ k) ∈ states N C B := by
        rw [mem_states]
        refine ⟨by simp [hk.1.1], fun x hx => ?_, ?_⟩
        · rcases Multiset.mem_cons.mp hx with rfl | hxk
          · exact le_rfl
          · exact hk.1.2 x hxk
        · simp only [Multiset.sum_cons, hk.2]; omega
      refine ⟨⟨C ::ₘ k, hmem⟩, ?_, Multiset.erase_cons_head C k⟩
      simp
    · intro _ _; rfl
  rw [hbij]
  have hlen : (donors s.val).length = N := donors_length hs.1
  have hsum : (donors s.val).sum = B - minimum s.val := by
    have := donors_sum_add_minimum hs.1
    omega
  have hsw := sum_ways_eq_choose C (donors s.val) (donors_le_C s) (B - C)
  rw [hlen, hsum] at hsw
  exact hsw

private lemma total_pos {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBNC : B ≤ N * C)
    (s : State N C B) : 0 < total s := by
  rw [total_eq_choose hCB s]
  have hmin := minimum_lt_C hC hBNC s
  exact Nat.choose_pos (by omega)

private lemma prob_kernel {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBNC : B ≤ N * C)
    (s : State N C B) : UrnMix.prob (kernel s) := by
  refine ⟨fun t => by unfold kernel; positivity, ?_⟩
  unfold kernel
  have hpos : (0 : ℝ) < (total s : ℝ) := by exact_mod_cast total_pos hC hCB hBNC s
  rw [← Finset.sum_div, ← Nat.cast_sum]
  change (total s : ℝ) / (total s : ℝ) = 1
  exact div_self (ne_of_gt hpos)

private lemma kernel_ge_of_weight_pos {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBNC : B ≤ N * C)
    {s t : State N C B} (hw : 1 ≤ weight s t) :
    (1 : ℝ) / (2 : ℝ) ^ B ≤ kernel s t := by
  unfold kernel
  have htot_pos : (0 : ℝ) < (total s : ℝ) := by exact_mod_cast total_pos hC hCB hBNC s
  have htot_le : total s ≤ 2 ^ B := by
    rw [total_eq_choose hCB s]
    calc (B - minimum s.val).choose (B - C)
        ≤ ∑ k ∈ Finset.range (B - minimum s.val + 1), (B - minimum s.val).choose k := by
          have hmin := minimum_lt_C hC hBNC s
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (B - minimum s.val) := Nat.sum_range_choose (B - minimum s.val)
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (Nat.sub_le B _)
  have htot_leR : (total s : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast htot_le
  have hwR : (1 : ℝ) ≤ (weight s t : ℝ) := by exact_mod_cast hw
  calc (1 : ℝ) / (2 : ℝ) ^ B
      ≤ (1 : ℝ) / (total s : ℝ) :=
        one_div_le_one_div_of_le htot_pos htot_leR
    _ ≤ (weight s t : ℝ) / (total s : ℝ) :=
        div_le_div_of_nonneg_right hwR (le_of_lt htot_pos)

end KernelCombinatorics

/-! ### Part 3: Explicit `(B / C + 1)`-step path to `packed N C B` and Doeblin lower bound -/

section PackedMinorization

private lemma packed_mem_states {N C B : ℕ} (hC : 0 < C) (hBNC : B ≤ N * C) :
    packed N C B ∈ states N C B := by
  have hq : B / C ≤ N := Nat.div_le_of_le_mul (by linarith)
  rw [mem_states]
  refine ⟨?_, ?_, ?_⟩
  · simp only [packed, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]
    omega
  · intro x hx
    simp only [packed, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    · exact le_rfl
    · exact le_of_lt (Nat.mod_lt B hC)
    · exact Nat.zero_le C
  · simp only [packed, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate,
      smul_eq_mul, mul_zero, add_zero]
    have hdm := Nat.div_add_mod B C
    linarith

private lemma ways_pos_of_forall₂ : ∀ {as_ js : List ℕ},
    List.Forall₂ (· ≤ ·) js as_ → 1 ≤ ways as_ (js : Multiset ℕ)
  | [], [], _ => by simp [ways]
  | a :: as_, j :: js, h => by
    rcases List.forall₂_cons.mp h with ⟨hja, hrest⟩
    simp only [ways, ← Multiset.cons_coe]
    have hmem : j ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hja)
    have hterm : a.choose j * ways as_ (js : Multiset ℕ) ≤
        ∑ x ∈ Finset.range (a + 1),
          if x ∈ (j ::ₘ (js : Multiset ℕ)) then a.choose x * ways as_ ((j ::ₘ (js : Multiset ℕ)).erase x)
          else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun x => if x ∈ (j ::ₘ (js : Multiset ℕ)) then
          a.choose x * ways as_ ((j ::ₘ (js : Multiset ℕ)).erase x) else 0)
        (fun _ _ => Nat.zero_le _) hmem
      simpa using hsingle
    have hch : 1 ≤ a.choose j := Nat.choose_pos hja
    have hih : 1 ≤ ways as_ (js : Multiset ℕ) := ways_pos_of_forall₂ hrest
    have hmul : 1 ≤ a.choose j * ways as_ (js : Multiset ℕ) := Nat.mul_pos hch hih
    exact le_trans hmul hterm

private lemma count_mul_le_sum (C : ℕ) : ∀ (ds : List ℕ), ds.count C * C ≤ ds.sum
  | [] => by simp
  | a :: ds => by
    have ih := count_mul_le_sum C ds
    by_cases ha : C = a
    · subst ha
      simp only [List.count_cons_self, List.sum_cons]
      nlinarith
    · rw [List.count_cons_of_ne (Ne.symm ha)]
      simp only [List.sum_cons]
      omega

private lemma exists_sub_list_keep_C (C : ℕ) :
    ∀ (ds : List ℕ) (m target : ℕ),
      m ≤ ds.count C → m * C ≤ target → target ≤ ds.sum →
      ∃ js : List ℕ, List.Forall₂ (· ≤ ·) js ds ∧ js.sum = target ∧ m ≤ js.count C
  | [], m, target, hm, _, hts => by
    simp only [List.count_nil, List.sum_nil] at hm hts
    have hm0 : m = 0 := by omega
    have ht0 : target = 0 := by omega
    subst hm0; subst ht0
    exact ⟨[], List.Forall₂.nil, rfl, le_rfl⟩
  | a :: ds, m, target, hm, hmt, hts => by
    by_cases hkeep : C = a ∧ 0 < m
    · rcases hkeep with ⟨rfl, hmpos⟩
      simp only [List.count_cons_self, List.sum_cons] at hm hts
      have h1 : m - 1 ≤ ds.count C := by omega
      have h2 : (m - 1) * C ≤ target - C := by
        have hmul : (m - 1) * C + C = m * C := by
          calc (m - 1) * C + C = (m - 1 + 1) * C := by ring
            _ = m * C := by rw [Nat.sub_add_cancel hmpos]
        omega
      have h3 : target - C ≤ ds.sum := by omega
      obtain ⟨js, hfa, hsum, hcnt⟩ := exists_sub_list_keep_C C ds (m - 1) (target - C) h1 h2 h3
      refine ⟨C :: js, List.Forall₂.cons le_rfl hfa, ?_, ?_⟩
      · simp only [List.sum_cons, hsum]
        have : C ≤ target := by nlinarith
        omega
      · simp only [List.count_cons_self]
        omega
    · have hm_ds : m ≤ ds.count C := by
        by_cases ha : C = a
        · have hm0 : m = 0 := by omega
          omega
        · rw [List.count_cons_of_ne (Ne.symm ha)] at hm
          exact hm
      have hds_lb : m * C ≤ ds.sum := le_trans (Nat.mul_le_mul_right C hm_ds) (count_mul_le_sum C ds)
      let j := min a (target - m * C)
      have hja : j ≤ a := min_le_left _ _
      have hj_le_rem : j ≤ target - m * C := min_le_right _ _
      have h2 : m * C ≤ target - j := by omega
      have h3 : target - j ≤ ds.sum := by
        simp only [List.sum_cons] at hts
        by_cases hcmp : a ≤ target - m * C
        · have hj_eq : j = a := min_eq_left hcmp
          omega
        · have hj_eq : j = target - m * C := min_eq_right (by omega)
          omega
      obtain ⟨js, hfa, hsum, hcnt⟩ := exists_sub_list_keep_C C ds m (target - j) hm_ds h2 h3
      refine ⟨j :: js, List.Forall₂.cons hja hfa, ?_, ?_⟩
      · simp only [List.sum_cons, hsum]
        omega
      · exact le_trans hcnt (by simp [List.count_cons])

private lemma forall₂_zeros : ∀ (ds : List ℕ),
    List.Forall₂ (· ≤ ·) (List.replicate ds.length 0) ds
  | [] => List.Forall₂.nil
  | _ :: ds => List.Forall₂.cons (Nat.zero_le _) (forall₂_zeros ds)

private lemma exists_sub_list_packed (C r : ℕ) (hrC : r ≤ C) :
    ∀ (ds : List ℕ) (q : ℕ), 1 ≤ q → q ≤ ds.count C →
      ∃ js : List ℕ, List.Forall₂ (· ≤ ·) js ds ∧
        (js : Multiset ℕ) = Multiset.replicate (q - 1) C + (r ::ₘ Multiset.replicate (ds.length - q) 0)
  | [], q, hq1, hq => by simp at hq; omega
  | a :: ds, q, hq1, hq => by
    by_cases ha : C = a
    · subst ha
      simp only [List.count_cons_self] at hq
      by_cases hqeq : q = 1
      · subst hqeq
        refine ⟨r :: List.replicate ds.length 0, List.Forall₂.cons hrC (forall₂_zeros ds), ?_⟩
        simp only [← Multiset.cons_coe, Nat.sub_self, Multiset.replicate_zero, zero_add]
        rfl
      · have hq2 : 1 ≤ q - 1 := by omega
        have hq' : q - 1 ≤ ds.count C := by omega
        obtain ⟨js, hfa, hms⟩ := exists_sub_list_packed C r hrC ds (q - 1) hq2 hq'
        refine ⟨C :: js, List.Forall₂.cons le_rfl hfa, ?_⟩
        simp only [← Multiset.cons_coe, hms, List.length_cons]
        have hlen_sub : ds.length + 1 - q = ds.length - (q - 1) := by omega
        have hq_sub : q - 1 = (q - 1 - 1) + 1 := by omega
        rw [hlen_sub]
        conv_rhs => rw [hq_sub, Multiset.replicate_succ, Multiset.cons_add]
        rw [← hq_sub]
    · rw [List.count_cons_of_ne (Ne.symm ha)] at hq
      have hq_le_len : q ≤ ds.length := le_trans hq (List.count_le_length)
      obtain ⟨js, hfa, hms⟩ := exists_sub_list_packed C r hrC ds q hq1 hq
      refine ⟨0 :: js, List.Forall₂.cons (Nat.zero_le a) hfa, ?_⟩
      simp only [← Multiset.cons_coe, hms, List.length_cons]
      have hlen_sub : ds.length + 1 - q = (ds.length - q) + 1 := by omega
      rw [hlen_sub, Multiset.replicate_succ]
      rw [← Multiset.add_cons, Multiset.cons_swap]

private lemma step_add_full {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBNC : B ≤ N * C)
    (s : State N C B) {m : ℕ} (hm : m < B / C) (hcnt : m ≤ s.val.count C) :
    ∃ t : State N C B, 1 ≤ weight s t ∧ m + 1 ≤ t.val.count C := by
  have hs := (mem_states N C B s.val).mp s.property
  have hmin : minimum s.val < C := minimum_lt_C hC hBNC s
  have hds_cnt : m ≤ (donors s.val).count C := by
    have heq := congrArg (Multiset.count C) (cons_minimum_donors_eq hs.1)
    rw [Multiset.count_cons_of_ne (Ne.symm (ne_of_lt hmin)), Multiset.coe_count] at heq
    omega
  have hmC : m * C ≤ B - C := by
    have h1 : (m + 1) * C ≤ (B / C) * C := Nat.mul_le_mul_right C hm
    have h2 : (B / C) * C ≤ B := Nat.div_mul_le_self B C
    have h3 : (m + 1) * C = m * C + C := by ring
    omega
  have hBC_le : B - C ≤ (donors s.val).sum := by
    have hsum := donors_sum_add_minimum hs.1
    omega
  obtain ⟨js, hfa, hsum_js, hcnt_js⟩ :=
    exists_sub_list_keep_C C (donors s.val) m (B - C) hds_cnt hmC hBC_le
  have hjs_len : js.length = N := by
    rw [List.Forall₂.length_eq hfa, donors_length hs.1]
  have hjs_le : ∀ x ∈ js, x ≤ C := by
    have hall : ∀ (u v : List ℕ), List.Forall₂ (· ≤ ·) u v → (∀ y ∈ v, y ≤ C) → ∀ x ∈ u, x ≤ C := by
      intro u v huv hv
      induction huv with
      | nil => intro _ hx; simp at hx
      | cons hxy _ ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact le_trans hxy (hv _ (List.mem_cons_self ..))
        · exact ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)) x hxt
    exact hall js (donors s.val) hfa (donors_le_C s)
  have ht_mem : (C ::ₘ (js : Multiset ℕ)) ∈ states N C B := by
    rw [mem_states]
    refine ⟨by simp [hjs_len], fun x hx => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hx with rfl | hxj
      · exact le_rfl
      · exact hjs_le x (Multiset.mem_coe.mp hxj)
    · simp only [Multiset.sum_cons, Multiset.sum_coe, hsum_js]; omega
  refine ⟨⟨C ::ₘ (js : Multiset ℕ), ht_mem⟩, ?_, ?_⟩
  · unfold weight
    simp only [Multiset.mem_cons_self, ↓reduceIte, Multiset.erase_cons_head]
    exact ways_pos_of_forall₂ hfa
  · simp only [Multiset.count_cons_self, Multiset.coe_count]
    omega

private lemma step_to_packed {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBNC : B ≤ N * C)
    (s : State N C B) (hcnt : B / C ≤ s.val.count C) :
    1 ≤ weight s ⟨packed N C B, packed_mem_states hC hBNC⟩ := by
  have hs := (mem_states N C B s.val).mp s.property
  have hmin : minimum s.val < C := minimum_lt_C hC hBNC s
  have hds_cnt : B / C ≤ (donors s.val).count C := by
    have heq := congrArg (Multiset.count C) (cons_minimum_donors_eq hs.1)
    rw [Multiset.count_cons_of_ne (Ne.symm (ne_of_lt hmin)), Multiset.coe_count] at heq
    omega
  have hq1 : 1 ≤ B / C := Nat.div_pos hCB hC
  have hrC : B % C ≤ C := le_of_lt (Nat.mod_lt B hC)
  obtain ⟨js, hfa, hms⟩ := exists_sub_list_packed C (B % C) hrC (donors s.val) (B / C) hq1 hds_cnt
  have hlen : (donors s.val).length = N := donors_length hs.1
  rw [hlen] at hms
  have hpack_eq : packed N C B = C ::ₘ (js : Multiset ℕ) := by
    unfold packed
    rw [hms]
    have hq_succ : B / C = (B / C - 1) + 1 := by omega
    conv_lhs => rw [hq_succ, Multiset.replicate_succ, Multiset.cons_add]
    rw [← hq_succ]
  unfold weight
  simp only [hpack_eq, Multiset.mem_cons_self, ↓reduceIte, Multiset.erase_cons_head]
  exact ways_pos_of_forall₂ hfa

end PackedMinorization

/-! ### Part 4: Generic Doeblin contraction and finite Markov chain ergodic theorem -/

section Doeblin

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma power_zero (K : V → V → ℝ) (x y : V) :
    UrnMix.power K 0 x y = if x = y then 1 else 0 := rfl

private lemma power_succ_left (K : V → V → ℝ) (n : ℕ) (x y : V) :
    UrnMix.power K (n + 1) x y = ∑ z, K x z * UrnMix.power K n z y := by
  unfold UrnMix.power
  rw [Function.iterate_succ_apply']
  rfl

private lemma step_iterate_eq_sum_power (K : V → V → ℝ) (n : ℕ) (f : V → ℝ) (x : V) :
    (UrnMix.step K)^[n] f x = ∑ y, UrnMix.power K n x y * f y := by
  induction n generalizing x with
  | zero =>
    simp [power_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', UrnMix.step]
    have h1 : ∑ z, K x z * (UrnMix.step K)^[n] f z =
        ∑ z, ∑ y, K x z * UrnMix.power K n z y * f y := by
      apply Finset.sum_congr rfl
      intro z _
      rw [ih z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [power_succ_left, Finset.sum_mul]

private lemma power_add (K : V → V → ℝ) (m n : ℕ) (x z : V) :
    UrnMix.power K (m + n) x z = ∑ y, UrnMix.power K m x y * UrnMix.power K n y z := by
  unfold UrnMix.power
  rw [Function.iterate_add_apply]
  exact step_iterate_eq_sum_power K m _ x

private lemma power_nonneg {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    (n : ℕ) (x y : V) : 0 ≤ UrnMix.power K n x y := by
  induction n generalizing x with
  | zero =>
    rw [power_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [power_succ_left]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ((hK x).1 z) (ih z)

private lemma prob_power {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    (n : ℕ) (x : V) : UrnMix.prob (UrnMix.power K n x) := by
  refine ⟨fun y => power_nonneg hK n x y, ?_⟩
  induction n generalizing x with
  | zero => simp [power_zero]
  | succ n ih =>
    have h1 : ∑ y, UrnMix.power K (n + 1) x y = ∑ z, K x z * ∑ y, UrnMix.power K n z y := by
      simp_rw [power_succ_left]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
    rw [h1]
    simp_rw [ih, mul_one]
    exact (hK x).2

private lemma power_step_ge {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    {m : ℕ} {x y z : V} :
    UrnMix.power K m x y * K y z ≤ UrnMix.power K (m + 1) x z := by
  rw [power_add]
  have h1 : K y z = UrnMix.power K 1 y z := by
    rw [power_succ_left]
    simp [power_zero]
  rw [h1]
  exact Finset.single_le_sum (fun u _ => mul_nonneg (power_nonneg hK m x u) (power_nonneg hK 1 u z))
    (Finset.mem_univ y)

private lemma step_le_bound {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    {f : V → ℝ} {L U : ℝ} (hLU : ∀ x, L ≤ f x ∧ f x ≤ U) (n : ℕ) (x : V) :
    L ≤ (UrnMix.step K)^[n] f x ∧ (UrnMix.step K)^[n] f x ≤ U := by
  rw [step_iterate_eq_sum_power]
  have hp := prob_power hK n x
  constructor
  · calc L = ∑ y, UrnMix.power K n x y * L := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ ∑ y, UrnMix.power K n x y * f y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hLU y).1 (hp.1 y)
  · calc ∑ y, UrnMix.power K n x y * f y
        ≤ ∑ y, UrnMix.power K n x y * U :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hLU y).2 (hp.1 y)
      _ = U := by rw [← Finset.sum_mul, hp.2, one_mul]

private lemma doeblin_block_osc [Nonempty V] {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    {m : ℕ} {a : V} {α : ℝ} (hα : ∀ s, α ≤ UrnMix.power K m s a)
    {f : V → ℝ} {D : ℝ} (hD : ∀ u v, |f u - f v| ≤ D) :
    ∀ s₁ s₂, |(UrnMix.step K)^[m] f s₁ - (UrnMix.step K)^[m] f s₂| ≤ (1 - α) * D := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨uMax, _, huMax⟩ := Finset.exists_max_image Finset.univ f hne
  obtain ⟨uMin, _, huMin⟩ := Finset.exists_min_image Finset.univ f hne
  have hbd : ∀ s, α * f a + (1 - α) * f uMin ≤ (UrnMix.step K)^[m] f s ∧
      (UrnMix.step K)^[m] f s ≤ α * f a + (1 - α) * f uMax := by
    intro s
    rw [step_iterate_eq_sum_power]
    let w : V → ℝ := fun z => UrnMix.power K m s z - if z = a then α else 0
    have hw_nn : ∀ z, 0 ≤ w z := by
      intro z
      dsimp only [w]
      split_ifs with hz
      · subst hz; linarith [hα s]
      · linarith [power_nonneg hK m s z]
    have hw_sum : ∑ z, w z = 1 - α := by
      dsimp only [w]
      rw [Finset.sum_sub_distrib, (prob_power hK m s).2]
      simp
    have hrew : ∑ z, UrnMix.power K m s z * f z = α * f a + ∑ z, w z * f z := by
      have hsplit : ∑ z, w z * f z =
          (∑ z, UrnMix.power K m s z * f z) - ∑ z, (if z = a then α else 0) * f z := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z _
        dsimp only [w]; ring
      have hite : ∑ z, (if z = a then α else 0) * f z = α * f a := by
        simp
      linarith
    rw [hrew]
    constructor
    · have hlo : (1 - α) * f uMin ≤ ∑ z, w z * f z := by
        calc (1 - α) * f uMin = ∑ z, w z * f uMin := by rw [← Finset.sum_mul, hw_sum]
          _ ≤ ∑ z, w z * f z := Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (huMin z (Finset.mem_univ z)) (hw_nn z)
      linarith
    · have hhi : ∑ z, w z * f z ≤ (1 - α) * f uMax := by
        calc ∑ z, w z * f z ≤ ∑ z, w z * f uMax := Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (huMax z (Finset.mem_univ z)) (hw_nn z)
          _ = (1 - α) * f uMax := by rw [← Finset.sum_mul, hw_sum]
      linarith
  have hdiff_le : f uMax - f uMin ≤ D := by
    have := hD uMax uMin
    linarith [le_abs_self (f uMax - f uMin)]
  have h1α_nn : 0 ≤ 1 - α := by
    have hp := prob_power hK m a
    have hle1 : UrnMix.power K m a a ≤ 1 := by
      have := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ a)
      linarith [hp.2]
    linarith [hα a]
  intro s₁ s₂
  have h1 := hbd s₁
  have h2 := hbd s₂
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

private lemma doeblin_osc_iterate [Nonempty V] {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    {m : ℕ} {a : V} {α : ℝ} (hα : ∀ s, α ≤ UrnMix.power K m s a)
    {f : V → ℝ} {D : ℝ} (hD : ∀ u v, |f u - f v| ≤ D) :
    ∀ t r s₁ s₂, |(UrnMix.step K)^[m * t + r] f s₁ - (UrnMix.step K)^[m * t + r] f s₂| ≤
      (1 - α) ^ t * D := by
  have hstep_r : ∀ (g : V → ℝ) (E : ℝ), (∀ u v, |g u - g v| ≤ E) →
      ∀ r s₁ s₂, |(UrnMix.step K)^[r] g s₁ - (UrnMix.step K)^[r] g s₂| ≤ E := by
    intro g E hE r s₁ s₂
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    obtain ⟨uMax, _, huMax⟩ := Finset.exists_max_image Finset.univ g hne
    obtain ⟨uMin, _, huMin⟩ := Finset.exists_min_image Finset.univ g hne
    have h1 := step_le_bound hK (fun x => ⟨huMin x (Finset.mem_univ x), huMax x (Finset.mem_univ x)⟩) r s₁
    have h2 := step_le_bound hK (fun x => ⟨huMin x (Finset.mem_univ x), huMax x (Finset.mem_univ x)⟩) r s₂
    have hdiff := hE uMax uMin
    rw [abs_le]
    constructor <;> linarith [le_abs_self (g uMax - g uMin)]
  intro t
  induction t with
  | zero =>
    intro r s₁ s₂
    simp only [mul_zero, zero_add, pow_zero, one_mul]
    exact hstep_r f D hD r s₁ s₂
  | succ t ih =>
    intro r s₁ s₂
    have heq : m * (t + 1) + r = m + (m * t + r) := by ring
    rw [heq, Function.iterate_add_apply, pow_succ']
    have hinner : ∀ u v, |(UrnMix.step K)^[m * t + r] f u - (UrnMix.step K)^[m * t + r] f v| ≤
        (1 - α) ^ t * D := ih r
    have hblock := doeblin_block_osc hK hα hinner s₁ s₂
    linarith

private lemma doeblin_stationary [Nonempty V] {K : V → V → ℝ} (hK : ∀ x, UrnMix.prob (K x))
    {m : ℕ} (hm : 0 < m) {a : V} {α : ℝ} (hα_pos : 0 < α)
    (hα : ∀ s, α ≤ UrnMix.power K m s a) :
    ∃ p : V → ℝ, UrnMix.stationary K p ∧
      (∀ q, UrnMix.stationary K q → q = p) ∧
      ∀ f : V → ℝ, ∀ D : ℝ, (∀ u v, |f u - f v| ≤ D) →
        ∀ s t r, |(UrnMix.step K)^[m * t + r] f s - ∑ z, p z * f z| ≤ (1 - α) ^ t * D := by
  have h1α_lt : 1 - α < 1 := by linarith
  have h1α_nn : 0 ≤ 1 - α := by
    have hp := prob_power hK m a
    have hle1 : UrnMix.power K m a a ≤ 1 := by
      have := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ a)
      linarith [hp.2]
    linarith [hα a]
  have hpow_zero : Tendsto (fun t : ℕ => (1 - α) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1α_nn h1α_lt
  -- For any f with oscillation ≤ D, step^n f s is Cauchy uniformly in s
  have hcauchy : ∀ (f : V → ℝ) (D : ℝ), (∀ u v, |f u - f v| ≤ D) → 0 ≤ D →
      CauchySeq (fun n : ℕ => (UrnMix.step K)^[n] f a) := by
    intro f D hD hDnn
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun t : ℕ => (1 - α) ^ t * D) atTop (𝓝 0) := by
      simpa using hpow_zero.mul_const D
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨m * T, fun i hi j hj => ?_⟩
    -- Both step^i f a and step^j f a lie in [min_x step^{m*T} f x, max_x step^{m*T} f x]
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    let g := (UrnMix.step K)^[m * T] f
    obtain ⟨uMax, _, huMax⟩ := Finset.exists_max_image Finset.univ g hne
    obtain ⟨uMin, _, huMin⟩ := Finset.exists_min_image Finset.univ g hne
    have hgi : g uMin ≤ (UrnMix.step K)^[i] f a ∧ (UrnMix.step K)^[i] f a ≤ g uMax := by
      have hi' : i = (i - m * T) + m * T := by omega
      rw [hi', Function.iterate_add_apply]
      exact step_le_bound hK (fun x => ⟨huMin x (Finset.mem_univ x), huMax x (Finset.mem_univ x)⟩)
        (i - m * T) a
    have hgj : g uMin ≤ (UrnMix.step K)^[j] f a ∧ (UrnMix.step K)^[j] f a ≤ g uMax := by
      have hj' : j = (j - m * T) + m * T := by omega
      rw [hj', Function.iterate_add_apply]
      exact step_le_bound hK (fun x => ⟨huMin x (Finset.mem_univ x), huMax x (Finset.mem_univ x)⟩)
        (j - m * T) a
    have hosc : |g uMax - g uMin| ≤ (1 - α) ^ T * D := by
      simpa [g] using doeblin_osc_iterate hK hα hD T 0 uMax uMin
    have hTlt : (1 - α) ^ T * D < ε := by
      have := hT T le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg h1α_nn T) hDnn)] at this
      exact this
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_abs_self (g uMax - g uMin)]
  -- Extract limit p y = lim_{n → ∞} power K n a y
  have hex_lim : ∀ y : V, ∃ l : ℝ, Tendsto (fun n : ℕ => UrnMix.power K n a y) atTop (𝓝 l) := by
    intro y
    have hosc1 : ∀ u v : V, |(if u = y then (1 : ℝ) else 0) - (if v = y then 1 else 0)| ≤ 1 := by
      intro u v; split_ifs <;> norm_num
    exact cauchySeq_tendsto_of_complete (hcauchy (fun z => if z = y then 1 else 0) 1 hosc1 zero_le_one)
  let p : V → ℝ := fun y => (hex_lim y).choose
  have hp_lim : ∀ y : V, Tendsto (fun n : ℕ => UrnMix.power K n a y) atTop (𝓝 (p y)) :=
    fun y => (hex_lim y).choose_spec
  have hp_lim_all : ∀ s y : V, Tendsto (fun n : ℕ => UrnMix.power K n s y) atTop (𝓝 (p y)) := by
    intro s y
    have hosc1 : ∀ u v : V, |(if u = y then (1 : ℝ) else 0) - (if v = y then 1 else 0)| ≤ 1 := by
      intro u v; split_ifs <;> norm_num
    have hdiff0 : Tendsto (fun n : ℕ => UrnMix.power K n s y - UrnMix.power K n a y) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
      refine ⟨m * T, fun n hn => ?_⟩
      have hdiv : n = m * (n / m) + (n % m) := (Nat.div_add_mod n m).symm
      have hbd : |UrnMix.power K n s y - UrnMix.power K n a y| ≤ (1 - α) ^ (n / m) := by
        have h := doeblin_osc_iterate hK hα hosc1 (n / m) (n % m) s a
        rw [← hdiv, mul_one] at h
        exact h
      have hgeT : T ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by linarith)
      have hlt : (1 - α) ^ (n / m) < ε := by
        have := hT (n / m) hgeT
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h1α_nn _)] at this
        exact this
      rw [Real.dist_eq, sub_zero]
      linarith
    have hadd := hdiff0.add (hp_lim y)
    rw [zero_add] at hadd
    refine hadd.congr fun n => ?_
    ring
  have hp_prob : UrnMix.prob p := by
    refine ⟨fun y => ge_of_tendsto' (hp_lim y) fun n => power_nonneg hK n a y, ?_⟩
    have hsum : Tendsto (fun n : ℕ => ∑ y, UrnMix.power K n a y) atTop (𝓝 (∑ y, p y)) :=
      tendsto_finsetSum Finset.univ fun y _ => hp_lim y
    have hconst : Tendsto (fun n : ℕ => ∑ y, UrnMix.power K n a y) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun n => ((prob_power hK n a).2).symm
    exact tendsto_nhds_unique hsum hconst
  have hp_stat : UrnMix.stationary K p := by
    refine ⟨hp_prob, fun y => ?_⟩
    have hlhs : Tendsto (fun n : ℕ => ∑ x, UrnMix.power K n a x * K x y) atTop
        (𝓝 (∑ x, p x * K x y)) :=
      tendsto_finsetSum Finset.univ fun x _ => (hp_lim x).mul_const (K x y)
    have hrhs : Tendsto (fun n : ℕ => UrnMix.power K (n + 1) a y) atTop (𝓝 (p y)) :=
      (hp_lim y).comp (tendsto_add_atTop_nat 1)
    have heq : ∀ n, ∑ x, UrnMix.power K n a x * K x y = UrnMix.power K (n + 1) a y := by
      intro n
      rw [power_add]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      rw [power_succ_left]
      simp [power_zero]
    rw [show (fun n => ∑ x, UrnMix.power K n a x * K x y) = (fun n => UrnMix.power K (n + 1) a y) from
      funext heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hstat_iter : ∀ q, UrnMix.stationary K q → ∀ n y, ∑ x, q x * UrnMix.power K n x y = q y := by
    intro q hq n
    induction n with
    | zero =>
      intro y; simp [power_zero]
    | succ n ih =>
      intro y
      calc ∑ x, q x * UrnMix.power K (n + 1) x y
          = ∑ x, q x * ∑ z, K x z * UrnMix.power K n z y := by
            apply Finset.sum_congr rfl; intro x _; rw [power_succ_left]
        _ = ∑ z, (∑ x, q x * K x z) * UrnMix.power K n z y := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            apply Finset.sum_congr rfl; intro x _; ring
        _ = ∑ z, q z * UrnMix.power K n z y := by
            apply Finset.sum_congr rfl; intro z _; rw [hq.2 z]
        _ = q y := ih y
  have huniq : ∀ q, UrnMix.stationary K q → q = p := by
    intro q hq
    funext y
    have hlim : Tendsto (fun n : ℕ => ∑ x, q x * UrnMix.power K n x y) atTop
        (𝓝 (∑ x, q x * p y)) :=
      tendsto_finsetSum Finset.univ fun x _ => (hp_lim_all x y).const_mul (q x)
    have hconst : Tendsto (fun n : ℕ => ∑ x, q x * UrnMix.power K n x y) atTop (𝓝 (q y)) :=
      tendsto_const_nhds.congr fun n => (hstat_iter q hq n y).symm
    have heq := tendsto_nhds_unique hconst hlim
    rw [← Finset.sum_mul, hq.1.2, one_mul] at heq
    exact heq
  refine ⟨p, hp_stat, huniq, ?_⟩
  intro f D hD s t r
  have hinv : ∑ z, p z * (UrnMix.step K)^[m * t + r] f z = ∑ z, p z * f z := by
    calc ∑ z, p z * (UrnMix.step K)^[m * t + r] f z
        = ∑ z, p z * ∑ y, UrnMix.power K (m * t + r) z y * f y := by
          apply Finset.sum_congr rfl; intro z _; rw [step_iterate_eq_sum_power]
      _ = ∑ y, (∑ z, p z * UrnMix.power K (m * t + r) z y) * f y := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro z _; ring
      _ = ∑ y, p y * f y := by
          apply Finset.sum_congr rfl; intro y _; rw [hstat_iter p hp_stat (m * t + r) y]
  have hdiff : (UrnMix.step K)^[m * t + r] f s - ∑ z, p z * f z =
      ∑ z, p z * ((UrnMix.step K)^[m * t + r] f s - (UrnMix.step K)^[m * t + r] f z) := by
    rw [← hinv]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_prob.2, one_mul]
  rw [hdiff]
  calc |∑ z, p z * ((UrnMix.step K)^[m * t + r] f s - (UrnMix.step K)^[m * t + r] f z)|
      ≤ ∑ z, |p z * ((UrnMix.step K)^[m * t + r] f s - (UrnMix.step K)^[m * t + r] f z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, p z * |(UrnMix.step K)^[m * t + r] f s - (UrnMix.step K)^[m * t + r] f z| := by
        apply Finset.sum_congr rfl; intro z _; rw [abs_mul, abs_of_nonneg (hp_prob.1 z)]
    _ ≤ ∑ z, p z * ((1 - α) ^ t * D) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (doeblin_osc_iterate hK hα hD t r s z) (hp_prob.1 z)
    _ = (1 - α) ^ t * D := by rw [← Finset.sum_mul, hp_prob.2, one_mul]

end Doeblin

/-! ### Part 5: Assembly for `OMA.S_mo_178694.main` -/

section Assembly

private lemma power_packed_ge {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hBNC : B ≤ N * C)
    (s : State N C B) :
    blockMass C B ≤
      UrnMix.power kernel (B / C + 1) s ⟨packed N C B, packed_mem_states hC hBNC⟩ := by
  have hK : ∀ x : State N C B, UrnMix.prob (kernel x) := fun x => prob_kernel hC hCB hBNC x
  have hreach : ∀ k ≤ B / C, ∃ u : State N C B, k ≤ u.val.count C ∧
      ((1 : ℝ) / (2 : ℝ) ^ B) ^ k ≤ UrnMix.power kernel k s u := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s, Nat.zero_le _, by simp [power_zero]⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu_cnt, hu_pow⟩ := ih (by omega)
      obtain ⟨v, hv_wt, hv_cnt⟩ := step_add_full hC hCB hBNC u (by omega) hu_cnt
      have hv_ker : (1 : ℝ) / (2 : ℝ) ^ B ≤ kernel u v :=
        kernel_ge_of_weight_pos hC hCB hBNC hv_wt
      refine ⟨v, hv_cnt, ?_⟩
      rw [pow_succ]
      calc ((1 : ℝ) / (2 : ℝ) ^ B) ^ k * ((1 : ℝ) / (2 : ℝ) ^ B)
          ≤ UrnMix.power kernel k s u * kernel u v :=
            mul_le_mul hu_pow hv_ker (by positivity) (power_nonneg hK k s u)
        _ ≤ UrnMix.power kernel (k + 1) s v := power_step_ge hK
  obtain ⟨u, hu_cnt, hu_pow⟩ := hreach (B / C) le_rfl
  let a : State N C B := ⟨packed N C B, packed_mem_states hC hBNC⟩
  have hw : 1 ≤ weight u a := step_to_packed hC hCB hBNC u hu_cnt
  have hker : (1 : ℝ) / (2 : ℝ) ^ B ≤ kernel u a := kernel_ge_of_weight_pos hC hCB hBNC hw
  unfold blockMass
  rw [pow_succ]
  calc ((1 : ℝ) / (2 : ℝ) ^ B) ^ (B / C) * ((1 : ℝ) / (2 : ℝ) ^ B)
      ≤ UrnMix.power kernel (B / C) s u * kernel u a :=
        mul_le_mul hu_pow hker (by positivity) (power_nonneg hK (B / C) s u)
    _ ≤ UrnMix.power kernel (B / C + 1) s a := power_step_ge hK

private lemma main_proof : type_of% @OMA.S_mo_178694.main := by
  refine ⟨fun N C B hBC s t => kernel_eq_zero_of_lt hBC s t, ?_⟩
  intro N C B hC hCB hBNC
  have hK : ∀ s : State N C B, UrnMix.prob (kernel s) := fun s => prob_kernel hC hCB hBNC s
  let a : State N C B := ⟨packed N C B, packed_mem_states hC hBNC⟩
  have : Nonempty (State N C B) := ⟨a⟩
  have hα_pos : 0 < blockMass C B := by unfold blockMass; positivity
  have hα : ∀ s : State N C B, blockMass C B ≤ UrnMix.power kernel (B / C + 1) s a :=
    fun s => power_packed_ge hC hCB hBNC s
  obtain ⟨p, hp_stat, hp_uniq, hp_err⟩ :=
    doeblin_stationary hK (Nat.succ_pos (B / C)) hα_pos hα
  refine ⟨fun s => ⟨total_eq_choose hCB s, hK s⟩, ⟨a, rfl, hα⟩, p, hp_stat, hp_uniq, ?_, ?_, ?_⟩
  · -- Geometric error bound
    have hosc : ∀ u v : State N C B, |(minimum u.val : ℝ) - (minimum v.val : ℝ)| ≤ (C : ℝ) := by
      intro u v
      have hu : (minimum u.val : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast le_of_lt (minimum_lt_C hC hBNC u)
      have hv : (minimum v.val : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast le_of_lt (minimum_lt_C hC hBNC v)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (minimum u.val),
        Nat.cast_nonneg (α := ℝ) (minimum v.val)]
    intro s t r
    exact hp_err (fun z => (minimum z.val : ℝ)) (C : ℝ) hosc s t r
  · -- Convergence
    intro s
    have hosc : ∀ u v : State N C B, |(minimum u.val : ℝ) - (minimum v.val : ℝ)| ≤ (C : ℝ) := by
      intro u v
      have hu : (minimum u.val : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast le_of_lt (minimum_lt_C hC hBNC u)
      have hv : (minimum v.val : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast le_of_lt (minimum_lt_C hC hBNC v)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (minimum u.val),
        Nat.cast_nonneg (α := ℝ) (minimum v.val)]
    have h1α_nn : 0 ≤ 1 - blockMass C B := by
      have hp := prob_power hK (B / C + 1) a
      have hle1 : UrnMix.power kernel (B / C + 1) a a ≤ 1 := by
        have := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ a)
        linarith [hp.2]
      linarith [hα a]
    have h1α_lt : 1 - blockMass C B < 1 := by linarith
    have hpow0 : Tendsto (fun t : ℕ => (1 - blockMass C B) ^ t * (C : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1α_nn h1α_lt).mul_const (C : ℝ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
    refine ⟨(B / C + 1) * T, fun j hj => ?_⟩
    have hdiv : j = (B / C + 1) * (j / (B / C + 1)) + j % (B / C + 1) :=
      (Nat.div_add_mod j (B / C + 1)).symm
    have hbd := hp_err (fun z => (minimum z.val : ℝ)) (C : ℝ) hosc s
      (j / (B / C + 1)) (j % (B / C + 1))
    rw [← hdiv] at hbd
    have hgeT : T ≤ j / (B / C + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by linarith)
    have hlt := hT (j / (B / C + 1)) hgeT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    rw [Real.dist_eq]
    linarith
  · -- Interval certification bound over states containing a full urn C
    intro h L U hLU
    have hp_zero_of_notC : ∀ z : State N C B, C ∉ z.val → p z = 0 := by
      intro z hz
      rw [← hp_stat.2 z]
      apply Finset.sum_eq_zero
      intro x _
      simp [kernel, weight, hz]
    have hstat_iter : ∀ n y, ∑ x, p x * UrnMix.power kernel n x y = p y := by
      intro n
      induction n with
      | zero => intro y; simp [power_zero]
      | succ n ih =>
        intro y
        calc ∑ x, p x * UrnMix.power kernel (n + 1) x y
            = ∑ x, p x * ∑ z, kernel x z * UrnMix.power kernel n z y := by
              apply Finset.sum_congr rfl; intro x _; rw [power_succ_left]
          _ = ∑ z, (∑ x, p x * kernel x z) * UrnMix.power kernel n z y := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro z _
              apply Finset.sum_congr rfl; intro x _; ring
          _ = ∑ z, p z * UrnMix.power kernel n z y := by
              apply Finset.sum_congr rfl; intro z _; rw [hp_stat.2 z]
          _ = p y := ih y
    have hinv : ∑ z, p z * (UrnMix.step kernel)^[h] (fun x => (minimum x.val : ℝ)) z =
        ∑ z, p z * (minimum z.val : ℝ) := by
      calc ∑ z, p z * (UrnMix.step kernel)^[h] (fun x => (minimum x.val : ℝ)) z
          = ∑ z, p z * ∑ y, UrnMix.power kernel h z y * (minimum y.val : ℝ) := by
            apply Finset.sum_congr rfl; intro z _; rw [step_iterate_eq_sum_power]
        _ = ∑ y, (∑ z, p z * UrnMix.power kernel h z y) * (minimum y.val : ℝ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            apply Finset.sum_congr rfl; intro z _; ring
        _ = ∑ y, p y * (minimum y.val : ℝ) := by
            apply Finset.sum_congr rfl; intro y _; rw [hstat_iter h y]
    rw [← hinv]
    constructor
    · calc L = ∑ z, p z * L := by rw [← Finset.sum_mul, hp_stat.1.2, one_mul]
        _ ≤ ∑ z, p z * (UrnMix.step kernel)^[h] (fun x => (minimum x.val : ℝ)) z := by
            apply Finset.sum_le_sum
            intro z _
            by_cases hz : C ∈ z.val
            · exact mul_le_mul_of_nonneg_left (hLU z hz).1 (hp_stat.1.1 z)
            · simp [hp_zero_of_notC z hz]
    · calc ∑ z, p z * (UrnMix.step kernel)^[h] (fun x => (minimum x.val : ℝ)) z
          ≤ ∑ z, p z * U := by
            apply Finset.sum_le_sum
            intro z _
            by_cases hz : C ∈ z.val
            · exact mul_le_mul_of_nonneg_left (hLU z hz).2 (hp_stat.1.1 z)
            · simp [hp_zero_of_notC z hz]
        _ = U := by rw [← Finset.sum_mul, hp_stat.1.2, one_mul]

end Assembly

end OMA.S_mo_178694.Proof

theorem OMA.solution : type_of% @OMA.S_mo_178694.main :=
  OMA.S_mo_178694.Proof.main_proof
