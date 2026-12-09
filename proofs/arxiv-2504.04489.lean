import OMAStatements.S_arxiv_2504_04489
import Mathlib

namespace OMA.P_arxiv_2504_04489

open OMA.S_arxiv_2504_04489

lemma lin_eq (a : ℕ → ℤ) (k : ℕ) (q : ℤ) :
    ∑ i ∈ Finset.range k, (q + a i) = (k : ℤ) * q + partialSum a k := by
  unfold partialSum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma split_sum (a : ℕ → ℤ) {k m : ℕ} (h : k ≤ m) (q : ℤ) :
    shiftedPositive a m q = ∑ i ∈ Finset.range k, max 0 (q + a i)
      + ∑ i ∈ Finset.Ico k m, max 0 (q + a i) := by
  unfold shiftedPositive
  rw [Finset.sum_range_add_sum_Ico _ h]

lemma lower_bound (a : ℕ → ℤ) {k m : ℕ} (h : k ≤ m) (q : ℤ) :
    (k : ℤ) * q + partialSum a k ≤ shiftedPositive a m q := by
  rw [← lin_eq, split_sum a h]
  have h1 : ∑ i ∈ Finset.range k, (q + a i) ≤ ∑ i ∈ Finset.range k, max 0 (q + a i) :=
    Finset.sum_le_sum (fun i _ => le_max_right _ _)
  have h2 : 0 ≤ ∑ i ∈ Finset.Ico k m, max 0 (q + a i) :=
    Finset.sum_nonneg (fun i _ => le_max_left _ _)
  linarith

lemma exact_value (a : ℕ → ℤ) {k m : ℕ} (h : k ≤ m) (q : ℤ)
    (hlo : ∀ i, i < k → 0 ≤ q + a i) (hhi : ∀ i, k ≤ i → i < m → q + a i ≤ 0) :
    shiftedPositive a m q = (k : ℤ) * q + partialSum a k := by
  rw [← lin_eq, split_sum a h]
  have h1 : ∑ i ∈ Finset.range k, max 0 (q + a i) = ∑ i ∈ Finset.range k, (q + a i) :=
    Finset.sum_congr rfl (fun i hi => max_eq_right (hlo i (Finset.mem_range.mp hi)))
  have h2 : ∑ i ∈ Finset.Ico k m, max 0 (q + a i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact max_eq_left (hhi i hi.1 hi.2)
  rw [h1, h2, add_zero]

lemma cut_exists (a : ℕ → ℤ) (q : ℤ) : ∀ m : ℕ, decreasingOn a m →
    ∃ k, k ≤ m ∧ (∀ i, i < k → 0 ≤ q + a i) ∧ (∀ i, k ≤ i → i < m → q + a i ≤ 0) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hd
    have hd' : decreasingOn a m := fun i j hij hj => hd i j hij (Nat.lt_succ_of_lt hj)
    obtain ⟨k, hk, hlo, hhi⟩ := ih hd'
    by_cases hm : q + a m ≤ 0
    · refine ⟨k, Nat.le_succ_of_le hk, hlo, ?_⟩
      intro i hki hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact hhi i hki h
      · subst h; exact hm
    · rw [not_le] at hm
      refine ⟨m + 1, le_refl _, ?_, fun i h1 h2 => absurd h2 (not_lt.mpr h1)⟩
      intro i hi
      have := hd i m (Nat.lt_succ_iff.mp hi) (Nat.lt_succ_self m)
      linarith

theorem solution_main : type_of% @OMA.S_arxiv_2504_04489.main := by
  intro n μ nu hμ hν htot
  constructor
  · intro hdom q
    obtain ⟨k, hk, hlo, hhi⟩ := cut_exists μ q (n + 1) hμ
    rw [exact_value μ hk q hlo hhi]
    have := lower_bound nu hk q
    have := hdom k hk
    linarith
  · intro hS k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with h | h
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp h
      have hlo : ∀ i, i < k → 0 ≤ -nu k + nu i := by
        intro i hi
        have := hν i k hi.le (Nat.lt_succ_of_le hkn)
        linarith
      have hhi : ∀ i, k ≤ i → i < n + 1 → -nu k + nu i ≤ 0 := by
        intro i h1 h2
        have := hν k i h1 h2
        linarith
      have e := exact_value nu (Nat.le_succ_of_le hkn) (-nu k) hlo hhi
      have l := lower_bound μ (Nat.le_succ_of_le hkn) (-nu k)
      have s := hS (-nu k)
      linarith
    · rw [h, htot]

end OMA.P_arxiv_2504_04489

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main :=
  OMA.P_arxiv_2504_04489.solution_main
