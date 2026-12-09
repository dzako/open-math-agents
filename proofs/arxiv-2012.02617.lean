import OMAStatements.S_arxiv_2012_02617
import Mathlib

open OMA.S_arxiv_2012_02617 in
lemma pre_le_total {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : prefixSum c k ≤ ∑ j, c j := by
  unfold prefixSum
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

open OMA.S_arxiv_2012_02617 in
lemma conj_total {m n b : ℕ} (r : Fin m → ℕ) (hb : ∀ i, r i ≤ b) (k : ℕ) (hk : b ≤ k) :
    prefixSum (conjugate (n := n) r) k = ∑ j, conjugate (n := n) r j := by
  unfold prefixSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < k)]
  have : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < k), conjugate r j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    unfold conjugate
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have := hb i
    omega
  rw [this, add_zero]

open OMA.S_arxiv_2012_02617 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hb _ hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · rw [conj_total r hb k (by omega), ← hsum]
      exact pre_le_total c k
