import OMAStatements.S_arxiv_2411_09113

namespace OMA.S_arxiv_2411_09113_Proof

private lemma sum_range_nat_cast (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (j : ℝ) ≤ (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    nlinarith

private theorem gronwall_main (a b : ℕ → ℝ) (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : 0 ≤ c) (hbm : Monotone b)
    (hrec : ∀ k, a k ^ 2 ≤ b k ^ 2 + c * ∑ j ∈ Finset.range k, a j) :
    ∀ k, a k ≤ b k + c * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hsum : ∑ j ∈ Finset.range k, a j ≤
        ∑ j ∈ Finset.range k, (b k + c * (j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have h1 : a j ≤ b j + c * (j : ℝ) := ih j hjk
      have h2 : b j ≤ b k := hbm (le_of_lt hjk)
      linarith
    have hsum_eval : ∑ j ∈ Finset.range k, (b k + c * (j : ℝ)) =
        (k : ℝ) * b k + c * ∑ j ∈ Finset.range k, (j : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hquad := sum_range_nat_cast k
    have hsq : a k ^ 2 ≤ (b k + c * (k : ℝ)) ^ 2 := by
      have h1 := hrec k
      have h2 : c * ∑ j ∈ Finset.range k, a j ≤
          c * ((k : ℝ) * b k + c * ∑ j ∈ Finset.range k, (j : ℝ)) := by
        rw [← hsum_eval]
        exact mul_le_mul_of_nonneg_left hsum hc
      have h3 : c ^ 2 * ∑ j ∈ Finset.range k, (j : ℝ) ≤ c ^ 2 * (k : ℝ) ^ 2 := by
        have : ∑ j ∈ Finset.range k, (j : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hnn : 0 ≤ ∑ j ∈ Finset.range k, (j : ℝ) :=
            Finset.sum_nonneg (fun j _ => Nat.cast_nonneg j)
          linarith
        exact mul_le_mul_of_nonneg_left this (sq_nonneg c)
      have hck : 0 ≤ c * (k : ℝ) * b k := by
        exact mul_nonneg (mul_nonneg hc (Nat.cast_nonneg k)) (hb k)
      nlinarith
    have hrhs_nn : 0 ≤ b k + c * (k : ℝ) := by
      exact add_nonneg (hb k) (mul_nonneg hc (Nat.cast_nonneg k))
    nlinarith [ha k]

end OMA.S_arxiv_2411_09113_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main :=
  OMA.S_arxiv_2411_09113_Proof.gronwall_main
