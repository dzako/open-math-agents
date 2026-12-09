import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1
import Mathlib

private lemma geomSum_eq_div (a n : ℕ) (ha : 2 ≤ a) :
    (a ^ n - 1) / (a - 1) = ∑ i ∈ Finset.range n, a ^ i := by
  have h1 : (∑ i ∈ Finset.range n, a ^ i) * (a - 1) = a ^ n - 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.pow_succ]
      have hpos : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
      have hle : a ^ k ≤ a ^ k * a := Nat.le_mul_of_pos_right _ (by omega)
      have hmul : a ^ k * (a - 1) = a ^ k * a - a ^ k := Nat.mul_sub_one (a ^ k) a
      omega
  rw [← h1, Nat.mul_div_cancel _ (by omega)]

theorem OMA.solution : OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1 := by
  intro h p q hp hq hpq hmod h4 hr
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · rcases hq.eq_two_or_odd with rfl | hqodd
      · omega
      · exact absurd hqodd hmod
    · have := hp.two_le
      omega
  rw [geomSum_eq_div q p hq.two_le] at hr ⊢
  rw [geomSum_eq_div p q hp.two_le]
  exact h p q hp3 hp hq hpq hmod h4 hr
