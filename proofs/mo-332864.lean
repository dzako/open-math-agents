import OMAStatements.S_mo_332864
import Mathlib

namespace OMAH332864
open Polynomial Finset

theorem qid (p : ℕ) (hp : 1 ≤ p) :
    ∑ i ∈ range (p + 1), _root_.bernoulli i * ((p + 1).choose i : ℚ) / (p + 1) / (((p + 1 - i : ℕ) : ℚ) + 1)
      = -(bernoulli' (p + 1)) / ((p : ℚ) + 1) := by
  have hs := _root_.sum_bernoulli (p + 2)
  rw [if_neg (by omega), sum_range_succ] at hs
  have hb : _root_.bernoulli (p + 1) = bernoulli' (p + 1) := bernoulli_eq_bernoulli'_of_ne_one (by omega)
  have hterm : ∀ i ∈ range (p + 1), _root_.bernoulli i * ((p + 1).choose i : ℚ) / (p + 1) / (((p + 1 - i : ℕ) : ℚ) + 1)
      = ((p + 2).choose i : ℚ) * _root_.bernoulli i / ((p + 1) * (p + 2)) := by
    intro i hi
    have hi' : i ≤ p + 1 := by simp at hi; omega
    have hc := Nat.choose_mul_succ_eq (p + 1) i
    have hc' : ((p + 1).choose i : ℚ) * ((p : ℚ) + 2) = ((p + 2).choose i : ℚ) * (((p + 1 - i : ℕ) : ℚ) + 1) := by
      have : (p + 1 + 1 - i) = (p + 1 - i) + 1 := by omega
      rw [this] at hc
      exact_mod_cast hc
    have h1 : (((p + 1 - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((p : ℚ) + 1) ≠ 0 := by positivity
    have h3 : ((p : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    linear_combination (_root_.bernoulli i) * hc'
  rw [sum_congr rfl hterm, ← sum_div]
  have hc2 : ((p + 2).choose (p + 1) : ℚ) = (p : ℚ) + 2 := by
    rw [show p + 2 = (p + 1) + 1 by ring, Nat.choose_succ_self_right]; push_cast; ring
  rw [hc2] at hs
  have : ∑ x ∈ range (p + 1), ((p + 2).choose x : ℚ) * _root_.bernoulli x = -(((p : ℚ) + 2) * _root_.bernoulli (p + 1)) := by
    linear_combination hs
  rw [this, hb]
  have h2 : ((p : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ((p : ℚ) + 2) ≠ 0 := by positivity
  field_simp

end OMAH332864

open Polynomial Finset OMAH332864 in
theorem OMA.solution : type_of% @OMA.S_mo_332864.main := by
  intro p q hq
  have inf : ∀ F : ℝ[X], (∀ n : ℕ, 1 ≤ n → F.eval (n : ℝ) = ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ p) → q = F := by
    intro F hF
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) ?_ ?_
    · intro a b h; simpa using h
    · intro n
      simp only [Set.mem_setOf_eq]
      rw [hq (n + 1) (by omega), hF (n + 1) (by omega)]
  rcases Nat.eq_zero_or_pos p with h0 | hp
  · subst h0
    have : q = X - C 1 := by
      apply inf
      intro n hn
      simp only [pow_zero, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, eval_sub, eval_X, eval_C]
      rw [Nat.cast_sub hn]; simp
    rw [this]
    simp [bernoulli'_one]
    norm_num
  · let F : ℝ[X] := ∑ i ∈ range (p + 1),
      C ((_root_.bernoulli i : ℝ) * ((p + 1).choose i : ℝ) / (p + 1)) * X ^ (p + 1 - i)
    have hF : q = F := by
      apply inf
      intro n hn
      have h1 : ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ p = ∑ k ∈ range n, (k : ℝ) ^ p := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
        simp [zero_pow (by omega : p ≠ 0)]
      rw [h1]
      have h2 := sum_range_pow n p
      have h3 : ((∑ k ∈ range n, (k : ℚ) ^ p : ℚ) : ℝ) = ((∑ i ∈ range (p + 1), _root_.bernoulli i * ((p + 1).choose i) * (n : ℚ) ^ (p + 1 - i) / (p + 1) : ℚ) : ℝ) := by
        rw [h2]
      push_cast at h3
      rw [h3]
      simp only [F, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hF]
    simp only [F, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    rw [intervalIntegral.integral_finset_sum (fun i _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have := qid p hp
    have h4 : ((∑ i ∈ range (p + 1), _root_.bernoulli i * ((p + 1).choose i : ℚ) / (p + 1) / (((p + 1 - i : ℕ) : ℚ) + 1) : ℚ) : ℝ)
        = ((-(bernoulli' (p + 1)) / ((p : ℚ) + 1) : ℚ) : ℝ) := by rw [this]
    push_cast at h4
    rw [← h4]
    refine sum_congr rfl fun i _ => ?_
    ring
