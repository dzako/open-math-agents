import OMAStatements.S_mo_447278
import Mathlib

namespace P447278

open Finset

def bl : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => bl n ++ [1 - ∑ k ∈ range (n + 1),
      (((n + 1).choose k : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) - (k : ℚ) + 1) * (bl n).getD k 0]

lemma bl_len (n : ℕ) : (bl n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bl, ih]

lemma bl_get (n : ℕ) : ∀ k ≤ n, (bl n).getD k 0 = bernoulli' k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [bl, bernoulli'_zero]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · rw [bl, List.getD_append _ _ _ _ (by rw [bl_len]; exact hlt)]
      exact ih k (by omega)
    · have hk' : k = n + 1 := by omega
      subst hk'
      rw [bl, List.getD_append_right _ _ _ _ (by rw [bl_len]), bl_len, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [bernoulli'_def (n + 1)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (by simp at hj; omega)]

lemma table : ∀ n < 31, (bl 30).getD n 0 =
    ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (OMA.S_mo_447278.T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  decide +kernel

end P447278

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  rw [← P447278.bl_get 30 n hn]
  exact P447278.table n (by omega)
