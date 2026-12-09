import OMAStatements.S_oeis_a002627

open OMA.S_oeis_a002627 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002627.main := by
  have step (n : ℕ) : a (n + 1) = (n + 1) * a n + 1 := rfl
  refine ⟨?_, ?_⟩
  · rintro (_ | _ | n) hn <;> try omega
    simp [a]
    ring
  · let S (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial) * a k
    have sum_step (n : ℕ) : S (n + 1) = (n + 1) * S n + a (n + 1) := by
      unfold S
      rw [Finset.sum_Icc_succ_top (by omega), Nat.div_self (Nat.factorial_pos _), one_mul,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k hk => by
        rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial
          (Finset.mem_Icc.mp hk).2), mul_assoc]
    change ∀ n, a (n + 1) = a n + n.factorial + S n
    intro n
    induction n with
    | zero => simp [a, S]
    | succ n ih =>
      simp only [step (n + 1), Nat.factorial_succ, sum_step]
      calc
        (n + 1 + 1) * a (n + 1) + 1
            = (n + 1) * (a n + n.factorial + S n) + a (n + 1) + 1 := by
              rw [← ih]
              ring
        _ = a (n + 1) + (n + 1) * n.factorial + ((n + 1) * S n + a (n + 1)) := by
              rw [step n]
              ring
