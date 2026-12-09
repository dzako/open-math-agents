import OMAReductions.R_oeis_a223732_R1_H2_R1_H2_R1

-- Step oeis-a223732.R1.H2.R1.H2.R1.H1
-- Credit: @shingokmg
open OMA.S_oeis_a223732 in
lemma oma_not_term (n a b c d e f : ℕ)
    (h1 : 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n ∧ Nat.gcd a (Nat.gcd b c) = 1)
    (h2 : 0 < d ∧ d ≤ e ∧ e ≤ f ∧ d ^ 2 + e ^ 2 + f ^ 2 = n ∧ Nat.gcd d (Nat.gcd e f) = 1)
    (hne : a ≠ d) : ¬ IsTerm n := by
  rintro ⟨_, h⟩
  obtain ⟨x, hx⟩ := Set.encard_eq_one.mp h
  have m1 : (a, b, c) ∈ reps n := h1
  have m2 : (d, e, f) ∈ reps n := h2
  rw [hx] at m1 m2
  have := m1.trans m2.symm
  simp only [Prod.mk.injEq] at this
  exact hne this.1

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n
  · exact oma_not_term _ 2 9 54 6 7 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 20 51 4 35 42 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 14 53 4 17 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 9 54 6 24 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 54 4 20 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 14 53 8 29 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 10 54 6 35 42 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 18 52 2 33 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 2 55 7 22 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 27 48 3 18 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 11 54 4 33 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 38 40 2 4 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 27 48 13 24 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 32 45 3 38 40 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 4 55 8 17 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 12 54 6 33 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 6 55 4 32 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 16 53 5 38 40 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 11 54 12 15 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 24 50 4 6 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 26 49 4 16 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 24 50 5 12 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 28 48 2 13 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 34 44 2 8 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 28 48 6 6 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 34 44 4 13 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 52 4 8 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 12 54 9 18 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 14 54 2 30 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 34 44 16 19 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 14 54 6 13 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 39 40 4 30 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 10 55 5 20 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 10 27 48 12 35 42 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 18 53 4 39 40 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 2 56 4 10 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 15 54 6 30 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 3 56 3 32 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 4 56 7 20 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 15 54 6 39 40 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 4 56 4 21 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 5 56 5 32 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 18 53 9 28 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 6 56 2 12 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 26 50 4 5 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 24 51 3 6 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 34 45 3 26 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 22 52 2 7 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 24 51 9 14 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 22 52 4 34 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 8 56 4 7 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 30 48 6 12 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 38 42 2 17 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 20 53 5 22 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 38 42 6 34 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 9 56 4 17 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 14 55 4 20 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 30 48 12 13 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 36 44 2 27 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 56 2 23 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 18 54 3 36 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 10 56 4 27 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 23 52 7 8 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 9 56 7 30 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 2 57 5 36 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 11 56 5 10 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 18 54 6 27 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 4 57 6 23 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 34 46 4 11 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 10 24 51 12 18 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 12 56 2 19 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 28 50 2 16 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 6 57 3 12 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 28 50 4 19 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 22 53 4 16 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 6 57 6 31 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 30 49 5 12 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 13 56 4 22 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 19 54 9 36 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 54 2 8 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 13 56 7 34 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 36 45 3 20 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 32 48 4 8 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 14 56 2 25 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 32 48 4 36 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 14 56 5 20 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 29 50 4 25 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 8 57 8 39 42 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 10 57 5 32 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 29 50 5 14 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 21 54 9 12 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 40 42 2 15 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 2 58 2 34 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 40 42 4 21 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 3 58 4 15 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 4 58 4 34 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 10 57 8 36 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 24 53 3 4 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 16 56 2 5 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 12 57 6 15 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 6 58 3 16 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 5 58 5 26 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 6 58 4 12 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 36 46 7 40 42 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 7 58 5 16 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 36 46 6 24 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 6 58 8 15 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 8 58 2 17 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 15 38 42 16 24 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 27 52 3 8 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 17 56 7 16 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 40 42 12 30 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 9 58 4 27 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 40 43 5 8 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 8 12 57 10 21 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 18 56 2 39 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 58 2 31 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 18 56 6 27 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 38 45 3 10 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 31 50 7 8 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 9 58 9 22 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 38 45 5 18 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 28 52 2 2 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 24 54 6 39 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 28 52 6 31 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 4 59 4 11 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 30 51 6 38 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 12 58 2 16 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 22 55 4 4 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 12 58 4 30 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 6 59 4 16 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 32 50 4 22 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 42 42 12 24 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 35 48 3 32 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 56 2 13 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 16 57 7 24 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 25 54 3 20 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 8 59 4 13 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 42 42 6 6 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 25 54 7 12 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 14 58 2 34 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 35 48 8 30 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 14 58 6 13 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 34 49 7 32 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 18 57 6 25 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 21 56 6 8 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 10 59 5 14 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 18 57 9 12 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 26 54 2 15 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 28 53 4 10 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 36 48 3 26 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 2 60 2 24 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 28 53 7 14 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 3 60 3 30 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 4 60 2 42 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 16 58 2 41 44 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 4 60 5 36 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 5 60 3 16 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 41 44 10 13 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 6 60 6 24 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 39 46 4 5 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 16 58 8 10 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 27 54 6 42 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 7 60 4 39 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 34 50 2 17 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 27 54 5 6 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 8 60 3 34 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 23 56 4 17 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 8 60 6 39 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 37 48 8 42 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 14 59 4 23 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 9 60 6 7 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 18 58 4 37 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 14 59 10 28 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 18 58 4 9 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 60 2 36 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 26 55 7 34 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 10 60 6 37 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 24 56 2 30 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 40 46 4 26 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 24 56 11 36 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 11 60 3 40 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 32 52 2 2 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 36 49 12 15 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 22 57 3 32 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 4 61 4 19 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 12 60 6 30 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 38 48 4 22 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 4 61 5 32 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 38 48 6 11 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 6 61 6 19 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 58 2 25 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 12 60 6 22 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 13 60 3 20 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 25 56 7 32 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 10 60 12 39 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 13 60 8 11 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 8 61 5 20 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 42 45 6 6 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 14 60 2 33 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 41 46 4 8 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 14 60 4 42 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 18 59 4 33 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 26 56 2 28 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 30 54 12 37 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 26 56 4 18 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 10 61 4 28 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 15 60 6 33 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 41 46 8 13 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 32 53 4 10 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 15 60 5 30 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 28 55 7 14 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 2 62 2 38 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 8 42 45 12 30 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 16 60 2 3 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 4 62 4 38 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 16 60 7 30 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 12 61 3 4 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 44 44 2 5 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 14 60 12 22 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 6 62 2 31 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 20 59 4 5 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 6 62 8 15 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 17 60 4 31 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 7 62 4 20 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 36 51 6 12 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 40 48 4 17 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 8 62 4 7 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 40 48 4 36 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 8 62 6 20 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 28 56 2 14 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 18 60 6 17 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 9 62 3 28 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 35 52 4 14 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 16 60 11 30 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 24 58 4 9 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 62 4 35 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 24 58 5 18 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 10 62 6 14 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 8 62 8 23 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 9 62 8 36 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 19 60 5 24 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 11 62 5 10 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 18 60 15 38 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 2 63 4 19 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 16 61 4 11 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 40 48 13 30 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 12 62 2 4 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 25 58 4 16 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 12 62 6 19 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 60 4 4 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 40 49 4 25 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 6 63 3 20 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 12 62 6 16 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 13 62 4 40 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 6 63 6 41 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 39 50 5 36 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 13 62 8 11 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 12 17 60 18 30 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 30 56 2 8 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 14 62 8 16 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 21 60 3 30 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 18 61 3 14 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 44 46 2 32 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 21 60 6 39 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 24 59 3 44 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 32 55 5 14 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 42 48 6 8 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 34 54 2 10 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 37 52 5 44 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 34 54 6 18 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 22 60 4 10 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 37 52 7 14 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 22 60 5 42 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 27 58 5 34 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 2 64 2 31 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 10 63 8 21 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 3 64 3 16 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 4 64 4 31 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 12 63 7 42 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 4 64 4 36 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 5 64 5 16 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 12 63 6 27 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 6 64 2 23 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 17 62 4 5 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 6 64 6 36 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 35 54 4 23 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 28 58 2 7 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 30 57 9 34 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 43 48 3 28 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 8 64 2 26 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 30 57 6 23 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 18 62 2 14 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 26 59 5 28 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 24 60 3 18 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 9 64 4 14 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 34 55 5 8 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 43 48 11 42 48 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 9 64 5 18 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 64 4 34 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 24 60 6 14 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 40 51 3 10 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 19 62 7 8 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 36 54 6 9 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 40 51 6 34 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 11 64 4 19 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 24 60 15 36 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 16 63 8 14 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 46 46 2 2 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 36 54 6 40 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 12 64 3 46 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 62 2 4 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 12 64 9 18 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 20 62 6 11 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 38 53 4 4 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 16 63 7 36 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 30 58 2 6 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 13 64 4 38 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 30 58 12 23 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 26 60 2 32 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 13 64 7 46 46 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 26 60 12 35 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 21 62 4 32 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 14 64 2 8 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 18 63 6 6 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 24 61 3 14 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 40 52 4 8 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 18 63 6 32 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 40 52 4 24 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 14 64 8 38 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 21 62 9 12 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 15 64 6 8 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 22 62 2 10 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 27 60 6 24 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 22 62 4 15 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 44 49 4 10 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 27 60 9 30 58 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 8 21 62 12 19 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 16 64 2 43 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 15 64 8 18 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 2 66 3 16 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 35 56 4 43 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 3 66 3 38 54 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 4 66 2 12 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 23 62 4 35 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 4 66 4 42 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 28 60 2 5 66 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 32 58 2 17 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 6 66 3 28 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 32 58 4 5 66 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 26 61 4 17 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 12 65 16 30 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 7 66 5 28 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 40 53 4 26 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 6 66 6 30 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 8 66 4 7 66 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 14 65 4 40 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 8 66 8 42 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 36 56 6 26 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 44 50 4 14 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 9 66 3 36 56 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 29 60 3 44 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 8 17 64 10 43 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 9 66 18 23 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 10 66 2 22 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 19 64 5 44 50 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 10 66 9 28 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 42 52 4 22 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 25 62 4 19 64 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 42 52 6 29 60 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 11 66 5 10 66 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 2 16 65 4 25 62 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 6 22 63 14 18 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 4 11 66 5 42 52 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 20 64 2 2 67 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
