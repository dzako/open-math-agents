import OMAReductions.R_oeis_a276825_R1

-- Step oeis-a276825.R1.H1: hypothesis H1 of reduction oeis-a276825.R1
-- Credit: @josusanmartin
-- Each n from 2 to 300 is x^3+P with an explicit x and P having at most two prime factors with multiplicity.

lemma oma_pf1 : (1 : ℕ).primeFactorsList.length ≤ 2 := by simp

lemma oma_pfp (p : ℕ) (hp : p.Prime) : p.primeFactorsList.length ≤ 2 := by
  rw [Nat.primeFactorsList_prime hp]; simp

lemma oma_pfpq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : (p * q).primeFactorsList.length ≤ 2 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]; simp

theorem OMA.solution : OMA.R_oeis_a276825_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨1, 1, by norm_num, by norm_num, oma_pf1, by norm_num⟩
  · exact ⟨1, 2, by norm_num, by norm_num, (oma_pfp 2 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3, by norm_num, by norm_num, (oma_pfp 3 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 2, by norm_num, by norm_num, (oma_pfpq 2 2 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5, by norm_num, by norm_num, (oma_pfp 5 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 3, by norm_num, by norm_num, (oma_pfpq 2 3 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7, by norm_num, by norm_num, (oma_pfp 7 (by norm_num)), by norm_num⟩
  · exact ⟨2, 1, by norm_num, by norm_num, oma_pf1, by norm_num⟩
  · exact ⟨1, 3 * 3, by norm_num, by norm_num, (oma_pfpq 3 3 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 5, by norm_num, by norm_num, (oma_pfpq 2 5 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 11, by norm_num, by norm_num, (oma_pfp 11 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5, by norm_num, by norm_num, (oma_pfp 5 (by norm_num)), by norm_num⟩
  · exact ⟨1, 13, by norm_num, by norm_num, (oma_pfp 13 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 7, by norm_num, by norm_num, (oma_pfpq 2 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 5, by norm_num, by norm_num, (oma_pfpq 3 5 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 3, by norm_num, by norm_num, (oma_pfpq 3 3 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 17, by norm_num, by norm_num, (oma_pfp 17 (by norm_num)), by norm_num⟩
  · exact ⟨2, 11, by norm_num, by norm_num, (oma_pfp 11 (by norm_num)), by norm_num⟩
  · exact ⟨1, 19, by norm_num, by norm_num, (oma_pfp 19 (by norm_num)), by norm_num⟩
  · exact ⟨2, 13, by norm_num, by norm_num, (oma_pfp 13 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 7, by norm_num, by norm_num, (oma_pfpq 3 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 11, by norm_num, by norm_num, (oma_pfpq 2 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 23, by norm_num, by norm_num, (oma_pfp 23 (by norm_num)), by norm_num⟩
  · exact ⟨2, 17, by norm_num, by norm_num, (oma_pfp 17 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 5, by norm_num, by norm_num, (oma_pfpq 5 5 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 13, by norm_num, by norm_num, (oma_pfpq 2 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 1, by norm_num, by norm_num, oma_pf1, by norm_num⟩
  · exact ⟨2, 3 * 7, by norm_num, by norm_num, (oma_pfpq 3 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 29, by norm_num, by norm_num, (oma_pfp 29 (by norm_num)), by norm_num⟩
  · exact ⟨2, 23, by norm_num, by norm_num, (oma_pfp 23 (by norm_num)), by norm_num⟩
  · exact ⟨1, 31, by norm_num, by norm_num, (oma_pfp 31 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 5, by norm_num, by norm_num, (oma_pfpq 5 5 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 11, by norm_num, by norm_num, (oma_pfpq 3 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 17, by norm_num, by norm_num, (oma_pfpq 2 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 7, by norm_num, by norm_num, (oma_pfpq 5 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 29, by norm_num, by norm_num, (oma_pfp 29 (by norm_num)), by norm_num⟩
  · exact ⟨1, 37, by norm_num, by norm_num, (oma_pfp 37 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 19, by norm_num, by norm_num, (oma_pfpq 2 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 13, by norm_num, by norm_num, (oma_pfpq 3 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 11, by norm_num, by norm_num, (oma_pfpq 3 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 41, by norm_num, by norm_num, (oma_pfp 41 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 7, by norm_num, by norm_num, (oma_pfpq 5 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 43, by norm_num, by norm_num, (oma_pfp 43 (by norm_num)), by norm_num⟩
  · exact ⟨2, 37, by norm_num, by norm_num, (oma_pfp 37 (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 19, by norm_num, by norm_num, (oma_pfpq 2 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 23, by norm_num, by norm_num, (oma_pfpq 2 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 47, by norm_num, by norm_num, (oma_pfp 47 (by norm_num)), by norm_num⟩
  · exact ⟨2, 41, by norm_num, by norm_num, (oma_pfp 41 (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 7, by norm_num, by norm_num, (oma_pfpq 7 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 43, by norm_num, by norm_num, (oma_pfp 43 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 17, by norm_num, by norm_num, (oma_pfpq 3 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 13, by norm_num, by norm_num, (oma_pfpq 2 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 53, by norm_num, by norm_num, (oma_pfp 53 (by norm_num)), by norm_num⟩
  · exact ⟨2, 47, by norm_num, by norm_num, (oma_pfp 47 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 11, by norm_num, by norm_num, (oma_pfpq 5 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 7, by norm_num, by norm_num, (oma_pfpq 7 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 19, by norm_num, by norm_num, (oma_pfpq 3 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 29, by norm_num, by norm_num, (oma_pfpq 2 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 59, by norm_num, by norm_num, (oma_pfp 59 (by norm_num)), by norm_num⟩
  · exact ⟨2, 53, by norm_num, by norm_num, (oma_pfp 53 (by norm_num)), by norm_num⟩
  · exact ⟨1, 61, by norm_num, by norm_num, (oma_pfp 61 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 31, by norm_num, by norm_num, (oma_pfpq 2 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 37, by norm_num, by norm_num, (oma_pfp 37 (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 19, by norm_num, by norm_num, (oma_pfpq 3 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 13, by norm_num, by norm_num, (oma_pfpq 5 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 59, by norm_num, by norm_num, (oma_pfp 59 (by norm_num)), by norm_num⟩
  · exact ⟨1, 67, by norm_num, by norm_num, (oma_pfp 67 (by norm_num)), by norm_num⟩
  · exact ⟨2, 61, by norm_num, by norm_num, (oma_pfp 61 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 23, by norm_num, by norm_num, (oma_pfpq 3 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 7, by norm_num, by norm_num, (oma_pfp 7 (by norm_num)), by norm_num⟩
  · exact ⟨1, 71, by norm_num, by norm_num, (oma_pfp 71 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 13, by norm_num, by norm_num, (oma_pfpq 5 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 73, by norm_num, by norm_num, (oma_pfp 73 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 37, by norm_num, by norm_num, (oma_pfpq 2 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 7 * 7, by norm_num, by norm_num, (oma_pfpq 7 7 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 23, by norm_num, by norm_num, (oma_pfpq 3 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 11, by norm_num, by norm_num, (oma_pfpq 7 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 71, by norm_num, by norm_num, (oma_pfp 71 (by norm_num)), by norm_num⟩
  · exact ⟨1, 79, by norm_num, by norm_num, (oma_pfp 79 (by norm_num)), by norm_num⟩
  · exact ⟨2, 73, by norm_num, by norm_num, (oma_pfp 73 (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 37, by norm_num, by norm_num, (oma_pfpq 2 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 41, by norm_num, by norm_num, (oma_pfpq 2 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 83, by norm_num, by norm_num, (oma_pfp 83 (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 11, by norm_num, by norm_num, (oma_pfpq 7 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 17, by norm_num, by norm_num, (oma_pfpq 5 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 43, by norm_num, by norm_num, (oma_pfpq 2 43 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 29, by norm_num, by norm_num, (oma_pfpq 3 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 31, by norm_num, by norm_num, (oma_pfpq 2 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 89, by norm_num, by norm_num, (oma_pfp 89 (by norm_num)), by norm_num⟩
  · exact ⟨2, 83, by norm_num, by norm_num, (oma_pfp 83 (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 13, by norm_num, by norm_num, (oma_pfpq 7 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 17, by norm_num, by norm_num, (oma_pfpq 5 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 31, by norm_num, by norm_num, (oma_pfpq 3 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 47, by norm_num, by norm_num, (oma_pfpq 2 47 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 19, by norm_num, by norm_num, (oma_pfpq 5 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 89, by norm_num, by norm_num, (oma_pfp 89 (by norm_num)), by norm_num⟩
  · exact ⟨1, 97, by norm_num, by norm_num, (oma_pfp 97 (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 13, by norm_num, by norm_num, (oma_pfpq 7 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 73, by norm_num, by norm_num, (oma_pfp 73 (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 31, by norm_num, by norm_num, (oma_pfpq 3 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 101, by norm_num, by norm_num, (oma_pfp 101 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 19, by norm_num, by norm_num, (oma_pfpq 5 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 103, by norm_num, by norm_num, (oma_pfp 103 (by norm_num)), by norm_num⟩
  · exact ⟨2, 97, by norm_num, by norm_num, (oma_pfp 97 (by norm_num)), by norm_num⟩
  · exact ⟨3, 79, by norm_num, by norm_num, (oma_pfp 79 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 53, by norm_num, by norm_num, (oma_pfpq 2 53 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 107, by norm_num, by norm_num, (oma_pfp 107 (by norm_num)), by norm_num⟩
  · exact ⟨2, 101, by norm_num, by norm_num, (oma_pfp 101 (by norm_num)), by norm_num⟩
  · exact ⟨1, 109, by norm_num, by norm_num, (oma_pfp 109 (by norm_num)), by norm_num⟩
  · exact ⟨2, 103, by norm_num, by norm_num, (oma_pfp 103 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 37, by norm_num, by norm_num, (oma_pfpq 3 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 43, by norm_num, by norm_num, (oma_pfpq 2 43 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 113, by norm_num, by norm_num, (oma_pfp 113 (by norm_num)), by norm_num⟩
  · exact ⟨2, 107, by norm_num, by norm_num, (oma_pfp 107 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 23, by norm_num, by norm_num, (oma_pfpq 5 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 109, by norm_num, by norm_num, (oma_pfp 109 (by norm_num)), by norm_num⟩
  · exact ⟨3, 7 * 13, by norm_num, by norm_num, (oma_pfpq 7 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 59, by norm_num, by norm_num, (oma_pfpq 2 59 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 17, by norm_num, by norm_num, (oma_pfpq 7 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 113, by norm_num, by norm_num, (oma_pfp 113 (by norm_num)), by norm_num⟩
  · exact ⟨1, 11 * 11, by norm_num, by norm_num, (oma_pfpq 11 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 61, by norm_num, by norm_num, (oma_pfpq 2 61 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 41, by norm_num, by norm_num, (oma_pfpq 3 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 61, by norm_num, by norm_num, (oma_pfp 61 (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 59, by norm_num, by norm_num, (oma_pfpq 2 59 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 17, by norm_num, by norm_num, (oma_pfpq 7 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 127, by norm_num, by norm_num, (oma_pfp 127 (by norm_num)), by norm_num⟩
  · exact ⟨2, 11 * 11, by norm_num, by norm_num, (oma_pfpq 11 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 43, by norm_num, by norm_num, (oma_pfpq 3 43 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 41, by norm_num, by norm_num, (oma_pfpq 3 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 131, by norm_num, by norm_num, (oma_pfp 131 (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 53, by norm_num, by norm_num, (oma_pfpq 2 53 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 19, by norm_num, by norm_num, (oma_pfpq 7 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 67, by norm_num, by norm_num, (oma_pfpq 2 67 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 109, by norm_num, by norm_num, (oma_pfp 109 (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 43, by norm_num, by norm_num, (oma_pfpq 3 43 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 137, by norm_num, by norm_num, (oma_pfp 137 (by norm_num)), by norm_num⟩
  · exact ⟨2, 131, by norm_num, by norm_num, (oma_pfp 131 (by norm_num)), by norm_num⟩
  · exact ⟨1, 139, by norm_num, by norm_num, (oma_pfp 139 (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 19, by norm_num, by norm_num, (oma_pfpq 7 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 47, by norm_num, by norm_num, (oma_pfpq 3 47 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 71, by norm_num, by norm_num, (oma_pfpq 2 71 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 11 * 13, by norm_num, by norm_num, (oma_pfpq 11 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 137, by norm_num, by norm_num, (oma_pfp 137 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 29, by norm_num, by norm_num, (oma_pfpq 5 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 73, by norm_num, by norm_num, (oma_pfpq 2 73 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 11 * 11, by norm_num, by norm_num, (oma_pfpq 11 11 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 47, by norm_num, by norm_num, (oma_pfpq 3 47 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 149, by norm_num, by norm_num, (oma_pfp 149 (by norm_num)), by norm_num⟩
  · exact ⟨2, 11 * 13, by norm_num, by norm_num, (oma_pfpq 11 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 151, by norm_num, by norm_num, (oma_pfp 151 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 29, by norm_num, by norm_num, (oma_pfpq 5 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 73, by norm_num, by norm_num, (oma_pfpq 2 73 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 7 * 13, by norm_num, by norm_num, (oma_pfpq 7 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 31, by norm_num, by norm_num, (oma_pfpq 5 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 149, by norm_num, by norm_num, (oma_pfp 149 (by norm_num)), by norm_num⟩
  · exact ⟨1, 157, by norm_num, by norm_num, (oma_pfp 157 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 79, by norm_num, by norm_num, (oma_pfpq 2 79 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 53, by norm_num, by norm_num, (oma_pfpq 3 53 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 67, by norm_num, by norm_num, (oma_pfpq 2 67 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 23, by norm_num, by norm_num, (oma_pfpq 7 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 31, by norm_num, by norm_num, (oma_pfpq 5 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 163, by norm_num, by norm_num, (oma_pfp 163 (by norm_num)), by norm_num⟩
  · exact ⟨2, 157, by norm_num, by norm_num, (oma_pfp 157 (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 79, by norm_num, by norm_num, (oma_pfpq 2 79 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 83, by norm_num, by norm_num, (oma_pfpq 2 83 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 167, by norm_num, by norm_num, (oma_pfp 167 (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 23, by norm_num, by norm_num, (oma_pfpq 7 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 13 * 13, by norm_num, by norm_num, (oma_pfpq 13 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 163, by norm_num, by norm_num, (oma_pfp 163 (by norm_num)), by norm_num⟩
  · exact ⟨3, 5 * 29, by norm_num, by norm_num, (oma_pfpq 5 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 73, by norm_num, by norm_num, (oma_pfpq 2 73 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 173, by norm_num, by norm_num, (oma_pfp 173 (by norm_num)), by norm_num⟩
  · exact ⟨2, 167, by norm_num, by norm_num, (oma_pfp 167 (by norm_num)), by norm_num⟩
  · exact ⟨3, 149, by norm_num, by norm_num, (oma_pfp 149 (by norm_num)), by norm_num⟩
  · exact ⟨2, 13 * 13, by norm_num, by norm_num, (oma_pfpq 13 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 59, by norm_num, by norm_num, (oma_pfpq 3 59 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 89, by norm_num, by norm_num, (oma_pfpq 2 89 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 179, by norm_num, by norm_num, (oma_pfp 179 (by norm_num)), by norm_num⟩
  · exact ⟨2, 173, by norm_num, by norm_num, (oma_pfp 173 (by norm_num)), by norm_num⟩
  · exact ⟨1, 181, by norm_num, by norm_num, (oma_pfp 181 (by norm_num)), by norm_num⟩
  · exact ⟨4, 7 * 17, by norm_num, by norm_num, (oma_pfpq 7 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 61, by norm_num, by norm_num, (oma_pfpq 3 61 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 59, by norm_num, by norm_num, (oma_pfpq 3 59 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 37, by norm_num, by norm_num, (oma_pfpq 5 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 179, by norm_num, by norm_num, (oma_pfp 179 (by norm_num)), by norm_num⟩
  · exact ⟨1, 11 * 17, by norm_num, by norm_num, (oma_pfpq 11 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 181, by norm_num, by norm_num, (oma_pfp 181 (by norm_num)), by norm_num⟩
  · exact ⟨3, 163, by norm_num, by norm_num, (oma_pfp 163 (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 61, by norm_num, by norm_num, (oma_pfpq 3 61 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 191, by norm_num, by norm_num, (oma_pfp 191 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 37, by norm_num, by norm_num, (oma_pfpq 5 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 193, by norm_num, by norm_num, (oma_pfp 193 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 97, by norm_num, by norm_num, (oma_pfpq 2 97 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 13 * 13, by norm_num, by norm_num, (oma_pfpq 13 13 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 7 * 19, by norm_num, by norm_num, (oma_pfpq 7 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 197, by norm_num, by norm_num, (oma_pfp 197 (by norm_num)), by norm_num⟩
  · exact ⟨2, 191, by norm_num, by norm_num, (oma_pfp 191 (by norm_num)), by norm_num⟩
  · exact ⟨1, 199, by norm_num, by norm_num, (oma_pfp 199 (by norm_num)), by norm_num⟩
  · exact ⟨2, 193, by norm_num, by norm_num, (oma_pfp 193 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 67, by norm_num, by norm_num, (oma_pfpq 3 67 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 101, by norm_num, by norm_num, (oma_pfpq 2 101 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 29, by norm_num, by norm_num, (oma_pfpq 7 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 197, by norm_num, by norm_num, (oma_pfp 197 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 41, by norm_num, by norm_num, (oma_pfpq 5 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 103, by norm_num, by norm_num, (oma_pfpq 2 103 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 181, by norm_num, by norm_num, (oma_pfp 181 (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 67, by norm_num, by norm_num, (oma_pfpq 3 67 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 11 * 19, by norm_num, by norm_num, (oma_pfpq 11 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 29, by norm_num, by norm_num, (oma_pfpq 7 29 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 211, by norm_num, by norm_num, (oma_pfp 211 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 41, by norm_num, by norm_num, (oma_pfpq 5 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 71, by norm_num, by norm_num, (oma_pfpq 3 71 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 107, by norm_num, by norm_num, (oma_pfpq 2 107 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 43, by norm_num, by norm_num, (oma_pfpq 5 43 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 11 * 19, by norm_num, by norm_num, (oma_pfpq 11 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 31, by norm_num, by norm_num, (oma_pfpq 7 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 109, by norm_num, by norm_num, (oma_pfpq 2 109 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 73, by norm_num, by norm_num, (oma_pfpq 3 73 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 71, by norm_num, by norm_num, (oma_pfpq 3 71 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 13 * 17, by norm_num, by norm_num, (oma_pfpq 13 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 43, by norm_num, by norm_num, (oma_pfpq 5 43 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 223, by norm_num, by norm_num, (oma_pfp 223 (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 31, by norm_num, by norm_num, (oma_pfpq 7 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 109, by norm_num, by norm_num, (oma_pfpq 2 109 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 113, by norm_num, by norm_num, (oma_pfpq 2 113 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 227, by norm_num, by norm_num, (oma_pfp 227 (by norm_num)), by norm_num⟩
  · exact ⟨2, 13 * 17, by norm_num, by norm_num, (oma_pfpq 13 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 229, by norm_num, by norm_num, (oma_pfp 229 (by norm_num)), by norm_num⟩
  · exact ⟨2, 223, by norm_num, by norm_num, (oma_pfp 223 (by norm_num)), by norm_num⟩
  · exact ⟨3, 5 * 41, by norm_num, by norm_num, (oma_pfpq 5 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 103, by norm_num, by norm_num, (oma_pfpq 2 103 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 233, by norm_num, by norm_num, (oma_pfp 233 (by norm_num)), by norm_num⟩
  · exact ⟨2, 227, by norm_num, by norm_num, (oma_pfp 227 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 47, by norm_num, by norm_num, (oma_pfpq 5 47 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 229, by norm_num, by norm_num, (oma_pfp 229 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 79, by norm_num, by norm_num, (oma_pfpq 3 79 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨6, 23, by norm_num, by norm_num, (oma_pfp 23 (by norm_num)), by norm_num⟩
  · exact ⟨1, 239, by norm_num, by norm_num, (oma_pfp 239 (by norm_num)), by norm_num⟩
  · exact ⟨2, 233, by norm_num, by norm_num, (oma_pfp 233 (by norm_num)), by norm_num⟩
  · exact ⟨1, 241, by norm_num, by norm_num, (oma_pfp 241 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 47, by norm_num, by norm_num, (oma_pfpq 5 47 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 7 * 31, by norm_num, by norm_num, (oma_pfpq 7 31 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 79, by norm_num, by norm_num, (oma_pfpq 3 79 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 3 * 73, by norm_num, by norm_num, (oma_pfpq 3 73 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 239, by norm_num, by norm_num, (oma_pfp 239 (by norm_num)), by norm_num⟩
  · exact ⟨1, 13 * 19, by norm_num, by norm_num, (oma_pfpq 13 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 241, by norm_num, by norm_num, (oma_pfp 241 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 83, by norm_num, by norm_num, (oma_pfpq 3 83 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 11 * 17, by norm_num, by norm_num, (oma_pfpq 11 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 251, by norm_num, by norm_num, (oma_pfp 251 (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 113, by norm_num, by norm_num, (oma_pfpq 2 113 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 11 * 23, by norm_num, by norm_num, (oma_pfpq 11 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 127, by norm_num, by norm_num, (oma_pfpq 2 127 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 229, by norm_num, by norm_num, (oma_pfp 229 (by norm_num)), by norm_num⟩
  · exact ⟨2, 3 * 83, by norm_num, by norm_num, (oma_pfpq 3 83 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 257, by norm_num, by norm_num, (oma_pfp 257 (by norm_num)), by norm_num⟩
  · exact ⟨2, 251, by norm_num, by norm_num, (oma_pfp 251 (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 37, by norm_num, by norm_num, (oma_pfpq 7 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 11 * 23, by norm_num, by norm_num, (oma_pfpq 11 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 127, by norm_num, by norm_num, (oma_pfpq 2 127 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 131, by norm_num, by norm_num, (oma_pfpq 2 131 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 263, by norm_num, by norm_num, (oma_pfp 263 (by norm_num)), by norm_num⟩
  · exact ⟨2, 257, by norm_num, by norm_num, (oma_pfp 257 (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 53, by norm_num, by norm_num, (oma_pfpq 5 53 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 37, by norm_num, by norm_num, (oma_pfpq 7 37 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 89, by norm_num, by norm_num, (oma_pfpq 3 89 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 5 * 41, by norm_num, by norm_num, (oma_pfpq 5 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 269, by norm_num, by norm_num, (oma_pfp 269 (by norm_num)), by norm_num⟩
  · exact ⟨2, 263, by norm_num, by norm_num, (oma_pfp 263 (by norm_num)), by norm_num⟩
  · exact ⟨1, 271, by norm_num, by norm_num, (oma_pfp 271 (by norm_num)), by norm_num⟩
  · exact ⟨2, 5 * 53, by norm_num, by norm_num, (oma_pfpq 5 53 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 13 * 19, by norm_num, by norm_num, (oma_pfpq 13 19 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 137, by norm_num, by norm_num, (oma_pfpq 2 137 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 3 * 83, by norm_num, by norm_num, (oma_pfpq 3 83 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 269, by norm_num, by norm_num, (oma_pfp 269 (by norm_num)), by norm_num⟩
  · exact ⟨1, 277, by norm_num, by norm_num, (oma_pfp 277 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 139, by norm_num, by norm_num, (oma_pfpq 2 139 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 11 * 23, by norm_num, by norm_num, (oma_pfpq 11 23 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 2 * 127, by norm_num, by norm_num, (oma_pfpq 2 127 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 281, by norm_num, by norm_num, (oma_pfp 281 (by norm_num)), by norm_num⟩
  · exact ⟨4, 3 * 73, by norm_num, by norm_num, (oma_pfpq 3 73 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 283, by norm_num, by norm_num, (oma_pfp 283 (by norm_num)), by norm_num⟩
  · exact ⟨2, 277, by norm_num, by norm_num, (oma_pfp 277 (by norm_num)), by norm_num⟩
  · exact ⟨2, 2 * 139, by norm_num, by norm_num, (oma_pfpq 2 139 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 223, by norm_num, by norm_num, (oma_pfp 223 (by norm_num)), by norm_num⟩
  · exact ⟨1, 7 * 41, by norm_num, by norm_num, (oma_pfpq 7 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 281, by norm_num, by norm_num, (oma_pfp 281 (by norm_num)), by norm_num⟩
  · exact ⟨1, 17 * 17, by norm_num, by norm_num, (oma_pfpq 17 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 283, by norm_num, by norm_num, (oma_pfp 283 (by norm_num)), by norm_num⟩
  · exact ⟨1, 3 * 97, by norm_num, by norm_num, (oma_pfpq 3 97 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨4, 229, by norm_num, by norm_num, (oma_pfp 229 (by norm_num)), by norm_num⟩
  · exact ⟨1, 293, by norm_num, by norm_num, (oma_pfp 293 (by norm_num)), by norm_num⟩
  · exact ⟨2, 7 * 41, by norm_num, by norm_num, (oma_pfpq 7 41 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 5 * 59, by norm_num, by norm_num, (oma_pfpq 5 59 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨2, 17 * 17, by norm_num, by norm_num, (oma_pfpq 17 17 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨3, 271, by norm_num, by norm_num, (oma_pfp 271 (by norm_num)), by norm_num⟩
  · exact ⟨1, 2 * 149, by norm_num, by norm_num, (oma_pfpq 2 149 (by norm_num) (by norm_num)), by norm_num⟩
  · exact ⟨1, 13 * 23, by norm_num, by norm_num, (oma_pfpq 13 23 (by norm_num) (by norm_num)), by norm_num⟩
