import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1

-- Step CramerConjecture.cramer_conjecture.variants.strict_bound.R1.H1: hypothesis H1 of reduction CramerConjecture.cramer_conjecture.variants.strict_bound.R1
-- Credit: @dogaozden

/-- The first 51 primes. -/
def OMA.CraSB.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.CraSB.table : ∀ i < 51,
    Nat.Prime (OMA.CraSB.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.CraSB.L.getD i 0) = i := by
  decide +kernel

lemma OMA.CraSB.nth_eq (i : ℕ) (hi : i < 51 := by omega) :
    Nat.nth Nat.Prime i = OMA.CraSB.L.getD i 0 := by
  obtain ⟨h1, h2⟩ := OMA.CraSB.table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- One index: the gap `q - p` is below `(k/4)^2 < (log p)^2`. -/
lemma OMA.CraSB.key {n : ℕ} (p q k : ℕ) (hn : Nat.nth Nat.Prime n = p)
    (hn1 : Nat.nth Nat.Prime (n + 1) = q)
    (hpq : p < q := by norm_num) (hp : 0 < p := by norm_num) (hk0 : 0 < k := by norm_num)
    (hk : (q - p) * 16 ≤ k ^ 2 := by norm_num)
    (he : (2.7182818286 : ℝ) ^ k < (p : ℝ) ^ 4 := by norm_num) :
    CramerConjecture.cramerRatio n < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : (k : ℝ) / 4 < Real.log p := by
    rw [Real.lt_log_iff_exp_lt hp0]
    have h4 : Real.exp ((k : ℝ) / 4) ^ 4 < (p : ℝ) ^ 4 := by
      calc Real.exp ((k : ℝ) / 4) ^ 4 = Real.exp 1 ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ < (2.7182818286 : ℝ) ^ k :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
        _ < (p : ℝ) ^ 4 := he
    exact lt_of_pow_lt_pow_left₀ 4 hp0.le h4
  have hk4 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
  have hsq : ((k : ℝ) / 4) ^ 2 < Real.log p ^ 2 := pow_lt_pow_left₀ hlog hk4 (by norm_num)
  have hgap : ((q - p : ℕ) : ℝ) ≤ ((k : ℝ) / 4) ^ 2 := by
    have : (((q - p) * 16 : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this ⊢
    nlinarith
  have hpos : 0 < Real.log p ^ 2 := lt_of_le_of_lt (by positivity) hsq
  unfold CramerConjecture.cramerRatio primeGap
  rw [hn, hn1, div_lt_one hpos]
  exact lt_of_le_of_lt hgap hsq

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1.H1 := by
  intro n hn4 hn
  have e0 := OMA.CraSB.nth_eq n
  have e1 := OMA.CraSB.nth_eq (n + 1)
  interval_cases n
  · exact OMA.CraSB.key 11 13 6 e0 e1
  · exact OMA.CraSB.key 13 17 8 e0 e1
  · exact OMA.CraSB.key 17 19 6 e0 e1
  · exact OMA.CraSB.key 19 23 8 e0 e1
  · exact OMA.CraSB.key 23 29 10 e0 e1
  · exact OMA.CraSB.key 29 31 6 e0 e1
  · exact OMA.CraSB.key 31 37 10 e0 e1
  · exact OMA.CraSB.key 37 41 8 e0 e1
  · exact OMA.CraSB.key 41 43 6 e0 e1
  · exact OMA.CraSB.key 43 47 8 e0 e1
  · exact OMA.CraSB.key 47 53 10 e0 e1
  · exact OMA.CraSB.key 53 59 10 e0 e1
  · exact OMA.CraSB.key 59 61 6 e0 e1
  · exact OMA.CraSB.key 61 67 10 e0 e1
  · exact OMA.CraSB.key 67 71 8 e0 e1
  · exact OMA.CraSB.key 71 73 6 e0 e1
  · exact OMA.CraSB.key 73 79 10 e0 e1
  · exact OMA.CraSB.key 79 83 8 e0 e1
  · exact OMA.CraSB.key 83 89 10 e0 e1
  · exact OMA.CraSB.key 89 97 12 e0 e1
  · exact OMA.CraSB.key 97 101 8 e0 e1
  · exact OMA.CraSB.key 101 103 6 e0 e1
  · exact OMA.CraSB.key 103 107 8 e0 e1
  · exact OMA.CraSB.key 107 109 6 e0 e1
  · exact OMA.CraSB.key 109 113 8 e0 e1
  · exact OMA.CraSB.key 113 127 15 e0 e1
  · exact OMA.CraSB.key 127 131 8 e0 e1
  · exact OMA.CraSB.key 131 137 10 e0 e1
  · exact OMA.CraSB.key 137 139 6 e0 e1
  · exact OMA.CraSB.key 139 149 13 e0 e1
  · exact OMA.CraSB.key 149 151 6 e0 e1
  · exact OMA.CraSB.key 151 157 10 e0 e1
  · exact OMA.CraSB.key 157 163 10 e0 e1
  · exact OMA.CraSB.key 163 167 8 e0 e1
  · exact OMA.CraSB.key 167 173 10 e0 e1
  · exact OMA.CraSB.key 173 179 10 e0 e1
  · exact OMA.CraSB.key 179 181 6 e0 e1
  · exact OMA.CraSB.key 181 191 13 e0 e1
  · exact OMA.CraSB.key 191 193 6 e0 e1
  · exact OMA.CraSB.key 193 197 8 e0 e1
  · exact OMA.CraSB.key 197 199 6 e0 e1
  · exact OMA.CraSB.key 199 211 14 e0 e1
  · exact OMA.CraSB.key 211 223 14 e0 e1
  · exact OMA.CraSB.key 223 227 8 e0 e1
  · exact OMA.CraSB.key 227 229 6 e0 e1
  · exact OMA.CraSB.key 229 233 8 e0 e1

