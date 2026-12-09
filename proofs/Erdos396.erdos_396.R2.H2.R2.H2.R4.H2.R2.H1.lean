import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2

theorem OMA.aux_main : ∀ n k p : ℕ, k ≤ n → k < p → p.Prime →
    p ∣ n.descFactorial (k + 1) →
    ∃ i ≤ k, ∃ q : ℕ, n = p * q + i ∧
      ((∃ r : ℕ, p < 2 * ((n / p ^ r) % p)) ↔
        p < 2 * i ∨ ∃ s : ℕ, p < 2 * ((q / p ^ s) % p)) := by
  intro n k p hkn hkp hp hd
  have hex : ∃ i ≤ k, p ∣ n - i := by
    clear hkn hkp
    induction k with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      simpa [Nat.descFactorial] using hd
    | succ k ih =>
      rw [Nat.descFactorial_succ] at hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
      · exact ⟨k + 1, le_rfl, h⟩
      · obtain ⟨i, hi, hdi⟩ := ih h
        exact ⟨i, by omega, hdi⟩
  obtain ⟨i, hik, q, hq⟩ := hex
  have hin : i ≤ n := by omega
  have hn : n = p * q + i := by omega
  have hip : i < p := by omega
  have hpos : 0 < p := hp.pos
  have hmod : n % p = i := by
    rw [hn, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hip
  have hdiv : n / p = q := by
    rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hip, add_zero]
  refine ⟨i, hik, q, hn, ?_⟩
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero =>
      left
      simpa [hmod] using hr
    | succ s =>
      right
      refine ⟨s, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] at hr
      exact hr
  · rintro (h | ⟨s, hs⟩)
    · exact ⟨0, by simpa [hmod] using h⟩
    · refine ⟨s + 1, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact hs

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2.H1 := OMA.aux_main
