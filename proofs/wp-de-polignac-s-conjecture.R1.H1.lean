import OMAReductions.R_wp_de_polignac_s_conjecture_R1

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro hcore n hn heven
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨p, hpM, hpodd, hpprime, hp2k, hno⟩ := hcore k hk (max (M + 1) 3)
  refine ⟨p, ⟨hpprime, ?_, ?_⟩, by omega⟩
  · have : p + (k + k) = p + 2 * k := by omega
    rw [this]; exact hp2k
  · intro q hlt1 hlt2 hq
    by_cases hq2 : q % 2 = 0
    · have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero hq2
      rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    · have hj_ge : 1 ≤ (q - p) / 2 := by omega
      have hj_lt : (q - p) / 2 < k := by omega
      have hqeq : p + 2 * ((q - p) / 2) = q := by omega
      exact hno ((q - p) / 2) hj_ge hj_lt (hqeq.symm ▸ hq)
