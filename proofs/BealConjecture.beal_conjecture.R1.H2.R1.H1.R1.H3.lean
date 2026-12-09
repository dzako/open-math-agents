import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro a b c r _ _ _ _ _ hab hc heq
  have key : ∀ x < 13, ∀ y < 13, (x = 0 → y ≠ 0) → (x ^ 4 % 13 + y ^ 4 % 13) % 13 ∉ [0, 7, 8, 11] := by decide +kernel
  have := key _ (a.mod_lt (by norm_num)) _ (b.mod_lt (by norm_num)) fun h h' => by
    simpa [hab.gcd_eq_one] using Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero h')
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, heq] at this
  simp at this
  omega
