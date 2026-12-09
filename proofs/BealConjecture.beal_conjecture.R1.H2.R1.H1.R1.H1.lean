import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro a b c p _ _ _ hp hpp hab hc heq
  have key : ∀ x < 16, ∀ y < 16, ¬(x % 2 = 0 ∧ y % 2 = 0) →
      (x ^ 4 % 16 + y ^ 4 % 16) % 16 ∈ [1, 2] := by decide +kernel
  have := key _ (a.mod_lt (by norm_num)) _ (b.mod_lt (by norm_num)) fun ⟨h, h'⟩ => by
    simpa [hab.gcd_eq_one] using Nat.dvd_gcd (by omega : 2 ∣ a) (by omega : 2 ∣ b)
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, heq] at this
  simp at this
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 ∨ p = 4 * m + 5 := ⟨(p - 3) / 4, by have := hpp.eq_two_or_odd; omega⟩
  rcases Nat.even_or_odd c with ⟨k, rfl⟩ | hco
  · have : 8 ∣ _ := (pow_dvd_pow 2 hp).trans (pow_dvd_pow_of_dvd (⟨k, (two_mul k).symm⟩ : 2 ∣ k + k) p)
    omega
  · have k2 : ∀ z < 16, z % 2 = 1 → z ≠ 1 → (z ^ 4 % 16 = 1 ∧ z ^ 3 % 16 ≠ 1 ∧ z ^ 3 % 16 ≠ 2 ∧ z ^ 5 % 16 ≠ 1 ∧ z ^ 5 % 16 ≠ 2) := by
      decide +kernel
    have hk := k2 _ (c.mod_lt (by norm_num)) (by rcases hco with ⟨k, rfl⟩; omega) hc
    rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.pow_mod] at hk
    rcases hm with rfl | rfl <;> rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (c ^ 4), hk.1] at * <;> simp_all
