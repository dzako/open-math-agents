import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2
import Mathlib

/-!
# Unit 2-adic valuation of `1 + p ^ e` for odd primes

For an odd prime `p` and `Even e ∨ p % 4 = 1`, we have `(1 + p ^ e).factorization 2 = 1`,
i.e. `1 + p ^ e` is divisible by `2` but not by `4`. Both cases give the same `mod 4` input:
an odd `p` has `p ^ 2 ≡ 1 (mod 4)`, so an even exponent gives `p ^ e ≡ 1 (mod 4)`, and
`p ≡ 1 (mod 4)` gives `p ^ e ≡ 1 (mod 4)` for every `e`; hence `1 + p ^ e ≡ 2 (mod 4)`.

This is the `H1` hypothesis of the reduction `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H3.R2`.

-- Credit: @MBimrose
-/

namespace OMA.P_Erdos1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H1

/-- An odd square is `1` modulo `4`. -/
theorem odd_sq_mod_four {p : ℕ} (hp : Odd p) : p ^ 2 ≡ 1 [MOD 4] := by
  obtain ⟨k, rfl⟩ := hp
  have h : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [h]
  show (4 * (k * k + k) + 1) % 4 = 1 % 4
  omega

/-- For an odd `p`, `Even e ∨ p % 4 = 1` forces `p ^ e ≡ 1 (mod 4)`. -/
theorem pow_modEq_one_of_odd {p e : ℕ} (hp : Odd p) (h : Even e ∨ p % 4 = 1) :
    p ^ e ≡ 1 [MOD 4] := by
  rcases h with he | hp4
  · obtain ⟨m, hm⟩ := he
    rw [hm, show m + m = 2 * m from by ring, pow_mul]
    calc (p ^ 2) ^ m ≡ 1 ^ m [MOD 4] := (odd_sq_mod_four hp).pow m
      _ = 1 := by simp
  · have hp1 : p ≡ 1 [MOD 4] := by
      show p % 4 = 1 % 4
      omega
    calc p ^ e ≡ 1 ^ e [MOD 4] := hp1.pow e
      _ = 1 := by simp

theorem factorization_two_eq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : Even e ∨ p % 4 = 1) : (1 + p ^ e).factorization 2 = 1 := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hpe : p ^ e ≡ 1 [MOD 4] := pow_modEq_one_of_odd hpo h
  have h2m4 : 1 + p ^ e ≡ 2 [MOD 4] := by
    have h' : 1 + p ^ e ≡ 1 + 1 [MOD 4] := Nat.ModEq.add (Nat.ModEq.refl 1) hpe
    simpa using h'
  have hmod : (1 + p ^ e) % 4 = 2 := by
    have h := h2m4
    simp only [Nat.ModEq] at h
    omega
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have h2d : 2 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h4nd : ¬ 4 ∣ 1 + p ^ e := by
    intro hd
    have h0 : (1 + p ^ e) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  have hlow : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp (by simpa using h2d)
  have hhigh : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro hge
    have h4d : 2 ^ 2 ∣ 1 + p ^ e :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr hge
    exact h4nd (by simpa using h4d)
  omega

end OMA.P_Erdos1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H1

/-- `H1`: for an odd prime `p` and `Even e ∨ p % 4 = 1`, `(1 + p ^ e).factorization 2 = 1`. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H1 := by
  intro p e hp hp2 h
  exact OMA.P_Erdos1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H1.factorization_two_eq_one hp hp2 h
