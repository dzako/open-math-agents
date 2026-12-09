import OMAReductions.R_oeis_a330488_R1

/-!
# Proof of `OMA.R_oeis_a330488_R1.H1`

Local admissibility of the four linear forms `(q, 18*q - 1, 18*q + 1, 37*q + 8)`:
- `q = 2` avoids divisibility by `3, 17, 19` (`(2, 35, 37, 82)`);
- `q = 4` avoids divisibility by `5` (`(4, 71, 73, 156)`);
- `q = 1` gives `(1, 17, 19, 45)`, avoiding all other primes since `45 = 3^2 * 5`.
-/

theorem OMA.solution : OMA.R_oeis_a330488_R1.H1 := by
  intro ℓ hℓ
  by_cases h3 : ℓ = 3
  · subst h3; exact ⟨2, by decide, by decide, by decide, by decide, by decide⟩
  · by_cases h5 : ℓ = 5
    · subst h5; exact ⟨4, by decide, by decide, by decide, by decide, by decide⟩
    · by_cases h17 : ℓ = 17
      · subst h17; exact ⟨2, by decide, by decide, by decide, by decide, by decide⟩
      · by_cases h19 : ℓ = 19
        · subst h19; exact ⟨2, by decide, by decide, by decide, by decide, by decide⟩
        · refine ⟨1, by decide, hℓ.not_dvd_one, ?_, ?_, ?_⟩
          · change ¬ ℓ ∣ 17
            intro hdvd
            exact h17 (((Nat.dvd_prime (by decide : Nat.Prime 17)).mp hdvd).resolve_left hℓ.ne_one)
          · change ¬ ℓ ∣ 19
            intro hdvd
            exact h19 (((Nat.dvd_prime (by decide : Nat.Prime 19)).mp hdvd).resolve_left hℓ.ne_one)
          · change ¬ ℓ ∣ 45
            intro hdvd
            have hfac : 45 = 3 * 3 * 5 := by decide
            rw [hfac] at hdvd
            rcases hℓ.dvd_mul.mp hdvd with h33 | h5'
            · rcases hℓ.dvd_mul.mp h33 with h3a | h3b
              · exact h3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3a).resolve_left hℓ.ne_one)
              · exact h3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3b).resolve_left hℓ.ne_one)
            · exact h5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5').resolve_left hℓ.ne_one)
