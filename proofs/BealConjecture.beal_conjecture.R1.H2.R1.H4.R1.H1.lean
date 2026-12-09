import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1

-- Credit: @Oceanswave

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H1`

Establishes the local mod-8 congruence obstruction for coprime solutions to `A ^ p + B ^ q = C ^ 4`
with odd exponents `p, q ≥ 3`, using `a ^ 2 % 8 = 1` (hence `a ^ k % 8 = a % 8` for odd `k` and
`c ^ 4 % 8 = 1` for odd `c`) together with `8 ∣ a ^ k` for even `a` and `k ≥ 3`.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1.H1 := by
  intro A B C p q hcop hp3 hpodd hq3 hqodd heq
  have hodd_sq : ∀ a : ℕ, a % 2 = 1 → a ^ 2 % 8 = 1 := by
    intro a ha
    rw [pow_two, Nat.mul_mod]
    rcases (show a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 by omega) with h | h | h | h <;>
      rw [h]
  have hodd_pow : ∀ a k : ℕ, a % 2 = 1 → k % 2 = 1 → a ^ k % 8 = a % 8 := by
    intro a k ha hk
    have haux : ∀ m : ℕ, a ^ (2 * m + 1) % 8 = a % 8 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hmul : a ^ (2 * (m + 1) + 1) = a ^ (2 * m + 1) * a ^ 2 := by ring
        rw [hmul, Nat.mul_mod, ih, hodd_sq a ha, mul_one, Nat.mod_mod]
    rw [show k = 2 * (k / 2) + 1 by omega]
    exact haux (k / 2)
  have hfour_odd : ∀ c : ℕ, c % 2 = 1 → c ^ 4 % 8 = 1 := by
    intro c hc
    have hmul : c ^ 4 = c ^ 2 * c ^ 2 := by ring
    rw [hmul, Nat.mul_mod, hodd_sq c hc]
  have heven_pow : ∀ a k : ℕ, 2 ∣ a → 3 ≤ k → 8 ∣ a ^ k := by
    rintro a k ⟨u, rfl⟩ hk
    refine ⟨u ^ 3 * (2 * u) ^ (k - 3), ?_⟩
    conv_lhs => rw [show k = 3 + (k - 3) by omega, pow_add]
    ring
  have heven_four : ∀ c : ℕ, 2 ∣ c → 8 ∣ c ^ 4 := by
    rintro c ⟨u, rfl⟩
    exact ⟨2 * u ^ 4, by ring⟩
  rcases (show A % 2 = 0 ∨ A % 2 = 1 by omega) with hA0 | hA1 <;>
    rcases (show B % 2 = 0 ∨ B % 2 = 1 by omega) with hB0 | hB1
  · exfalso
    have h2A : 2 ∣ A := Nat.dvd_of_mod_eq_zero hA0
    have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero hB0
    have hg : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
    rw [hcop.gcd_eq_one] at hg
    omega
  · right; left
    have h2A : 2 ∣ A := Nat.dvd_of_mod_eq_zero hA0
    have hAp8 : A ^ p % 8 = 0 := Nat.mod_eq_zero_of_dvd (heven_pow A p h2A hp3)
    have hBq8 : B ^ q % 8 = B % 8 := hodd_pow B q hB1 hqodd
    have hC4_8 : C ^ 4 % 8 = B % 8 := by
      have h1 := congrArg (· % 8) heq.symm
      rw [Nat.add_mod, hAp8, hBq8, zero_add, Nat.mod_mod] at h1
      exact h1
    have hC_odd : C % 2 = 1 := by
      by_contra hCne
      have h2C : 2 ∣ C := Nat.dvd_of_mod_eq_zero (by omega)
      have hC4_0 : C ^ 4 % 8 = 0 := Nat.mod_eq_zero_of_dvd (heven_four C h2C)
      omega
    have hC4_1 : C ^ 4 % 8 = 1 := hfour_odd C hC_odd
    exact ⟨h2A, by omega⟩
  · right; right
    have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero hB0
    have hBq8 : B ^ q % 8 = 0 := Nat.mod_eq_zero_of_dvd (heven_pow B q h2B hq3)
    have hAp8 : A ^ p % 8 = A % 8 := hodd_pow A p hA1 hpodd
    have hC4_8 : C ^ 4 % 8 = A % 8 := by
      have h1 := congrArg (· % 8) heq.symm
      rw [Nat.add_mod, hAp8, hBq8, add_zero, Nat.mod_mod] at h1
      exact h1
    have hC_odd : C % 2 = 1 := by
      by_contra hCne
      have h2C : 2 ∣ C := Nat.dvd_of_mod_eq_zero (by omega)
      have hC4_0 : C ^ 4 % 8 = 0 := Nat.mod_eq_zero_of_dvd (heven_four C h2C)
      omega
    have hC4_1 : C ^ 4 % 8 = 1 := hfour_odd C hC_odd
    exact ⟨h2B, by omega⟩
  · left
    have hAp8 : A ^ p % 8 = A % 8 := hodd_pow A p hA1 hpodd
    have hBq8 : B ^ q % 8 = B % 8 := hodd_pow B q hB1 hqodd
    have hC4_8 : C ^ 4 % 8 = (A + B) % 8 := by
      have h1 := congrArg (· % 8) heq.symm
      rw [Nat.add_mod, hAp8, hBq8, ← Nat.add_mod] at h1
      exact h1
    have h2C : 2 ∣ C := by
      by_contra hCne
      have hC_odd : C % 2 = 1 := by
        have hmod2 : C % 2 ≠ 0 := fun h => hCne (Nat.dvd_of_mod_eq_zero h)
        omega
      have hC4_1 : C ^ 4 % 8 = 1 := hfour_odd C hC_odd
      omega
    have hC4_0 : C ^ 4 % 8 = 0 := Nat.mod_eq_zero_of_dvd (heven_four C h2C)
    have h8AB : 8 ∣ A + B := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨h2C, h8AB⟩
