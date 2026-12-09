import OMAStatements.S_mo_450223
import Mathlib

/-!
Since `card F ≡ 1 mod 3`, the unit group (of order `card F - 1`) has an element `ω` of order 3
by Cauchy's theorem. Then `ω ^ 2 + ω + 1 = 0`, so `(2ω + 1) ^ 2 = -3` and
`-432 = (12 (2ω + 1)) ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  have hdvd : 3 ∣ Nat.card Fˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    omega
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card' (hp := ⟨Nat.prime_three⟩) 3 hdvd
  have h3 : (ω : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hω, pow_orderOf_eq_one, Units.val_one]
  have h1 : (ω : F) ≠ 1 := by
    intro h1
    have : ω = 1 := Units.val_eq_one.1 h1
    rw [this, orderOf_one] at hω
    norm_num at hω
  have h2 : (ω : F) ^ 2 + ω + 1 = 0 := by
    have : ((ω : F) - 1) * ((ω : F) ^ 2 + ω + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · exact h
  exact ⟨12 * (2 * ω + 1), by linear_combination (-576 : F) * h2⟩
