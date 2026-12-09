import OMAStatements.S_mo_472643
import Mathlib
theorem hq2aux_472643_dvd16 (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hℓ2 : ℓ ≠ 2) (x : ℤ)
    (h : (ℓ : ℤ) ∣ 16 * x) : (ℓ : ℤ) ∣ x := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  rcases hp.dvd_or_dvd h with h1 | h1
  · exfalso
    have h2 : (ℓ : ℤ) ∣ 2 ^ 4 := by norm_num; exact h1
    have h3 := hp.dvd_of_dvd_pow h2
    have h4 : ℓ ∣ 2 := by exact_mod_cast h3
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h4
    exact hℓ2 this
  · exact h1

open OMA.S_mo_472643 in
theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hp hp5 hℓ hℓ2 ⟨hab, hac, hbc⟩ hsum
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  have hcp : c ^ p = -(a ^ p + b ^ p) := by linarith
  have hΔ : (freyCurve a b p).Δ = 16 * ((a * b * c) ^ p) ^ 2 := by
    have e : ((a * b * c) ^ p) ^ 2 = (a ^ p) ^ 2 * (b ^ p) ^ 2 * (c ^ p) ^ 2 := by ring
    rw [e, hcp]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, freyCurve]
    ring
  have hc4 : (freyCurve a b p).c₄ = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, freyCurve]
    ring
  have hnu : ¬ IsUnit (ℓ : ℤ) := hP.not_unit
  have hp0 : p ≠ 0 := by omega
  constructor
  · intro hn hd
    rw [hΔ] at hd
    have h1 := hq2aux_472643_dvd16 ℓ hℓ hℓ2 _ hd
    exact hn (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow h1))
  · intro hd hd4
    rw [hc4] at hd4
    have h1 := hq2aux_472643_dvd16 ℓ hℓ hℓ2 _ hd4
    rcases hP.dvd_or_dvd hd with h2 | h2
    · rcases hP.dvd_or_dvd h2 with h3 | h3
      · -- ℓ ∣ a
        have ha : (ℓ : ℤ) ∣ a ^ p := dvd_pow h3 hp0
        have hb : (ℓ : ℤ) ∣ (b ^ p) ^ 2 := by
          have : (b ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) - a ^ p * (a ^ p + b ^ p) := by
            ring
          rw [this]
          exact dvd_sub h1 (dvd_mul_of_dvd_left ha _)
        exact hnu (hab.isUnit_of_dvd' h3 (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow hb)))
      · -- ℓ ∣ b
        have hb : (ℓ : ℤ) ∣ b ^ p := dvd_pow h3 hp0
        have ha : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
          have : (a ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) - b ^ p * (a ^ p + b ^ p) := by
            ring
          rw [this]
          exact dvd_sub h1 (dvd_mul_of_dvd_left hb _)
        exact hnu (hab.isUnit_of_dvd' (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow ha)) h3)
    · -- ℓ ∣ c
      have hc : (ℓ : ℤ) ∣ c ^ p := dvd_pow h2 hp0
      have hab' : (ℓ : ℤ) ∣ a ^ p * b ^ p := by
        have : a ^ p * b ^ p = (c ^ p) ^ 2 - ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
          rw [hcp]; ring
        rw [this]
        exact dvd_sub (dvd_pow hc two_ne_zero) h1
      rcases hP.dvd_or_dvd hab' with h3 | h3
      · exact hnu (hac.isUnit_of_dvd' (hP.dvd_of_dvd_pow h3) h2)
      · exact hnu (hbc.isUnit_of_dvd' (hP.dvd_of_dvd_pow h3) h2)
