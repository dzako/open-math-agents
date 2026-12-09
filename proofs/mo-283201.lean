import OMAStatements.S_mo_283201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hnd hL hQ
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (p : ℤ) ≠ 0 := hP.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro h
    apply hnd
    exact dvd_sub (dvd_pow h two_ne_zero) (Dvd.intro (4 * n) (by ring))
  have q10 := hQ 1 0
  have q01 := hQ 0 1
  have q11 := hQ 1 1
  have hs2 : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by
    linear_combination (-1 : ℤ) * q10
  have hs0 : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by
    linear_combination (-1 : ℤ) * q01
  have e1 : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
    linear_combination q10 + q01 - q11
  have hdisc : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀)
      = (m ^ 2 - 4 * p * n) * (u₁ * v₂ - u₂ * v₁) ^ 2 := by
    have h0 : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀)
        = (p * s₁) ^ 2 - 4 * (p * s₂) * (p * s₀) := by ring
    rw [h0, e1, hs2, hs0]
    ring
  obtain ⟨a, b, hab1, hab2⟩ := (hL (p : ℤ) 0).mp (Dvd.intro m (by ring))
  obtain ⟨a', b', hab1', hab2'⟩ := (hL 0 (p : ℤ)).mp (Dvd.intro n (by ring))
  obtain ⟨a'', b'', hn'', hm''⟩ := (hL n (-m)).mp (Dvd.intro 0 (by ring))
  have hd1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hL u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have hd2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hL u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  have hmΔ : (p : ℤ) ∣ m * (u₁ * v₂ - u₂ * v₁) := by
    have h0 : m * (u₁ * v₂ - u₂ * v₁) = (m * u₁ + n * v₁) * v₂ - (m * u₂ + n * v₂) * v₁ := by
      ring
    rw [h0]
    exact dvd_sub (Dvd.dvd.mul_right hd1 _) (Dvd.dvd.mul_right hd2 _)
  obtain ⟨δ, hδ⟩ := (hP.dvd_or_dvd hmΔ).resolve_left hpm
  have hε : (a * b' - a' * b) * (u₁ * v₂ - u₂ * v₁) = (p : ℤ) ^ 2 := by
    have h0 : (a * b' - a' * b) * (u₁ * v₂ - u₂ * v₁)
        = (a * u₁ + b * u₂) * (a' * v₁ + b' * v₂) - (a * v₁ + b * v₂) * (a' * u₁ + b' * u₂) := by
      ring
    rw [h0, ← hab1, ← hab2, ← hab1', ← hab2']
    ring
  have hεδ : (a * b' - a' * b) * δ = (p : ℤ) := by
    rw [hδ] at hε
    have h0 : (p : ℤ) * ((a * b' - a' * b) * δ) = p * p := by linear_combination hε
    exact mul_left_cancel₀ hP0 h0
  have hδ2 : δ ^ 2 = 1 := by
    have hdvd : (p : ℤ) ∣ (a * b' - a' * b) * δ := ⟨1, by rw [hεδ, mul_one]⟩
    rcases hP.dvd_or_dvd hdvd with ⟨ε', hε'⟩ | ⟨δ', hδ'⟩
    · have h1 : δ * ε' = 1 := by
        rw [hε'] at hεδ
        have h0 : (p : ℤ) * (δ * ε') = p * 1 := by linear_combination hεδ
        exact mul_left_cancel₀ hP0 h0
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> norm_num
    · exfalso
      have h1 : (a * b' - a' * b) * δ' = 1 := by
        rw [hδ'] at hεδ
        have h0 : (p : ℤ) * ((a * b' - a' * b) * δ') = p * 1 := by linear_combination hεδ
        exact mul_left_cancel₀ hP0 h0
      have hε2 : (a * b' - a' * b) ^ 2 = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> norm_num
      have hv1 : v₁ = (p : ℤ) * (-(a * b' - a' * b) * b) := by
        have h3 : (a * b' - a' * b) * v₁ = -(b * p) := by
          have h0 : (a * b' - a' * b) * v₁
              = b' * (a * v₁ + b * v₂) - b * (a' * v₁ + b' * v₂) := by ring
          rw [h0, ← hab2, ← hab2']
          ring
        calc v₁ = (a * b' - a' * b) ^ 2 * v₁ := by rw [hε2, one_mul]
          _ = (a * b' - a' * b) * ((a * b' - a' * b) * v₁) := by ring
          _ = (p : ℤ) * (-(a * b' - a' * b) * b) := by
            rw [h3]
            ring
      have hv2 : v₂ = (p : ℤ) * ((a * b' - a' * b) * a) := by
        have h3 : (a * b' - a' * b) * v₂ = a * p := by
          have h0 : (a * b' - a' * b) * v₂
              = a * (a' * v₁ + b' * v₂) - a' * (a * v₁ + b * v₂) := by ring
          rw [h0, ← hab2, ← hab2']
          ring
        calc v₂ = (a * b' - a' * b) ^ 2 * v₂ := by rw [hε2, one_mul]
          _ = (a * b' - a' * b) * ((a * b' - a' * b) * v₂) := by ring
          _ = (p : ℤ) * ((a * b' - a' * b) * a) := by
            rw [h3]
            ring
      apply hpm
      have hm3 : m = -(a'' * v₁ + b'' * v₂) := by linarith
      rw [hm3, hv1, hv2]
      exact ⟨-(a'' * (-(a * b' - a' * b) * b) + b'' * ((a * b' - a' * b) * a)), by ring⟩
  rw [hδ] at hdisc
  have hfin : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (p : ℤ) ^ 2 * (m ^ 2 - 4 * p * n) := by
    rw [hdisc]
    have h0 : (m ^ 2 - 4 * p * n) * ((p : ℤ) * δ) ^ 2
        = (p : ℤ) ^ 2 * (m ^ 2 - 4 * p * n) * δ ^ 2 := by ring
    rw [h0, hδ2, mul_one]
  exact mul_left_cancel₀ (pow_ne_zero 2 hP0) hfin
