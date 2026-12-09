import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1

theorem L1 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n := by
  intro a N h m n hmn
  have h1 := h m n
  rw [Nat.Coprime.gcd_eq_one hmn, Nat.divisors_one, Finset.sum_singleton,
    if_pos (Nat.coprime_one_left N)] at h1
  simp only [one_pow, Nat.div_one, Nat.cast_one, one_mul] at h1
  first
    | exact h1.symm
    | simpa using h1.symm

theorem L2 : ∀ (p r : ℕ), p.gcd (p ^ (r + 1)) = p := by
  intro p r
  exact Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero r))

theorem L3 : ∀ (p r : ℕ), p.Prime → p * p ^ (r + 1) / p ^ 2 = p ^ r := by
  intro p r hp
  rw [show p * p ^ (r + 1) = p ^ r * p ^ 2 by ring]
  exact Nat.mul_div_cancel _ (pow_pos hp.pos 2)

theorem L4 : ∀ (p r : ℕ), p * p ^ (r + 1) = p ^ (r + 2) := by
  intro p r
  ring

theorem L5 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ p r : ℕ, p.Prime → a p * a (p ^ (r + 1)) = (if Nat.Coprime 1 N then ((1 : ℕ) : ℂ) * a (p ^ (r + 2) / 1 ^ 2) else 0) + (if p.Coprime N then (p : ℂ) * a (p ^ r) else 0) := by
  intro a N h p r hp
  have := h p (p ^ (r + 1))
  rw [L2 p r, Nat.Prime.divisors hp, Finset.sum_pair (Nat.ne_of_lt hp.one_lt), L3 p r hp, L4 p r] at this
  exact this

theorem L6 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ p r : ℕ, p.Prime → ¬ p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r) := by
  intro a N h p r hp hN
  have hc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).2 hN
  have h1 : Nat.Coprime 1 N := Nat.coprime_one_left N
  have := L5 a N h p r hp
  rw [if_pos h1, if_pos hc] at this
  simp only [one_pow, Nat.div_one, Nat.cast_one, one_mul] at this
  linear_combination -this

theorem L7 : ∀ (a : ℕ → ℂ) (N : ℕ), (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors, if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) → ∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) := by
  intro a N h p r hp hN
  have hc : ¬ p.Coprime N := fun hcop => ((Nat.Prime.coprime_iff_not_dvd hp).1 hcop) hN
  have h1 : Nat.Coprime 1 N := Nat.coprime_one_left N
  have := L5 a N h p r hp
  rw [if_pos h1, if_neg hc] at this
  simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one, add_zero] at this
  linear_combination -this

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H2 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H2
  intro a N h1 h
  exact ⟨L1 a N h, fun p r hp hN => L6 a N h p r hp hN, fun p r hp hN => L7 a N h p r hp hN⟩
