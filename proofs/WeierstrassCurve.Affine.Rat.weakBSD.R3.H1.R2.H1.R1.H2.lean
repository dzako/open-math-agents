import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro a N h1 hmul
  have hpow : ∀ p r : ℕ, p * p ^ (r + 1) = p ^ (r + 2) := fun p r => by ring
  have hdiv : ∀ p r : ℕ, p.Prime → p ^ (r + 2) / p ^ 2 = p ^ r := by
    intro p r hp
    rw [show r + 2 = r + 2 from rfl, pow_add, Nat.mul_div_cancel _ (pow_pos hp.pos 2)]
  have hgcd : ∀ p r : ℕ, p.gcd (p ^ (r + 1)) = p := fun p r =>
    Nat.gcd_eq_left (dvd_pow_self p (Nat.succ_ne_zero r))
  refine ⟨fun m n hmn => ?_, fun p r hp hpN => ?_, fun p r hp hpN => ?_⟩
  · have h := hmul m n
    rw [Nat.Coprime.gcd_eq_one hmn, Nat.divisors_one, Finset.sum_singleton,
      if_pos (Nat.coprime_one_left N)] at h
    simp at h
    exact h.symm
  · have h := hmul p (p ^ (r + 1))
    rw [hgcd, Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.one_lt.ne'),
      if_pos (Nat.coprime_one_left N), if_pos ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN),
      hpow, hdiv p r hp] at h
    simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one] at h
    linear_combination -h
  · have h := hmul p (p ^ (r + 1))
    rw [hgcd, Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.one_lt.ne'),
      if_pos (Nat.coprime_one_left N),
      if_neg (fun hc => (Nat.Prime.coprime_iff_not_dvd hp).1 hc hpN), hpow] at h
    simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one, add_zero] at h
    exact h.symm
