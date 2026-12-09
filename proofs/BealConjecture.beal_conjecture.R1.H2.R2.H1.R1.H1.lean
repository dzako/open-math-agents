import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p q x y w hp hq hp2 hpq hx hy _ hcop heq
  have h1 := hcop.pow (m := p) (n := q)
  have h2 := h1.add_mul_left_right 1
  have h3 := h1.symm.add_mul_left_right 1
  rw [mul_one, add_comm, heq] at h2
  rw [mul_one, heq] at h3
  have hc : ∀ {a : ℤ} {k}, 0 < k → IsCoprime (a ^ k) (w ^ 4 : ℤ) → a.natAbs.Coprime w := fun hk h => by
    simpa using Int.isCoprime_iff_nat_coprime.1 ((IsCoprime.pow_left_iff hk).1 ((IsCoprime.pow_right_iff (by norm_num)).1 h))
  have hcases :
      x.natAbs ^ p + y.natAbs ^ q = w ^ 4 ∨
        x.natAbs ^ p = y.natAbs ^ q + w ^ 4 ∨
        y.natAbs ^ q = x.natAbs ^ p + w ^ 4 := by
    have := pow_pos (Int.natAbs_pos.2 hx) p
    have := pow_pos (Int.natAbs_pos.2 hy) q
    rcases Int.natAbs_eq x with h | h <;> rcases Int.natAbs_eq y with h' | h' <;> rw [h, h'] at heq <;>
      (try simp only [(hp.odd_of_ne_two (by omega)).neg_pow, (hq.odd_of_ne_two (by omega)).neg_pow] at heq) <;> norm_cast at heq <;> omega
  refine ⟨Int.natAbs_pos.2 hx, Int.natAbs_pos.2 hy, Int.isCoprime_iff_nat_coprime.1 hcop, hc hp.pos h2, hc hq.pos h3, ?_, hcases⟩
  rw [← even_iff_two_dvd]
  rcases hcases with h | h | h <;> have := congrArg Even h <;>
    simp [Nat.even_add, Nat.even_mul, Nat.even_pow, hp.ne_zero, hq.ne_zero] at this ⊢ <;> tauto
