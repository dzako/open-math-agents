import OMAStatements.S_oeis_a346659

open OMA.S_oeis_a346659 Nat

-- A square divisor accounts for both prime factors, counted with multiplicity.
private lemma squareProduct {p q l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hd : l ^ 2 ∣ p * q) : p * q = l ^ 2 := by
  have h := (hl.pow_dvd_iff_le_factorization (mul_ne_zero hp.ne_zero hq.ne_zero)).mp hd
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero] at h
  by_cases a : p = l <;> by_cases b : q = l <;>
    simp [Finsupp.add_apply, hp.factorization, hq.factorization, hl.factorization_self, a, b, pow_two] at h ⊢

theorem OMA.solution : type_of% @OMA.S_oeis_a346659.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨r, hr, hp, hm⟩ := forall_exists_prime_gt_and_modEq N
    (q := 225) (a := 173) (by decide) (by decide)
  change r % 225 = 173 at hm
  refine ⟨r, ⟨hp, ?_⟩, hr⟩
  rintro ⟨a, b, ha, hb, h | h⟩
  · have := squareProduct ha hb prime_three (by omega : 3 ^ 2 ∣ a * b)
    omega
  · have := squareProduct ha hb prime_five (by omega : 5 ^ 2 ∣ a * b)
    omega
