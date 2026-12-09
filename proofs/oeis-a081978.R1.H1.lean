import OMAReductions.R_oeis_a081978_R1

/-!
Finite bounded verification of `OMA.R_oeis_a081978_R1.H1` for `2 ≤ j ≤ 10`.
We establish two tiny divisor-counting lemmas (`card_divisors_prime_pow` and
`card_divisors_mul_of_coprime`) and apply them to explicit prime factorizations
of the triangular numbers `tri m` for `m ∈ {3, 7, 11, 31, 23, 127, 15, 24, 32}`.
-/

namespace OMA.P_oeis_a081978_R1_H1

private lemma card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (Nat.divisors (p ^ k)).card = k + 1 := by
  have hpow_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have heq : Nat.divisors (p ^ k) = (Finset.range (k + 1)).image (fun i => p ^ i) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hd, _⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨pow_dvd_pow p (by omega), hpow_ne⟩
  have hinj : Function.Injective (fun i : ℕ => p ^ i) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (Nat.pow_lt_pow_right hp.one_lt hlt).ne hij
    · exact (Nat.pow_lt_pow_right hp.one_lt hlt).ne' hij
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma card_divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have heq : Nat.divisors (a * b) =
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hd, _⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
      exact ⟨(x, y), ⟨⟨hx, ha⟩, ⟨hy, hb⟩⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hx hy, hab⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(a.divisors ×ˢ b.divisors) := by
    intro p hp q hq heq_mul
    dsimp only at heq_mul
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hp hq
    have hcop_pq : Nat.Coprime p.1 q.2 := hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hq.2.1
    have hcop_qp : Nat.Coprime q.1 p.2 := hcop.coprime_dvd_left hq.1.1 |>.coprime_dvd_right hp.2.1
    have hpq1 : p.1 ∣ q.1 := hcop_pq.dvd_of_dvd_mul_right ⟨p.2, heq_mul.symm⟩
    have hqp1 : q.1 ∣ p.1 := hcop_qp.dvd_of_dvd_mul_right ⟨q.2, heq_mul⟩
    have h1 : p.1 = q.1 := Nat.dvd_antisymm hpq1 hqp1
    have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero ha)
    have h2 : p.2 = q.2 := by
      rw [h1] at heq_mul
      exact mul_left_cancel₀ (by omega : q.1 ≠ 0) heq_mul
    exact Prod.ext h1 h2
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_product]

private lemma card_divisors_p2 {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (Nat.divisors (p ^ a * q ^ b)).card = (a + 1) * (b + 1) := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow a b
  rw [card_divisors_mul_of_coprime (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero) hcop,
    card_divisors_prime_pow hp, card_divisors_prime_pow hq]

private lemma card_divisors_p3 {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (Nat.divisors (p ^ a * q ^ b * r ^ c)).card = (a + 1) * (b + 1) * (c + 1) := by
  have hcop1 : Nat.Coprime (p ^ a) (q ^ b) := ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hcop2 : Nat.Coprime (p ^ a * q ^ b) (r ^ c) :=
    (((Nat.coprime_primes hp hr).mpr hpr).pow a c).mul_left (((Nat.coprime_primes hq hr).mpr hqr).pow b c)
  rw [card_divisors_mul_of_coprime (mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero))
      (pow_ne_zero c hr.ne_zero) hcop2,
    card_divisors_p2 hp hq hpq, card_divisors_prime_pow hr]

theorem solve : OMA.R_oeis_a081978_R1.H1 := by
  intro j hgt hle
  interval_cases j
  · refine ⟨3, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 3 = 2 ^ 1 * 3 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p2 (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨7, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 7 = 2 ^ 2 * 7 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p2 (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨11, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 11 = 2 ^ 1 * 3 ^ 1 * 11 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨31, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 31 = 2 ^ 4 * 31 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p2 (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨23, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 23 = 2 ^ 2 * 3 ^ 1 * 23 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨127, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 127 = 2 ^ 6 * 127 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p2 (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨15, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 15 = 2 ^ 3 * 3 ^ 1 * 5 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨24, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 24 = 2 ^ 2 * 3 ^ 1 * 5 ^ 2 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · refine ⟨32, by decide, ?_⟩
    rw [show OMA.S_oeis_a081978.tri 32 = 2 ^ 4 * 3 ^ 1 * 11 ^ 1 by norm_num [OMA.S_oeis_a081978.tri],
      card_divisors_p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

end OMA.P_oeis_a081978_R1_H1

/-- Every `j` with `1 < j ≤ 10` admits a positive triangular number with `2 * j` divisors. -/
theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 :=
  OMA.P_oeis_a081978_R1_H1.solve
