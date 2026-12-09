import OMAReductions.R_oeis_a067843_R1_H2_R1

-- Step oeis-a067843.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a067843.R1.H2.R1
-- Credit: @MBimrose
-- H1 := ∀ m : ℕ, 1 ≤ m → Nat.totient (2 * 3 ^ m - 1) ≠ 3 ^ m - 1
--
-- Proof idea (elementary, no Lehmer theory needed).  Put N = 2 * 3 ^ m - 1, so N % 3 = 2 and the
-- equation reads N = 2 * φ(N) + 1.
-- (1) N is squarefree: p ^ 2 ∣ N would give p ∣ φ(p ^ 2) ∣ φ(N) and p ∣ N, hence p ∣ N - 2φ(N) = 1.
-- (2) No prime p ≡ 1 (mod 3) divides N: then 3 ∣ p - 1 ∣ φ(N), so N = 2φ(N) + 1 ≡ 1 (mod 3),
--     contradicting N ≡ 2 (mod 3).  Also 3 ∤ N.  So every prime factor of N is ≡ 2 (mod 3).
-- (3) Hence φ(N) = ∏_{p ∣ N} (p - 1) ≡ 1 ^ ω(N) = 1 (mod 3) (squarefree + product formula),
--     while N = 2φ(N) + 1 with N ≡ 2 (mod 3) forces φ(N) ≡ 2 (mod 3).  Contradiction.

open scoped BigOperators

/-- Congruence of products mod `n` from a congruence of the factors. -/
lemma a067843_h2r1h1_mul_mod_congr {n a a' b b' : ℕ}
    (h1 : a % n = a' % n) (h2 : b % n = b' % n) :
    (a * b) % n = (a' * b') % n :=
  Nat.ModEq.mul h1 h2

/-- Congruence of `Finset` products mod `3` from a congruence of the factors. -/
lemma a067843_h2r1h1_prod_congr {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = g x % 3) :
    (∏ x ∈ s, f x) % 3 = (∏ x ∈ s, g x) % 3 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact a067843_h2r1h1_mul_mod_congr (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- Euler's product formula for squarefree `N`.  (Same one-line derivation as the merged file
`reductions/oeis-a067843.R1.H1.R2.lean`.) -/
lemma a067843_h2r1h1_totient_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]

/-- Key lemma: there is no `N` with `N ≡ 2 (mod 3)` and `N = 2 * φ(N) + 1`. -/
theorem a067843_h2r1h1_no_counterexample (N : ℕ) (hN3 : N % 3 = 2)
    (hN : N = 2 * Nat.totient N + 1) : False := by
  have hN0 : N ≠ 0 := by omega
  -- (1) `N` is squarefree.
  have hsq : Squarefree N := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpp' : p ^ 2 ∣ N := by rw [pow_two]; exact hpp
    have hpt : p ∣ Nat.totient N := by
      have hdiv : Nat.totient (p ^ 2) ∣ Nat.totient N := Nat.totient_dvd_of_dvd hpp'
      rw [Nat.totient_prime_pow hp (by norm_num)] at hdiv
      exact (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) (p - 1)).trans hdiv
    have hpN : p ∣ N := (dvd_mul_right p p).trans hpp
    have h2t : p ∣ 2 * Nat.totient N := Dvd.dvd.mul_left hpt 2
    rw [hN] at hpN
    have h1 : p ∣ 1 := (Nat.dvd_add_right h2t).mp hpN
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  -- (2) Every prime factor of `N` is `2` mod `3`.
  have hall : ∀ p ∈ N.primeFactors, p % 3 = 2 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hp3 : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    have hp0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hp3' : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3p).symm
      have h3N : 3 ∣ N := hp3' ▸ hpN
      have h0N : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3N
      omega
    have hp1 : p % 3 ≠ 1 := by
      intro h1
      have h31 : 3 ∣ p - 1 := by
        apply Nat.dvd_of_mod_eq_zero
        omega
      have ht : Nat.totient p ∣ Nat.totient N := Nat.totient_dvd_of_dvd hpN
      rw [Nat.totient_prime hpp] at ht
      have h3t : 3 ∣ Nat.totient N := h31.trans ht
      obtain ⟨c, hc⟩ := h3t
      have hN1 : N % 3 = 1 := by omega
      omega
    omega
  -- (3) `φ(N) ≡ 1 (mod 3)`, but `N = 2φ(N) + 1` with `N ≡ 2 (mod 3)` gives `φ(N) ≡ 2 (mod 3)`.
  have hphi1 : Nat.totient N % 3 = 1 := by
    rw [a067843_h2r1h1_totient_eq_prod_of_squarefree hsq]
    have hcongr : (∏ p ∈ N.primeFactors, (p - 1)) % 3 =
        (∏ _p ∈ N.primeFactors, (1 : ℕ)) % 3 :=
      a067843_h2r1h1_prod_congr (g := fun _ => 1) (fun p hp => by
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        have := hall p hp
        omega)
    rw [hcongr]
    simp
  have hphi2 : Nat.totient N % 3 = 2 := by omega
  omega

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1.H1 := by
  intro m hm heq
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine a067843_h2r1h1_no_counterexample (2 * 3 ^ m - 1) ?_ ?_
  · have hm1 : 3 ^ m = 3 * 3 ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  · rw [heq]
    omega
