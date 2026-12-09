import OMAReductions.R_oeis_a259916_R1

namespace OMA.P_oeis_a259916_R1_H1

open ArithmeticFunction

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 40).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 39) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 1451) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 39 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

private lemma sigma_prime_pow_eq (p : ℕ) (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = geomSum p e := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp,
    Finset.sum_map, Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [Finset.sum_range_succ, ih, geomSum]

private def evalProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalProd rest

private def evalSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => geomSum p e * evalSig rest

private def evalPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p ^ (e - 1) * (p - 1)) * evalPhi rest

private def validFact : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    decide (p ≤ 1451) && isPrimeB p && decide (1 ≤ e) &&
    rest.all (fun pe => decide (p < pe.1)) && validFact rest

private lemma coprime_evalProd {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), validFact L = true → L.all (fun pe => decide (p < pe.1)) = true →
      Nat.Coprime p (evalProd L)
  | [], _, _ => Nat.coprime_one_right p
  | (q, e) :: rest, hval, hlt => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    have hq : q.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    exact Nat.Coprime.mul_right (hpq.pow_right e) (coprime_evalProd hp rest hval.2 hlt.2)

private lemma evalProd_pos : ∀ L : List (ℕ × ℕ), validFact L = true → 0 < evalProd L
  | [], _ => by simp [evalProd]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    exact Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero e hp.ne_zero)) (evalProd_pos rest hval.2)

private lemma sigma_evalProd : ∀ L : List (ℕ × ℕ), validFact L = true →
    sigma 1 (evalProd L) = evalSig L
  | [], _ => by simp [evalProd, evalSig]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    have hcop : Nat.Coprime (p ^ e) (evalProd rest) :=
      (coprime_evalProd hp rest hval.2 hval.1.2).pow_left e
    simp only [evalProd, evalSig]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime_pow_eq p hp e, sigma_evalProd rest hval.2]

private lemma totient_evalProd : ∀ L : List (ℕ × ℕ), validFact L = true →
    Nat.totient (evalProd L) = evalPhi L
  | [], _ => by simp [evalProd, evalPhi]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrimeB_sound hval.1.1.1.1 hval.1.1.1.2
    have hcop : Nat.Coprime (p ^ e) (evalProd rest) :=
      (coprime_evalProd hp rest hval.2 hval.1.2).pow_left e
    simp only [evalProd, evalPhi]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hval.1.1.2, totient_evalProd rest hval.2]

private def witnesses : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ) := [
  (1, [], [], 1, 1),
  (2, [], [(2, 1)], 1, 1),
  (3, [(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 2), (5, 1), (7, 1)], 24, 12),
  (4, [(3, 1)], [(2, 2), (3, 1)], 2, 2),
  (5, [], [(5, 1)], 1, 2),
  (6, [(2, 1), (5, 1), (17, 1)], [(2, 2), (3, 1), (5, 1), (17, 1)], 18, 16),
  (7, [(3, 4)], [(3, 4), (7, 1)], 11, 18),
  (8, [], [(2, 3)], 1, 2),
  (9, [(2, 1), (5, 1), (7, 1)], [(2, 1), (3, 2), (5, 1), (7, 1)], 12, 12),
  (10, [], [(2, 1), (5, 1)], 1, 2),
  (11, [(2, 4), (5, 2)], [(2, 4), (5, 2), (11, 1)], 31, 40),
  (12, [], [(2, 2), (3, 1)], 1, 2),
  (13, [(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)], 24, 24),
  (14, [(3, 4)], [(2, 1), (3, 4), (7, 1)], 11, 18),
  (15, [(3, 1), (7, 1), (17, 1)], [(3, 2), (5, 1), (7, 1), (17, 1)], 24, 48),
  (16, [(3, 1)], [(2, 4), (3, 1)], 2, 4),
  (17, [], [(17, 1)], 1, 4),
  (18, [(7, 1), (17, 1)], [(2, 1), (3, 2), (7, 1), (17, 1)], 12, 24),
  (19, [(3, 1)], [(3, 1), (19, 1)], 2, 6),
  (20, [(3, 1)], [(2, 2), (3, 1), (5, 1)], 2, 4),
  (21, [(3, 1)], [(3, 2), (7, 1)], 2, 6),
  (22, [(3, 1), (7, 1), (31, 1)], [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1)], 32, 60),
  (23, [(2, 1), (5, 1), (199, 1)], [(2, 1), (5, 1), (23, 1), (199, 1)], 60, 132),
  (24, [(2, 1), (5, 1), (17, 1)], [(2, 4), (3, 1), (5, 1), (17, 1)], 18, 32),
  (25, [(2, 1), (3, 1), (11, 1)], [(2, 1), (3, 1), (5, 2), (11, 1)], 12, 20),
  (26, [(2, 1), (5, 1), (7, 1)], [(2, 2), (5, 1), (7, 1), (13, 1)], 12, 24),
  (27, [(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 4), (5, 1), (7, 1)], 24, 36),
  (28, [(2, 2), (13, 1), (17, 1)], [(2, 4), (7, 1), (13, 1), (17, 1)], 42, 96),
  (29, [(2, 1), (3, 1), (5, 1), (127, 1)], [(2, 1), (3, 1), (5, 1), (29, 1), (127, 1)], 96, 168),
  (30, [(3, 1), (7, 1), (17, 1)], [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)], 24, 48),
  (31, [(2, 1), (13, 1), (41, 1)], [(2, 1), (13, 1), (31, 1), (41, 1)], 42, 120),
  (32, [], [(2, 5)], 1, 4),
  (33, [(7, 1), (31, 1)], [(3, 1), (7, 1), (11, 1), (31, 1)], 16, 60),
  (34, [], [(2, 1), (17, 1)], 1, 4),
  (35, [(3, 4)], [(3, 4), (5, 1), (7, 1)], 11, 36),
  (36, [(3, 1)], [(2, 2), (3, 3)], 2, 6),
  (37, [], [(37, 1)], 1, 6),
  (38, [(3, 1)], [(2, 1), (3, 1), (19, 1)], 2, 6),
  (39, [(2, 1), (5, 1), (7, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)], 12, 24),
  (40, [], [(2, 3), (5, 1)], 1, 4),
  (41, [(2, 1), (11, 1)], [(2, 1), (11, 1), (41, 1)], 6, 20),
  (42, [(3, 1)], [(2, 1), (3, 2), (7, 1)], 2, 6),
  (43, [(2, 3), (7, 1), (29, 1)], [(2, 3), (7, 1), (29, 1), (43, 1)], 60, 168),
  (44, [(7, 1), (31, 1)], [(2, 2), (7, 1), (11, 1), (31, 1)], 16, 60),
  (45, [(7, 1), (17, 1)], [(3, 2), (5, 1), (7, 1), (17, 1)], 12, 48),
  (46, [(17, 1), (199, 1)], [(2, 1), (17, 1), (23, 1), (199, 1)], 60, 264),
  (47, [(2, 1), (5, 1), (1151, 1)], [(2, 1), (5, 1), (47, 1), (1151, 1)], 144, 460),
  (48, [], [(2, 4), (3, 1)], 1, 4),
  (49, [(2, 2), (7, 1), (13, 1)], [(2, 2), (7, 3), (13, 1)], 28, 84),
  (50, [(2, 1), (11, 1)], [(2, 2), (5, 2), (11, 1)], 6, 20),
  (51, [(2, 1), (3, 1), (5, 1), (7, 1)], [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)], 24, 48),
  (52, [(3, 4)], [(2, 2), (3, 4), (13, 1)], 11, 36),
  (53, [(7, 1), (1249, 1)], [(7, 1), (53, 1), (1249, 1)], 100, 624),
  (54, [(2, 1), (5, 1), (17, 1)], [(2, 2), (3, 3), (5, 1), (17, 1)], 18, 48),
  (55, [(2, 1), (3, 1), (5, 1), (17, 1)], [(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)], 36, 80),
  (56, [(3, 4)], [(2, 3), (3, 4), (7, 1)], 11, 36),
  (57, [], [(3, 1), (19, 1)], 1, 6),
  (58, [(2, 1), (5, 1), (127, 1)], [(2, 2), (5, 1), (29, 1), (127, 1)], 48, 168),
  (59, [(2, 1), (1451, 1)], [(2, 1), (59, 1), (1451, 1)], 66, 290),
  (60, [], [(2, 2), (3, 1), (5, 1)], 1, 4),
  (61, [(5, 1), (7, 1), (11, 1)], [(5, 1), (7, 1), (11, 1), (61, 1)], 24, 120),
  (62, [(3, 1), (5, 1), (7, 1), (11, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1)], 48, 120),
  (63, [], [(3, 2), (7, 1)], 1, 6),
  (64, [(3, 1)], [(2, 6), (3, 1)], 2, 8),
  (65, [(3, 1), (7, 1), (17, 1)], [(3, 1), (5, 1), (7, 1), (13, 1), (17, 1)], 24, 96),
  (66, [(7, 1), (31, 1)], [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1)], 16, 60),
  (67, [(2, 1), (3, 1), (7, 1), (23, 1)], [(2, 1), (3, 1), (7, 1), (23, 1), (67, 1)], 48, 132),
  (68, [(3, 1)], [(2, 2), (3, 1), (17, 1)], 2, 8),
  (69, [(3, 1), (7, 1), (199, 1)], [(3, 2), (7, 1), (23, 1), (199, 1)], 80, 396),
  (70, [(3, 4)], [(2, 1), (3, 4), (5, 1), (7, 1)], 11, 36),
  (71, [(31, 1), (337, 1)], [(31, 1), (71, 1), (337, 1)], 104, 840),
  (72, [(7, 1), (17, 1)], [(2, 3), (3, 2), (7, 1), (17, 1)], 12, 48),
  (73, [(3, 1)], [(3, 1), (73, 1)], 2, 12),
  (74, [], [(2, 1), (37, 1)], 1, 6),
  (75, [(2, 1), (11, 1)], [(2, 1), (3, 1), (5, 2), (11, 1)], 6, 20),
  (76, [], [(2, 2), (19, 1)], 1, 6),
  (77, [(2, 1), (3, 1), (5, 1), (31, 1)], [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1)], 48, 120),
  (78, [(7, 1), (17, 1)], [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)], 12, 48),
  (79, [(2, 1), (7, 1), (53, 1)], [(2, 1), (7, 1), (53, 1), (79, 1)], 36, 156),
  (80, [(3, 1)], [(2, 4), (3, 1), (5, 1)], 2, 8),
  (81, [(2, 1), (5, 1), (7, 1)], [(2, 1), (3, 4), (5, 1), (7, 1)], 12, 36),
  (82, [(2, 1), (3, 1), (11, 1)], [(2, 2), (3, 1), (11, 1), (41, 1)], 12, 40),
  (83, [(3, 3), (73, 1), (739, 1)], [(3, 3), (73, 1), (83, 1), (739, 1)], 1480, 8856),
  (84, [(2, 1), (3, 1), (5, 1), (17, 1)], [(2, 3), (3, 2), (5, 1), (7, 1), (17, 1)], 36, 96),
  (85, [], [(5, 1), (17, 1)], 1, 8),
  (86, [(3, 1), (7, 1), (127, 1)], [(2, 1), (3, 1), (7, 1), (43, 1), (127, 1)], 64, 252),
  (87, [(2, 1), (5, 1), (127, 1)], [(2, 1), (3, 1), (5, 1), (29, 1), (127, 1)], 48, 168),
  (88, [(3, 1), (7, 1), (31, 1)], [(2, 3), (3, 1), (7, 1), (11, 1), (31, 1)], 32, 120),
  (89, [(5, 1), (23, 1)], [(5, 1), (23, 1), (89, 1)], 12, 88),
  (90, [(7, 1), (17, 1)], [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)], 12, 48),
  (91, [(3, 1)], [(3, 1), (7, 1), (13, 1)], 2, 12),
  (92, [(2, 1), (5, 1), (199, 1)], [(2, 3), (5, 1), (23, 1), (199, 1)], 60, 264),
  (93, [(5, 1), (7, 1), (11, 1)], [(3, 1), (5, 1), (7, 1), (11, 1), (31, 1)], 24, 120),
  (94, [(17, 1), (1151, 1)], [(2, 1), (17, 1), (47, 1), (1151, 1)], 144, 920),
  (95, [(3, 1)], [(3, 1), (5, 1), (19, 1)], 2, 12),
  (96, [(2, 1), (5, 1), (17, 1)], [(2, 6), (3, 1), (5, 1), (17, 1)], 18, 64),
  (97, [(2, 1), (5, 1), (7, 1)], [(2, 1), (5, 1), (7, 1), (97, 1)], 12, 48),
  (98, [(7, 1), (97, 1)], [(2, 1), (7, 3), (97, 1)], 28, 168),
  (99, [(3, 1), (7, 1), (31, 1)], [(3, 3), (7, 1), (11, 1), (31, 1)], 32, 180),
  (100, [(2, 1), (3, 1), (11, 1)], [(2, 3), (3, 1), (5, 2), (11, 1)], 12, 40)
]

private def checkAll : Bool :=
  (List.range 101).all fun n =>
    decide (n = 0) ||
      match witnesses.getD (n - 1) (0, [], [], 0, 0) with
      | (n', Lk, Lkn, r1, r2) =>
        decide (n' = n) && validFact Lk && validFact Lkn &&
        decide (evalProd Lkn = evalProd Lk * n) &&
        decide (evalSig Lk = r1 * r1) && decide (evalPhi Lkn = r2 * r2)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a259916_R1_H1

theorem OMA.solution : OMA.R_oeis_a259916_R1.H1 := by
  intro n hpos hle
  have hchk := OMA.P_oeis_a259916_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a259916_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | hok
  · omega
  · cases hget : OMA.P_oeis_a259916_R1_H1.witnesses.getD (n - 1) (0, [], [], 0, 0) with
    | mk n' rest =>
      rcases rest with ⟨Lk, Lkn, r1, r2⟩
      rw [hget] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨_, hvk⟩, hvkn⟩, hprod⟩, h1⟩, h2⟩ := hok
      refine ⟨OMA.P_oeis_a259916_R1_H1.evalProd Lk,
        OMA.P_oeis_a259916_R1_H1.evalProd_pos Lk hvk, ?_, ?_⟩
      · refine ⟨r1, ?_⟩
        rw [← ArithmeticFunction.sigma_one_apply, OMA.P_oeis_a259916_R1_H1.sigma_evalProd Lk hvk, h1]
      · refine ⟨r2, ?_⟩
        rw [← hprod, OMA.P_oeis_a259916_R1_H1.totient_evalProd Lkn hvkn, h2]
