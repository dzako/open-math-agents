import OMAReductions.R_oeis_a189024_R1

/-!
# Proof of `OMA.R_oeis_a189024_R1.H1`

We exhibit a sparse increasing chain `primeChain` of `139` primes from `127` to `5023`
such that `(q_{i+1} - 1 - q_i)^2 < q_i` for every consecutive pair. For any `126 < n ≤ 5000`,
taking the largest `p ∈ primeChain` with `p ≤ n` yields `(n - p)^2 < p ≤ n`, so
`(n : ℝ) - Real.sqrt n < p`. Primality of every chain element is certified purely by kernel `rfl`
against primes `< 73` (`73^2 = 5329 > 5023`, zero `native_decide`).
-/

namespace OMA.P_oeis_a189024_R1_H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun d => decide (d = n) || decide (n % d ≠ 0))

private lemma smallPrimes_prime : ∀ d ∈ smallPrimes, d.Prime := by
  decide

private lemma mem_smallPrimes_of_lt {q : ℕ} (hq : q.Prime) (h73 : q < 73) : q ∈ smallPrimes := by
  have hcheck : ∀ x : Fin 73, x.1.Prime → x.1 ∈ smallPrimes := by decide
  exact hcheck ⟨q, h73⟩ hq

private lemma fastPrime_iff {n : ℕ} (hn : n < 5329) : fastPrime n = true ↔ n.Prime := by
  simp only [fastPrime, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hd⟩
    by_contra hnp
    have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmfsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hlt73 : n.minFac < 73 := by
      rw [← Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)]
      exact lt_of_le_of_lt hmfsq (lt_of_lt_of_le hn (by norm_num))
    rcases hd n.minFac (mem_smallPrimes_of_lt hmf hlt73) with heq | hmod
    · rw [heq] at hmf; exact hnp hmf
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdn : d = n
    · exact Or.inl hdn
    · refine Or.inr fun hmod => hdn ?_
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      exact (hp.eq_one_or_self_of_dvd d hdvd).resolve_left (smallPrimes_prime d hd).ne_one

private def primeChain : List ℕ :=
  [127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 257, 271, 283, 293, 311, 317, 331, 349, 367, 383, 401, 421, 439, 457, 479, 499, 521, 541, 563, 587, 607, 631, 653, 677, 701, 727, 751, 773, 797, 823, 839, 863, 887, 911, 941, 971, 997, 1021, 1051, 1069, 1097, 1129, 1163, 1193, 1223, 1249, 1283, 1319, 1327, 1361, 1381, 1409, 1447, 1483, 1511, 1549, 1583, 1621, 1657, 1697, 1733, 1759, 1801, 1831, 1873, 1913, 1951, 1993, 2029, 2069, 2113, 2153, 2179, 2221, 2269, 2311, 2357, 2399, 2447, 2477, 2521, 2557, 2593, 2633, 2683, 2731, 2777, 2819, 2861, 2909, 2963, 3011, 3061, 3109, 3163, 3217, 3271, 3329, 3373, 3413, 3469, 3527, 3583, 3643, 3701, 3761, 3823, 3881, 3943, 4003, 4057, 4111, 4159, 4219, 4283, 4349, 4409, 4463, 4523, 4591, 4657, 4723, 4789, 4831, 4889, 4957, 5023]

private def checkChain : List ℕ → Bool
  | [] => false
  | [q] => fastPrime q && decide (5001 ≤ q) && decide (q < 5329)
  | q₁ :: q₂ :: qs =>
      fastPrime q₁ && decide (q₁ < q₂) && decide (q₁ < 5329) &&
        decide ((q₂ - 1 - q₁) ^ 2 < q₁) && checkChain (q₂ :: qs)

private lemma checkChain_ok : checkChain primeChain = true := by rfl

private lemma chain_sound :
    ∀ (qs : List ℕ) (n : ℕ),
      checkChain qs = true →
      qs.headD 0 ≤ n →
      n ≤ 5000 →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < n
  | [], _, hc, _, _ => by simp [checkChain] at hc
  | [q], n, hc, hhead, hn => by
      simp only [List.headD_cons] at hhead
      simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
  | q₁ :: q₂ :: qs, n, hc, hhead, hn => by
      simp only [List.headD_cons] at hhead
      dsimp only [checkChain] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨hp1, hlt⟩, hbound⟩, hgap⟩, hrest⟩
      by_cases hnq : n < q₂
      · refine ⟨q₁, (fastPrime_iff hbound).mp hp1, hhead, ?_⟩
        have hsub : n - q₁ ≤ q₂ - 1 - q₁ := by omega
        have hsq : (n - q₁) ^ 2 ≤ (q₂ - 1 - q₁) ^ 2 := Nat.pow_le_pow_left hsub 2
        omega
      · exact chain_sound (q₂ :: qs) n hrest (by simp; omega) hn

end OMA.P_oeis_a189024_R1_H1

theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := by
  intro n hn126 hn5000
  obtain ⟨p, hp, hpn, hsq⟩ :=
    OMA.P_oeis_a189024_R1_H1.chain_sound OMA.P_oeis_a189024_R1_H1.primeChain n
      OMA.P_oeis_a189024_R1_H1.checkChain_ok (by change 127 ≤ n; omega) hn5000
  refine ⟨p, hp, ?_, hpn⟩
  have hsqR : ((n - p : ℕ) : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hsq
  have hlt : ((n - p : ℕ) : ℝ) < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt hsqR
  rw [Nat.cast_sub hpn] at hlt
  linarith
