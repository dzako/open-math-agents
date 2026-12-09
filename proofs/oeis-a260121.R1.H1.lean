import OMAReductions.R_oeis_a260121_R1

/-!
# Proof of reduction step oeis-a260121.R1.H1

Proves `∀ n : ℕ, 0 < n → n ≤ 6 → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ pr (k * n) ^ 2 = pr (j * n) + 2`
by witnessing `(1, 1), (1, 2), (1, 3), (2, 18), (4, 135), (8, 851)` and certifying all
prime counts up to `49727` using mod-6 wheel trial division up to `223` (`< 227^2 = 51529`).
-/

namespace OMA.Proof.oeis_a260121_R1_H1

open OMA.S_oeis_a260121

private def primes5_223 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223]

private lemma primes5_223_sorted : primes5_223.Pairwise (· ≤ ·) := by decide +kernel

private lemma primes5_223_ge5 : ∀ p ∈ primes5_223, 5 ≤ p := by decide +kernel

private lemma primes5_223_prime : ∀ p ∈ primes5_223, Nat.Prime p := by
  have hcheck : ∀ p ∈ primes5_223,
      2 ≤ p ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d * d ≤ p → p % d ≠ 0 := by
    decide +kernel
  have hle : ∀ p ∈ primes5_223, p ≤ 223 := by decide +kernel
  intro p hp
  obtain ⟨hp2, hnodiv⟩ := hcheck p hp
  by_contra hnp
  let m := p.minFac
  have hm_prime : m.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : m ∣ p := Nat.minFac_dvd p
  have hm_sq : m * m ≤ p := by
    simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hp_le := hle p hp
  have hm_lt : m < 17 := by nlinarith
  have hm_mem : m ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
    have hmem : ∀ x : Fin 17,
        (2 ≤ x.val ∧ ∀ d ∈ ([2, 3, 5] : List ℕ), d * d ≤ x.val → x.val % d ≠ 0) →
        x.val ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      decide +kernel
    refine hmem ⟨m, hm_lt⟩ ⟨hm_prime.two_le, ?_⟩
    intro d hd hdd hmod
    have hd2 : 2 ≤ d := by
      rcases (by simp at hd; exact hd : d = 2 ∨ d = 3 ∨ d = 5) with rfl | rfl | rfl <;> omega
    have hlt : d < m := by nlinarith
    rcases hm_prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs <;> omega
  exact hnodiv m hm_mem hm_sq (Nat.mod_eq_zero_of_dvd hm_dvd)

private lemma prime_ge5_lt_227_mem (m : ℕ) (hm : m.Prime) (h5 : 5 ≤ m) (h227 : m < 227) :
    m ∈ primes5_223 := by
  have hdec : ∀ x : Fin 227,
      (5 ≤ x.val ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), d * d ≤ x.val → x.val % d ≠ 0) →
      x.val ∈ primes5_223 := by
    decide +kernel
  refine hdec ⟨m, h227⟩ ⟨h5, ?_⟩
  intro d hd hdd hmod
  have hd2 : 2 ≤ d := by
    rcases (by simp at hd; exact hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hlt : d < m := by nlinarith
  rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs <;> omega

private def hasDiv (q : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps => if q < p * p then false else if q % p == 0 then true else hasDiv q ps

private lemma hasDiv_eq_false (q : ℕ) :
    ∀ ps : List ℕ, ps.Pairwise (· ≤ ·) → hasDiv q ps = false →
      ∀ p ∈ ps, p * p ≤ q → ¬ p ∣ q := by
  intro ps hpair hfalse p hp hsq hdvd
  induction ps with
  | nil => cases hp
  | cons a as ih =>
    rw [List.pairwise_cons] at hpair
    dsimp [hasDiv] at hfalse
    split_ifs at hfalse with hlt hmod
    · rcases List.mem_cons.mp hp with rfl | has
      · omega
      · have ha_le : a ≤ p := hpair.1 p has
        have : a * a ≤ p * p := Nat.mul_le_mul ha_le ha_le
        omega
    · rcases List.mem_cons.mp hp with rfl | has
      · exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      · exact ih hpair.2 hfalse has

private lemma hasDiv_eq_true (q : ℕ) :
    ∀ ps : List ℕ, hasDiv q ps = true → ∃ p ∈ ps, p * p ≤ q ∧ p ∣ q := by
  intro ps htrue
  induction ps with
  | nil => simp [hasDiv] at htrue
  | cons a as ih =>
    dsimp [hasDiv] at htrue
    split_ifs at htrue with hlt hmod
    · exact ⟨a, List.mem_cons_self, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)⟩
    · rcases ih htrue with ⟨p, hp, hsq, hdvd⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, hsq, hdvd⟩

private def isPrime6 (q : ℕ) : Bool :=
  decide (5 ≤ q) && !hasDiv q primes5_223

private lemma isPrime6_iff {q : ℕ} (hq5 : 5 ≤ q) (hbound : q < 227 * 227)
    (hcop : q % 6 = 1 ∨ q % 6 = 5) : isPrime6 q = true ↔ Nat.Prime q := by
  have hd5 : decide (5 ≤ q) = true := decide_eq_true hq5
  simp only [isPrime6, hd5, Bool.true_and, Bool.not_eq_true']
  constructor
  · intro hnd
    by_contra hnp
    let m := q.minFac
    have hm_prime : m.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : m ∣ q := Nat.minFac_dvd q
    have hm_sq : m * m ≤ q := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_lt : m < 227 := by nlinarith
    have hm_ne2 : m ≠ 2 := fun h => by
      rw [h] at hm_dvd
      have := Nat.mod_eq_zero_of_dvd hm_dvd
      omega
    have hm_ne3 : m ≠ 3 := fun h => by
      rw [h] at hm_dvd
      have := Nat.mod_eq_zero_of_dvd hm_dvd
      omega
    have hm_ne4 : m ≠ 4 := fun h => by
      rw [h] at hm_prime
      exact absurd hm_prime (by decide)
    have hm_ge5 : 5 ≤ m := by
      have := hm_prime.two_le
      omega
    have hm_mem : m ∈ primes5_223 := prime_ge5_lt_227_mem m hm_prime hm_ge5 hm_lt
    exact hasDiv_eq_false q primes5_223 primes5_223_sorted hnd m hm_mem hm_sq hm_dvd
  · intro hprime
    by_contra htrue
    have htrue' : hasDiv q primes5_223 = true := Bool.eq_true_of_not_eq_false htrue
    rcases hasDiv_eq_true q primes5_223 htrue' with ⟨p, hp_mem, hsq, hdvd⟩
    have hp_ge5 : 5 ≤ p := primes5_223_ge5 p hp_mem
    have hp_lt : p < q := by nlinarith
    have hp_prime : p.Prime := primes5_223_prime p hp_mem
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | hs <;> omega

private lemma not_prime_of_dvd {x d : ℕ} (hd1 : 1 < d) (hdx : d < x) (hdvd : d ∣ x) :
    ¬ Nat.Prime x := by
  intro hx
  rcases hx.eq_one_or_self_of_dvd d hdvd with h1 | hs <;> omega

private def count6Block (k : ℕ) : ℕ :=
  (if isPrime6 (6 * k + 1) then 1 else 0) + (if isPrime6 (6 * k + 5) then 1 else 0)

private lemma count6Block_eq {k : ℕ} (hk : 1 ≤ k) (hbound : 6 * k + 5 < 227 * 227) :
    count6Block k = ∑ x ∈ Finset.Ico (6 * k) (6 * k + 6), if Nat.Prime x then 1 else 0 := by
  have h0 : ¬ Nat.Prime (6 * k) := not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨3 * k, by ring⟩
  have h2 : ¬ Nat.Prime (6 * k + 2) := not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨3 * k + 1, by ring⟩
  have h3 : ¬ Nat.Prime (6 * k + 3) := not_prime_of_dvd (d := 3) (by omega) (by omega) ⟨2 * k + 1, by ring⟩
  have h4 : ¬ Nat.Prime (6 * k + 4) := not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨3 * k + 2, by ring⟩
  have h1 : isPrime6 (6 * k + 1) = true ↔ Nat.Prime (6 * k + 1) :=
    isPrime6_iff (by omega) (by omega) (Or.inl (by omega))
  have h5 : isPrime6 (6 * k + 5) = true ↔ Nat.Prime (6 * k + 5) :=
    isPrime6_iff (by omega) (by omega) (Or.inr (by omega))
  rw [show 6 * k + 6 = 6 * k + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  repeat rw [Finset.sum_Ico_succ_top (by omega)]
  rw [Finset.Ico_self, Finset.sum_empty, zero_add]
  simp only [h0, h2, h3, h4, ↓reduceIte, add_zero, zero_add]
  unfold count6Block
  simp only [h1, h5]

private def count6Range (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | len + 1, acc => count6Range (lo + 1) len (acc + count6Block lo)

private lemma count6Range_eq :
    ∀ (len lo acc : ℕ), 1 ≤ lo → 6 * (lo + len) ≤ 227 * 227 →
      count6Range lo len acc =
        acc + ∑ x ∈ Finset.Ico (6 * lo) (6 * (lo + len)), if Nat.Prime x then 1 else 0 := by
  intro len
  induction len with
  | zero =>
    intro lo acc _ _
    simp [count6Range]
  | succ len ih =>
    intro lo acc hlo hb
    rw [count6Range, ih (lo + 1) (acc + count6Block lo) (by omega) (by omega)]
    rw [count6Block_eq hlo (by omega)]
    have hsplit := Finset.sum_Ico_consecutive (fun x => if Nat.Prime x then 1 else 0)
      (by omega : 6 * lo ≤ 6 * lo + 6) (by omega : 6 * lo + 6 ≤ 6 * (lo + (len + 1)))
    rw [show 6 * (lo + 1) = 6 * lo + 6 by omega, show 6 * (lo + 1 + len) = 6 * (lo + (len + 1)) by omega]
    rw [← hsplit]
    omega

private lemma nat_count_prime_eq (n : ℕ) :
    Nat.count Nat.Prime n = ∑ x ∈ Finset.range n, if Nat.Prime x then 1 else 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_filter]

private lemma count_mul6_add {lo len acc : ℕ}
    (hlo : 1 ≤ lo) (hb : 6 * (lo + len) ≤ 227 * 227)
    (hbase : Nat.count Nat.Prime (6 * lo) = acc) :
    Nat.count Nat.Prime (6 * (lo + len)) = count6Range lo len acc := by
  rw [count6Range_eq len lo acc hlo hb, ← hbase, nat_count_prime_eq, nat_count_prime_eq]
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact (Finset.sum_Ico_consecutive (fun x => if Nat.Prime x then 1 else 0)
    (by omega : 0 ≤ 6 * lo) (by omega : 6 * lo ≤ 6 * (lo + len))).symm

private lemma c_6 : Nat.count Nat.Prime 6 = 3 := by decide +kernel
private lemma r_18 : count6Range 1 2 3 = 7 := by decide +kernel
private lemma r_66 : count6Range 3 8 7 = 18 := by decide +kernel
private lemma r_222 : count6Range 11 26 18 = 47 := by decide +kernel
private lemma r_354 : count6Range 37 22 47 = 71 := by decide +kernel
private lemma r_5034 : count6Range 59 780 71 = 674 := by decide +kernel
private lemma r_11034 : count6Range 839 1000 674 = 1337 := by decide +kernel
private lemma r_17034 : count6Range 1839 1000 1337 = 1965 := by decide +kernel
private lemma r_23034 : count6Range 2839 1000 1965 = 2570 := by decide +kernel
private lemma r_29034 : count6Range 3839 1000 2570 = 3159 := by decide +kernel
private lemma r_35034 : count6Range 4839 1000 3159 = 3734 := by decide +kernel
private lemma r_41034 : count6Range 5839 1000 3734 = 4294 := by decide +kernel
private lemma r_47034 : count6Range 6839 1000 4294 = 4852 := by decide +kernel
private lemma r_49722 : count6Range 7839 448 4852 = 5105 := by decide +kernel

private lemma count_18 : Nat.count Nat.Prime 18 = 7 := by
  simpa [r_18] using count_mul6_add (lo := 1) (len := 2) (acc := 3) (by omega) (by omega) c_6

private lemma count_66 : Nat.count Nat.Prime 66 = 18 := by
  simpa [r_66] using count_mul6_add (lo := 3) (len := 8) (acc := 7) (by omega) (by omega) count_18

private lemma count_222 : Nat.count Nat.Prime 222 = 47 := by
  simpa [r_222] using count_mul6_add (lo := 11) (len := 26) (acc := 18) (by omega) (by omega) count_66

private lemma count_354 : Nat.count Nat.Prime 354 = 71 := by
  simpa [r_354] using count_mul6_add (lo := 37) (len := 22) (acc := 47) (by omega) (by omega) count_222

private lemma count_5034 : Nat.count Nat.Prime 5034 = 674 := by
  simpa [r_5034] using count_mul6_add (lo := 59) (len := 780) (acc := 71) (by omega) (by omega) count_354

private lemma count_49722 : Nat.count Nat.Prime 49722 = 5105 := by
  have h1 : Nat.count Nat.Prime 11034 = 1337 := by
    simpa [r_11034] using count_mul6_add (lo := 839) (len := 1000) (acc := 674) (by omega) (by omega) count_5034
  have h2 : Nat.count Nat.Prime 17034 = 1965 := by
    simpa [r_17034] using count_mul6_add (lo := 1839) (len := 1000) (acc := 1337) (by omega) (by omega) h1
  have h3 : Nat.count Nat.Prime 23034 = 2570 := by
    simpa [r_23034] using count_mul6_add (lo := 2839) (len := 1000) (acc := 1965) (by omega) (by omega) h2
  have h4 : Nat.count Nat.Prime 29034 = 3159 := by
    simpa [r_29034] using count_mul6_add (lo := 3839) (len := 1000) (acc := 2570) (by omega) (by omega) h3
  have h5 : Nat.count Nat.Prime 35034 = 3734 := by
    simpa [r_35034] using count_mul6_add (lo := 4839) (len := 1000) (acc := 3159) (by omega) (by omega) h4
  have h6 : Nat.count Nat.Prime 41034 = 4294 := by
    simpa [r_41034] using count_mul6_add (lo := 5839) (len := 1000) (acc := 3734) (by omega) (by omega) h5
  have h7 : Nat.count Nat.Prime 47034 = 4852 := by
    simpa [r_47034] using count_mul6_add (lo := 6839) (len := 1000) (acc := 4294) (by omega) (by omega) h6
  simpa [r_49722] using count_mul6_add (lo := 7839) (len := 448) (acc := 4852) (by omega) (by omega) h7

private lemma count_succ_of_not_prime {n : ℕ} (hn : ¬ Nat.Prime n) :
    Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n := by
  rw [Nat.count_succ, if_neg hn, add_zero]

private lemma count_succ_of_prime {n : ℕ} (hn : Nat.Prime n) :
    Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := by
  rw [Nat.count_succ, if_pos hn]

private lemma pr_1 : pr 1 = 2 := by
  unfold pr; show Nat.nth Nat.Prime 0 = 2
  rw [← (by decide +kernel : Nat.count Nat.Prime 2 = 0)]
  exact Nat.nth_count (by decide +kernel)

private lemma pr_2 : pr 2 = 3 := by
  unfold pr; show Nat.nth Nat.Prime 1 = 3
  rw [← (by decide +kernel : Nat.count Nat.Prime 3 = 1)]
  exact Nat.nth_count (by decide +kernel)

private lemma pr_3 : pr 3 = 5 := by
  unfold pr; show Nat.nth Nat.Prime 2 = 5
  rw [← (by decide +kernel : Nat.count Nat.Prime 5 = 2)]
  exact Nat.nth_count (by decide +kernel)

private lemma pr_4 : pr 4 = 7 := by
  unfold pr; show Nat.nth Nat.Prime 3 = 7
  rw [← (by decide +kernel : Nat.count Nat.Prime 7 = 3)]
  exact Nat.nth_count (by decide +kernel)

private lemma pr_9 : pr 9 = 23 := by
  unfold pr; show Nat.nth Nat.Prime 8 = 23
  rw [← (by decide +kernel : Nat.count Nat.Prime 23 = 8)]
  exact Nat.nth_count (by decide +kernel)

private lemma pr_8 : pr 8 = 19 := by
  have hp : Nat.Prime 19 := by decide +kernel
  have hc : Nat.count Nat.Prime 19 = 7 := by
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨9, rfl⟩)]
    exact count_18
  unfold pr; show Nat.nth Nat.Prime 7 = 19; rw [← hc]; exact Nat.nth_count hp

private lemma pr_20 : pr 20 = 71 := by
  have hp : Nat.Prime 71 := by decide +kernel
  have hc : Nat.count Nat.Prime 71 = 19 := by
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨35, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 3) (by omega) (by omega) ⟨23, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨34, rfl⟩)]
    rw [count_succ_of_prime (by decide +kernel : Nat.Prime 67)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨33, rfl⟩)]
    rw [count_66]
  unfold pr; show Nat.nth Nat.Prime 19 = 71; rw [← hc]; exact Nat.nth_count hp

private lemma pr_48 : pr 48 = 223 := by
  have hp : Nat.Prime 223 := by decide +kernel
  have hc : Nat.count Nat.Prime 223 = 47 := by
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨111, rfl⟩)]
    exact count_222
  unfold pr; show Nat.nth Nat.Prime 47 = 223; rw [← hc]; exact Nat.nth_count hp

private lemma pr_72 : pr 72 = 359 := by
  have hp : Nat.Prime 359 := (isPrime6_iff (by omega) (by omega) (Or.inr (by omega))).mp (by decide +kernel)
  have hc : Nat.count Nat.Prime 359 = 71 := by
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨179, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 3) (by omega) (by omega) ⟨119, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨178, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 5) (by omega) (by omega) ⟨71, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨177, rfl⟩)]
    exact count_354
  unfold pr; show Nat.nth Nat.Prime 71 = 359; rw [← hc]; exact Nat.nth_count hp

private lemma pr_675 : pr 675 = 5039 := by
  have hp : Nat.Prime 5039 := (isPrime6_iff (by omega) (by omega) (Or.inr (by omega))).mp (by decide +kernel)
  have hc : Nat.count Nat.Prime 5039 = 674 := by
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨2519, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 3) (by omega) (by omega) ⟨1679, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨2518, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 5) (by omega) (by omega) ⟨1007, rfl⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨2517, rfl⟩)]
    exact count_5034
  unfold pr; show Nat.nth Nat.Prime 674 = 5039; rw [← hc]; exact Nat.nth_count hp

private lemma pr_5106 : pr 5106 = 49727 := by
  have hp : Nat.Prime 49727 := (isPrime6_iff (by omega) (by omega) (Or.inr (by omega))).mp (by decide +kernel)
  have hc : Nat.count Nat.Prime 49727 = 5105 := by
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨24863, by norm_num⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 3) (by omega) (by omega) ⟨16575, by norm_num⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨24862, by norm_num⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 19) (by omega) (by omega) ⟨2617, by norm_num⟩)]
    rw [count_succ_of_not_prime (not_prime_of_dvd (d := 2) (by omega) (by omega) ⟨24861, by norm_num⟩)]
    exact count_49722
  unfold pr; show Nat.nth Nat.Prime 5105 = 49727; rw [← hc]; exact Nat.nth_count hp

end OMA.Proof.oeis_a260121_R1_H1

open OMA.Proof.oeis_a260121_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a260121_R1.H1 := by
  intro n hn0 hn6
  interval_cases n
  · exact ⟨1, 1, by omega, by omega, by simp [pr_1]⟩
  · exact ⟨1, 2, by omega, by omega, by simp [pr_2, pr_4]⟩
  · exact ⟨1, 3, by omega, by omega, by simp [pr_3, pr_9]⟩
  · exact ⟨2, 18, by omega, by omega, by simp [pr_8, pr_72]⟩
  · exact ⟨4, 135, by omega, by omega, by simp [pr_20, pr_675]⟩
  · exact ⟨8, 851, by omega, by omega, by simp [pr_48, pr_5106]⟩
