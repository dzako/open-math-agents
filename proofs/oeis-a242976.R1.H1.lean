import OMAReductions.R_oeis_a242976_R1

namespace OMA.P_oeis_a242976_R1_H1

open OMA.S_oeis_a242976

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
private def tinyPrimes : List ℕ := [2, 3, 5, 7]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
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

private lemma isPrimeSmall_sound {v : ℕ} (hv : v ≤ 63) (h : isPrimeSmall v = true) : v.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 7 := by nlinarith
  have hd_mem : v.minFac ∈ tinyPrimes := by
    have hd2 : 2 ≤ v.minFac := hd_prime.two_le
    interval_cases (v.minFac)
    all_goals first | (exact absurd hd_prime (by decide)) | (simp [tinyPrimes])
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def checkSmallPrimes : Bool :=
  (List.range 64).all (fun d => !isPrimeSmall d || smallPrimes.contains d) &&
  smallPrimes.all (fun p => decide (p ≤ 63) && isPrimeSmall p)

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 63) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have h := hchk.1 d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  exact isPrimeSmall_sound (hchk.2 p hp).1 (hchk.2 p hp).2

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_iff {v : ℕ} (hv : v ≤ 4010) : isPrimeB v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 63 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hv_p
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨hv_p.two_le, fun p hp => ?_⟩
    by_cases hmod : v % p = 0
    · left
      rcases hv_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · have := (mem_smallPrimes_prime hp).two_le; omega
      · exact hself
    · right; exact hmod

private def countRange (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countRange lo k + if isPrimeB (lo + k) then 1 else 0

private lemma count_add_range (lo : ℕ) :
    ∀ k, lo + k ≤ 4010 → Nat.count Nat.Prime (lo + k) = Nat.count Nat.Prime lo + countRange lo k
  | 0, _ => by simp [countRange]
  | k + 1, hle => by
    rw [← Nat.add_assoc, Nat.count_succ, count_add_range lo k (by omega), countRange, Nat.add_assoc]
    congr 1
    have hiff : isPrimeB (lo + k) = true ↔ (lo + k).Prime := isPrimeB_iff (by omega)
    by_cases hp : (lo + k).Prime
    · simp [hp, hiff.mpr hp]
    · have hf : isPrimeB (lo + k) = false := by
        cases h : isPrimeB (lo + k); rfl; exact absurd (hiff.mp h) hp
      simp [hp, hf]

private def cntBlocks : List ℕ := [0, 95, 168, 239, 303, 367, 430, 489, 550]

set_option maxRecDepth 8000 in
private lemma cnt_b1 : countRange 0 500 = 95 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b2 : countRange 500 500 = 73 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b3 : countRange 1000 500 = 71 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b4 : countRange 1500 500 = 64 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b5 : countRange 2000 500 = 64 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b6 : countRange 2500 500 = 63 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b7 : countRange 3000 500 = 59 := by rfl
set_option maxRecDepth 8000 in
private lemma cnt_b8 : countRange 3500 500 = 61 := by rfl

private lemma count_at_block : ∀ b ≤ 8, Nat.count Nat.Prime (500 * b) = cntBlocks.getD b 0 := by
  intro b hb
  have h0 : Nat.count Nat.Prime 0 = 0 := by simp
  have h1 : Nat.count Nat.Prime 500 = 95 := by
    have := count_add_range 0 500 (by omega); rw [h0, cnt_b1] at this; exact this
  have h2 : Nat.count Nat.Prime 1000 = 168 := by
    have := count_add_range 500 500 (by omega); rw [h1, cnt_b2] at this; exact this
  have h3 : Nat.count Nat.Prime 1500 = 239 := by
    have := count_add_range 1000 500 (by omega); rw [h2, cnt_b3] at this; exact this
  have h4 : Nat.count Nat.Prime 2000 = 303 := by
    have := count_add_range 1500 500 (by omega); rw [h3, cnt_b4] at this; exact this
  have h5 : Nat.count Nat.Prime 2500 = 367 := by
    have := count_add_range 2000 500 (by omega); rw [h4, cnt_b5] at this; exact this
  have h6 : Nat.count Nat.Prime 3000 = 430 := by
    have := count_add_range 2500 500 (by omega); rw [h5, cnt_b6] at this; exact this
  have h7 : Nat.count Nat.Prime 3500 = 489 := by
    have := count_add_range 3000 500 (by omega); rw [h6, cnt_b7] at this; exact this
  have h8 : Nat.count Nat.Prime 4000 = 550 := by
    have := count_add_range 3500 500 (by omega); rw [h7, cnt_b8] at this; exact this
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

private def countFast (p : ℕ) : ℕ :=
  let b := p / 500
  cntBlocks.getD b 0 + countRange (500 * b) (p % 500)

private lemma count_eq_countFast {p : ℕ} (hp : p ≤ 4010) :
    Nat.count Nat.Prime p = countFast p := by
  unfold countFast
  have hdiv : 500 * (p / 500) + p % 500 = p := Nat.div_add_mod p 500
  conv_lhs => rw [← hdiv]
  rw [count_add_range (500 * (p / 500)) (p % 500) (by omega), count_at_block (p / 500) (by omega)]

private def goodM : List (ℕ × ℕ × ℕ) := [(1,2,0), (2,3,1), (4,7,2), (5,11,1), (6,13,1), (7,17,2), (8,19,2), (12,37,1), (14,43,1), (19,67,4), (21,73,4), (31,127,2), (32,131,2), (34,139,2), (41,179,5), (46,199,5), (62,293,9), (63,307,10), (64,311,10), (74,373,2), (76,383,2), (79,401,3), (94,491,6), (99,523,7), (125,691,11), (166,983,17), (178,1061,18), (181,1087,1), (221,1381,10), (251,1597,13), (263,1669,13), (378,2593,25), (445,3121,3), (446,3137,5), (458,3251,9), (478,3391,9), (481,3433,11), (493,3529,12), (499,3559,11), (505,3613,12), (553,4007,16)]

private def checkGoodM : Bool :=
  goodM.all fun mpt =>
    let (m, pm, t) := mpt
    decide (1 ≤ m) && decide (pm ≤ 4010) && isPrimeB pm &&
    decide (countFast pm = m - 1) && decide (2 * (pm % m) = t * (t + 1))

set_option maxRecDepth 8000 in
set_option maxRecDepth 16000 in
private lemma checkGoodM_eq : checkGoodM = true := by rfl

private def goodMNums : List ℕ := goodM.map Prod.fst

private lemma T_of_mem_goodMNums {m : ℕ} (h : m ∈ goodMNums) : 0 < m ∧ T m := by
  unfold goodMNums at h
  rw [List.mem_map] at h
  obtain ⟨⟨m', pm, t⟩, hmem, rfl⟩ := h
  have hchk := checkGoodM_eq
  unfold checkGoodM at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk (m', pm, t) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨hm1, hple⟩, hpb⟩, hcnt⟩, htri⟩ := h1
  have hp : pm.Prime := (isPrimeB_iff hple).mp hpb
  have hnth : Nat.nth Nat.Prime (m' - 1) = pm := by
    have hc : Nat.count Nat.Prime pm = m' - 1 := by rw [count_eq_countFast hple, hcnt]
    rw [← hc, Nat.nth_count hp]
  exact ⟨by omega, ⟨t, by rw [hnth]; exact htri⟩⟩

private def checkRange (lo : ℕ) (W : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range 100).all fun d =>
    let n := lo + d
    decide (n ≤ 2) || decide (1000 < n) ||
      match W.getD d (0, 0, 0) with
      | (i, j, k) =>
        decide (i ≤ j) && decide (j ≤ k) && decide (i + j + k = n) &&
        goodMNums.contains i && goodMNums.contains j && goodMNums.contains k

private def w0 : List (ℕ × ℕ × ℕ) := [(1,1,1), (1,1,1), (1,1,1), (1,1,1), (1,1,2), (1,2,2), (1,1,4), (1,1,5), (1,1,6), (1,1,7), (1,1,8), (1,2,8), (1,4,7), (1,4,8), (1,1,12), (1,2,12), (1,1,14), (1,2,14), (1,5,12), (1,4,14), (1,5,14), (1,1,19), (1,2,19), (1,1,21), (1,2,21), (1,5,19), (1,4,21), (1,5,21), (1,6,21), (1,7,21), (1,8,21), (2,8,21), (1,12,19), (1,1,31), (1,1,32), (1,2,32), (1,1,34), (1,2,34), (1,5,32), (1,4,34), (1,5,34), (1,6,34), (1,7,34), (1,1,41), (1,2,41), (1,12,32), (1,4,41), (1,5,41), (1,1,46), (1,2,46), (1,8,41), (1,4,46), (1,5,46), (1,6,46), (1,7,46), (1,8,46), (1,14,41), (2,14,41), (4,8,46), (1,12,46), (2,12,46), (1,14,46), (2,14,46), (1,21,41), (1,1,62), (1,1,63), (1,1,64), (1,2,64), (1,4,63), (1,4,64), (1,5,64), (1,6,64), (1,7,64), (1,8,64), (1,32,41), (1,12,62), (1,1,74), (1,2,74), (1,1,76), (1,2,76), (1,5,74), (1,1,79), (1,2,79), (1,6,76), (1,4,79), (1,5,79), (1,6,79), (1,7,79), (1,8,79), (1,12,76), (2,12,76), (1,14,76), (1,12,79), (1,46,46), (1,14,79), (1,31,63), (1,1,94), (1,2,94), (1,21,76), (1,4,94)]
set_option maxRecDepth 8000 in
private lemma chk0 : checkRange 0 w0 = true := by rfl
private def w100 : List (ℕ × ℕ × ℕ) := [(1,5,94), (1,1,99), (1,2,99), (1,8,94), (1,4,99), (1,5,99), (1,6,99), (1,7,99), (1,8,99), (1,14,94), (1,46,63), (1,31,79), (1,12,99), (2,12,99), (1,14,99), (2,14,99), (1,21,94), (2,21,94), (1,41,76), (1,19,99), (2,19,99), (1,21,99), (2,21,99), (1,46,76), (2,46,76), (1,62,62), (1,31,94), (1,1,125), (1,2,125), (1,34,94), (1,4,125), (1,5,125), (1,6,125), (1,7,125), (1,8,125), (2,8,125), (1,41,94), (1,62,74), (1,12,125), (1,62,76), (1,14,125), (1,41,99), (1,62,79), (1,63,79), (1,64,79), (1,19,125), (1,46,99), (1,21,125), (2,21,125), (1,74,74), (2,74,74), (1,74,76), (2,74,76), (1,76,76), (1,74,79), (2,74,79), (1,76,79), (1,31,125), (1,32,125), (1,64,94), (1,34,125), (2,34,125), (1,62,99), (1,63,99), (1,64,99), (2,64,99), (4,63,99), (1,41,125), (1,1,166), (1,2,166), (2,2,166), (1,4,166), (1,5,166), (1,6,166), (1,7,166), (1,8,166), (1,76,99), (2,76,99), (4,8,166), (1,12,166), (1,1,178), (1,2,178), (2,2,178), (1,1,181), (1,2,181), (1,6,178), (1,4,181), (1,5,181), (1,6,181), (1,7,181), (1,8,181), (1,12,178), (2,12,178), (1,14,178), (1,12,181), (2,12,181), (1,14,181), (2,14,181), (1,19,178), (1,32,166)]
set_option maxRecDepth 8000 in
private lemma chk100 : checkRange 100 w100 = true := by rfl
private def w200 : List (ℕ × ℕ × ℕ) := [(1,21,178), (1,19,181), (1,76,125), (1,21,181), (2,21,181), (1,79,125), (2,79,125), (5,21,181), (1,41,166), (2,41,166), (1,31,178), (1,32,178), (2,32,178), (1,31,181), (1,32,181), (2,32,181), (1,34,181), (2,34,181), (5,32,181), (4,34,181), (1,41,178), (2,41,178), (7,34,181), (1,1,221), (1,2,221), (1,46,178), (1,4,221), (1,5,221), (1,6,221), (1,7,221), (1,8,221), (1,64,166), (2,64,166), (4,8,221), (1,12,221), (2,12,221), (1,14,221), (2,14,221), (5,12,221), (4,14,221), (5,14,221), (1,19,221), (1,63,178), (1,21,221), (1,62,181), (1,63,181), (1,64,181), (2,64,181), (4,63,181), (4,64,181), (5,64,181), (1,125,125), (2,125,125), (1,1,251), (1,2,251), (1,76,178), (1,4,251), (1,5,251), (1,6,251), (1,7,251), (1,8,251), (1,79,181), (2,79,181), (1,41,221), (1,12,251), (1,1,263), (1,2,263), (2,2,263), (1,4,263), (1,5,263), (1,6,263), (1,7,263), (1,8,263), (1,21,251), (2,21,251), (4,8,263), (1,12,263), (2,12,263), (1,14,263), (2,14,263), (5,12,263), (1,99,181), (2,99,181), (1,19,263), (1,32,251), (1,21,263), (1,34,251), (2,34,251), (4,21,263), (4,34,251), (5,34,251), (6,34,251), (1,125,166), (1,41,251), (2,41,251), (1,31,263), (1,32,263), (2,32,263), (1,34,263), (2,34,263)]
set_option maxRecDepth 8000 in
private lemma chk200 : checkRange 200 w200 = true := by rfl
private def w300 : List (ℕ × ℕ × ℕ) := [(5,32,263), (1,79,221), (2,79,221), (6,34,263), (1,125,178), (1,41,263), (2,41,263), (1,125,181), (2,125,181), (5,41,263), (1,46,263), (2,46,263), (6,125,181), (4,46,263), (1,62,251), (1,63,251), (1,64,251), (2,64,251), (4,63,251), (4,64,251), (5,64,251), (1,99,221), (2,99,221), (8,64,251), (4,99,221), (5,99,221), (1,62,263), (1,63,263), (1,64,263), (2,64,263), (4,63,263), (1,79,251), (2,79,251), (1,166,166), (2,166,166), (5,79,251), (4,166,166), (5,166,166), (1,74,263), (2,74,263), (1,76,263), (2,76,263), (5,74,263), (1,79,263), (2,79,263), (1,166,178), (1,94,251), (1,125,221), (1,166,181), (2,166,181), (4,125,221), (1,99,251), (2,99,251), (6,166,181), (4,99,251), (5,99,251), (6,99,251), (1,178,178), (1,94,263), (2,94,263), (1,178,181), (2,178,181), (5,94,263), (1,99,263), (2,99,263), (6,178,181), (4,99,263), (5,99,263), (6,99,263), (7,99,263), (8,99,263), (12,178,181), (46,63,263), (14,178,181), (12,99,263), (19,178,178), (14,99,263), (1,125,251), (2,125,251), (32,166,181), (1,1,378), (1,2,378), (2,2,378), (1,4,378), (1,5,378), (1,6,378), (1,7,378), (1,8,378), (1,166,221), (1,125,263), (2,125,263), (1,12,378), (2,12,378), (1,14,378), (2,14,378), (5,12,378), (4,14,378), (5,14,378), (1,19,378), (2,19,378)]
set_option maxRecDepth 8000 in
private lemma chk300 : checkRange 300 w300 = true := by rfl
private def w400 : List (ℕ × ℕ × ℕ) := [(1,21,378), (2,21,378), (5,19,378), (1,181,221), (2,181,221), (6,21,378), (4,181,221), (5,181,221), (6,181,221), (7,181,221), (1,31,378), (1,32,378), (2,32,378), (1,34,378), (2,34,378), (5,32,378), (4,34,378), (5,34,378), (1,166,251), (2,166,251), (1,41,378), (2,41,378), (5,166,251), (4,41,378), (5,41,378), (1,46,378), (2,46,378), (8,41,378), (4,46,378), (5,46,378), (1,166,263), (2,166,263), (8,46,378), (1,181,251), (2,181,251), (6,166,263), (4,181,251), (5,181,251), (6,181,251), (7,181,251), (8,181,251), (1,62,378), (1,63,378), (1,64,378), (2,64,378), (1,181,263), (2,181,263), (1,1,445), (1,1,446), (1,2,446), (1,4,445), (1,4,446), (1,5,446), (1,6,446), (1,7,446), (1,8,446), (2,8,446), (4,7,446), (1,12,445), (1,12,446), (1,1,458), (1,2,458), (2,2,458), (1,4,458), (1,5,458), (1,6,458), (1,7,458), (1,8,458), (1,21,446), (2,21,446), (4,8,458), (1,12,458), (2,12,458), (1,14,458), (2,14,458), (5,12,458), (4,14,458), (1,31,445), (1,19,458), (1,32,446), (1,1,478), (1,2,478), (2,2,478), (1,1,481), (1,2,481), (1,6,478), (1,4,481), (1,5,481), (1,6,481), (1,7,481), (1,8,481), (1,12,478), (1,46,445), (1,14,478), (1,12,481), (1,1,493), (1,2,493), (2,2,493), (1,4,493), (1,5,493)]
set_option maxRecDepth 8000 in
private lemma chk400 : checkRange 400 w400 = true := by rfl
private def w500 : List (ℕ × ℕ × ℕ) := [(1,6,493), (1,1,499), (1,2,499), (1,21,481), (1,4,499), (1,5,499), (1,6,499), (1,1,505), (1,2,505), (1,62,446), (1,4,505), (1,5,505), (1,6,505), (1,7,505), (1,8,505), (1,21,493), (1,34,481), (2,34,481), (1,12,505), (1,19,499), (1,14,505), (1,21,499), (1,63,458), (1,41,481), (2,41,481), (1,19,505), (1,32,493), (1,21,505), (1,34,493), (2,34,493), (4,21,505), (1,31,499), (1,32,499), (1,74,458), (1,34,499), (1,41,493), (2,41,493), (1,31,505), (1,32,505), (2,32,505), (1,34,505), (1,41,499), (1,63,478), (1,64,478), (1,62,481), (1,63,481), (1,46,499), (1,41,505), (2,41,505), (4,46,499), (4,41,505), (5,41,505), (1,46,505), (1,74,478), (2,74,478), (1,1,553), (1,2,553), (1,63,493), (1,4,553), (1,5,553), (1,6,553), (1,7,553), (1,8,553), (1,63,499), (1,64,499), (2,64,499), (1,12,553), (2,12,553), (1,14,553), (1,63,505), (1,64,505), (1,125,445), (1,125,446), (1,19,553), (1,74,499), (1,21,553), (1,76,499), (2,76,499), (1,99,478), (1,79,499), (1,74,505), (1,99,481), (1,76,505), (2,76,505), (1,125,458), (1,31,553), (1,32,553), (2,32,553), (1,34,553), (2,34,553), (5,32,553), (4,34,553), (5,34,553), (1,99,493), (1,94,499), (1,41,553), (2,41,553), (4,94,499), (4,41,553), (1,99,499)]
set_option maxRecDepth 8000 in
private lemma chk500 : checkRange 500 w500 = true := by rfl
private def w600 : List (ℕ × ℕ × ℕ) := [(1,46,553), (2,46,553), (4,99,499), (4,46,553), (1,125,478), (1,99,505), (2,99,505), (1,125,481), (2,125,481), (5,99,505), (4,125,481), (5,125,481), (1,166,445), (1,166,446), (2,166,446), (4,166,445), (1,62,553), (1,63,553), (1,64,553), (1,125,493), (2,125,493), (4,64,553), (4,125,493), (5,125,493), (1,178,445), (1,125,499), (2,125,499), (1,181,445), (1,74,553), (2,74,553), (1,76,553), (1,125,505), (2,125,505), (1,79,553), (2,79,553), (5,125,505), (4,79,553), (1,178,458), (2,178,458), (7,79,553), (1,181,458), (2,181,458), (1,263,378), (2,263,378), (5,181,458), (1,166,478), (2,166,478), (6,263,378), (1,94,553), (2,94,553), (6,166,478), (4,94,553), (5,94,553), (1,99,553), (2,99,553), (8,94,553), (4,99,553), (1,178,478), (2,178,478), (7,99,553), (1,166,493), (2,166,493), (6,178,478), (1,181,481), (2,181,481), (6,166,493), (1,166,499), (1,221,445), (1,221,446), (2,221,446), (4,221,445), (4,221,446), (1,166,505), (2,166,505), (7,221,446), (1,181,493), (2,181,493), (6,166,505), (1,178,499), (1,125,553), (1,221,458), (1,181,499), (2,181,499), (4,221,458), (1,178,505), (2,178,505), (6,181,499), (1,181,505), (2,181,505), (6,178,505), (4,181,505), (5,181,505), (6,181,505), (7,181,505), (8,181,505), (12,178,505), (19,178,499), (1,251,445), (1,251,446), (2,251,446)]
set_option maxRecDepth 8000 in
private lemma chk600 : checkRange 600 w600 = true := by rfl
private def w700 : List (ℕ × ℕ × ℕ) := [(1,221,478), (2,221,478), (5,251,446), (1,221,481), (2,221,481), (6,221,478), (4,221,481), (5,221,481), (6,221,481), (1,263,445), (1,251,458), (2,251,458), (4,263,445), (4,251,458), (5,251,458), (1,221,493), (2,221,493), (8,251,458), (4,221,493), (5,221,493), (1,166,553), (1,221,499), (1,263,458), (2,263,458), (4,221,499), (4,263,458), (5,263,458), (1,221,505), (2,221,505), (8,263,458), (1,251,478), (2,251,478), (1,178,553), (1,251,481), (2,251,481), (1,181,553), (2,181,553), (5,251,481), (4,181,553), (5,181,553), (6,181,553), (7,181,553), (1,263,478), (2,263,478), (12,251,481), (1,251,493), (2,251,493), (6,263,478), (4,251,493), (5,251,493), (6,251,493), (1,251,499), (2,251,499), (12,263,478), (4,251,499), (5,251,499), (6,251,499), (1,251,505), (2,251,505), (62,251,446), (4,251,505), (5,251,505), (6,251,505), (1,263,499), (2,263,499), (21,251,493), (4,263,499), (5,263,499), (6,263,499), (1,263,505), (2,263,505), (21,251,499), (4,263,505), (5,263,505), (6,263,505), (1,221,553), (2,221,553), (21,251,505), (4,221,553), (5,221,553), (6,221,553), (7,221,553), (8,221,553), (21,263,499), (34,251,499), (41,251,493), (12,221,553), (19,263,505), (14,221,553), (21,263,505), (34,251,505), (41,251,499), (63,251,478), (19,221,553), (32,263,499), (21,221,553), (34,263,499), (41,251,505), (64,181,553), (31,263,505)]
set_option maxRecDepth 8000 in
private lemma chk700 : checkRange 700 w700 = true := by rfl
private def w800 : List (ℕ × ℕ × ℕ) := [(32,263,505), (99,221,481), (34,263,505), (41,263,499), (63,263,478), (1,251,553), (2,251,553), (63,251,493), (4,251,553), (5,251,553), (6,251,553), (7,251,553), (8,251,553), (63,251,499), (46,263,505), (41,221,553), (12,251,553), (1,263,553), (2,263,553), (63,251,505), (4,263,553), (5,263,553), (6,263,553), (7,263,553), (1,378,445), (1,378,446), (2,378,446), (4,378,445), (4,378,446), (5,378,446), (6,378,446), (7,378,446), (8,378,446), (99,181,553), (125,251,458), (12,378,445), (12,378,446), (1,378,458), (2,378,458), (125,221,493), (4,378,458), (5,378,458), (6,378,458), (7,378,458), (8,378,458), (21,378,446), (125,263,458), (31,263,553), (12,378,458), (99,251,499), (14,378,458), (125,221,505), (166,181,505), (79,221,553), (31,378,445), (19,378,458), (32,378,446), (1,378,478), (2,378,478), (125,181,553), (1,378,481), (2,378,481), (6,378,478), (4,378,481), (5,378,481), (6,378,481), (7,378,481), (8,378,481), (12,378,478), (46,378,445), (14,378,478), (12,378,481), (1,378,493), (2,378,493), (166,263,445), (4,378,493), (5,378,493), (6,378,493), (1,378,499), (2,378,499), (21,378,481), (4,378,499), (5,378,499), (6,378,499), (1,378,505), (2,378,505), (62,378,446), (4,378,505), (5,378,505), (6,378,505), (7,378,505), (1,445,445), (1,445,446), (1,446,446), (2,446,446), (4,445,446), (4,446,446), (5,446,446), (6,446,446), (7,446,446)]
set_option maxRecDepth 8000 in
private lemma chk800 : checkRange 800 w800 = true := by rfl
private def w900 : List (ℕ × ℕ × ℕ) := [(8,446,446), (181,221,499), (12,445,445), (12,445,446), (1,445,458), (1,446,458), (2,446,458), (4,445,458), (4,446,458), (5,446,458), (6,446,458), (7,446,458), (8,446,458), (21,446,446), (31,378,505), (12,445,458), (12,446,458), (1,458,458), (2,458,458), (63,378,478), (4,458,458), (5,458,458), (6,458,458), (7,458,458), (1,445,478), (1,446,478), (2,446,478), (1,445,481), (1,446,481), (2,446,481), (4,445,481), (4,446,481), (1,378,553), (2,378,553), (7,446,481), (4,378,553), (5,378,553), (1,458,478), (2,458,478), (1,445,493), (1,446,493), (2,446,493), (4,445,493), (4,446,493), (5,446,493), (1,445,499), (1,446,499), (2,446,499), (4,445,499), (4,446,499), (5,446,499), (1,445,505), (1,446,505), (2,446,505), (4,445,505), (4,446,505), (5,446,505), (1,478,478), (1,458,499), (2,458,499), (1,478,481), (2,478,481), (5,458,499), (1,481,481), (1,458,505), (2,458,505), (4,481,481), (4,458,505), (5,458,505), (6,458,505), (7,458,505), (8,458,505), (1,478,493), (2,478,493), (12,481,481), (1,481,493), (2,481,493), (6,478,493), (1,478,499), (2,478,499), (6,481,493), (1,481,499), (2,481,499), (6,478,499), (1,478,505), (2,478,505), (6,481,499), (1,481,505), (2,481,505), (6,478,505), (4,481,505), (5,481,505), (6,481,505), (1,493,499), (2,493,499), (12,478,505), (4,493,499), (5,493,499), (6,493,499), (1,445,553)]
set_option maxRecDepth 8000 in
private lemma chk900 : checkRange 900 w900 = true := by rfl
private def w1000 : List (ℕ × ℕ × ℕ) := [(1,446,553)]
set_option maxRecDepth 8000 in
private lemma chk1000 : checkRange 1000 w1000 = true := by rfl

private lemma solve_from_range {lo n : ℕ} {W : List (ℕ × ℕ × ℕ)}
    (hlo : lo ≤ n) (hhi : n < lo + 100) (h2 : 2 < n) (hle : n ≤ 1000)
    (hc : checkRange lo W = true) : 0 < a n := by
  unfold checkRange at hc
  rw [List.all_eq_true] at hc
  have h := hc (n - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (n - lo) = n := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h_le | h_gt) | hok
  · omega
  · omega
  · cases hget : W.getD (n - lo) (0, 0, 0) with
    | mk i rest =>
      rcases rest with ⟨j, k⟩
      rw [hget] at hok
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨hij, hjk⟩, hsum⟩, hi⟩, hj⟩, hk⟩ := hok
      obtain ⟨hi0, hTi⟩ := T_of_mem_goodMNums hi
      obtain ⟨_, hTj⟩ := T_of_mem_goodMNums hj
      obtain ⟨_, hTk⟩ := T_of_mem_goodMNums hk
      unfold a
      have hfin : {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
          x.1 + x.2.1 + x.2.2 = n ∧ T x.1 ∧ T x.2.1 ∧ T x.2.2}.Finite := by
        refine Set.Finite.subset ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_le_nat n))) ?_
        rintro ⟨a1, a2, a3⟩ ⟨_, _, _, hadd, _, _, _⟩
        dsimp only at hadd
        exact ⟨show a1 ≤ n by omega, show a2 ≤ n by omega, show a3 ≤ n by omega⟩
      exact (Set.ncard_pos hfin).mpr ⟨(i, j, k), hi0, hij, hjk, hsum, hTi, hTj, hTk⟩

end OMA.P_oeis_a242976_R1_H1

theorem OMA.solution : OMA.R_oeis_a242976_R1.H1 := by
  intro n h2 hle
  by_cases h_500 : n < 500
  ·
    by_cases h_200 : n < 200
    ·
      by_cases h_100 : n < 100
      ·
        exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk0
      ·
        exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk100
    ·
      by_cases h_300 : n < 300
      ·
        exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk200
      ·
        by_cases h_400 : n < 400
        ·
          exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk300
        ·
          exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk400
  ·
    by_cases h_800 : n < 800
    ·
      by_cases h_600 : n < 600
      ·
        exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk500
      ·
        by_cases h_700 : n < 700
        ·
          exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk600
        ·
          exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk700
    ·
      by_cases h_900 : n < 900
      ·
        exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk800
      ·
        by_cases h_1000 : n < 1000
        ·
          exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk900
        ·
          exact OMA.P_oeis_a242976_R1_H1.solve_from_range (by omega) (by omega) h2 hle OMA.P_oeis_a242976_R1_H1.chk1000
