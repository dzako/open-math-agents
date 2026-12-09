import OMAReductions.R_mse_5008052_R1

private def primesLeB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private def tinyP : List ℕ := [2, 3, 5, 7, 11, 13]

private lemma tinyP_iff (m : ℕ) (hm : m ≤ 16) : tinyP.contains m = true ↔ m.Prime := by
  have : ∀ x : Fin 17, tinyP.contains x.1 = true ↔ x.1.Prime := by decide
  exact this ⟨m, by omega⟩

private def isPrime16 (m : ℕ) : Bool :=
  if m ≤ 16 then tinyP.contains m else tinyP.all (fun q => m % q != 0)

private lemma isPrime16_iff (m : ℕ) (hm : m ≤ 286) : isPrime16 m = true ↔ m.Prime := by
  unfold isPrime16
  split_ifs with hle
  · exact tinyP_iff m hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_le : m.minFac ≤ 16 := by nlinarith
      have hmem : m.minFac ∈ tinyP := by
        simpa [List.contains_eq_mem] using (tinyP_iff m.minFac hmin_le).mpr hmin_p
      exact h m.minFac hmem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd m))
    · intro hp q hqm hmod
      have hqle : q ≤ 16 := by
        have : ∀ x ∈ tinyP, x ≤ 16 := by decide
        exact this q hqm
      have hqp : q.Prime := (tinyP_iff q hqle).mp (by simpa [List.contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def checkPrimIff (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primesLeB.contains (start + k) == isPrime16 (start + k)) && checkPrimIff start k

private lemma checkPrimIff_sound (start : ℕ) :
    ∀ k : ℕ, checkPrimIff start k = true → ∀ m : ℕ, start ≤ m → m < start + k → primesLeB.contains m = isPrime16 m
  | 0, _, m, h1, h2 => by omega
  | k + 1, h, m, h1, h2 => by
    simp only [checkPrimIff, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : m = start + k
    · subst heq; exact h.1
    · exact checkPrimIff_sound start k h.2 m h1 (by omega)

private lemma primesLeB_iff (m : ℕ) (hm : m ≤ 286) : primesLeB.contains m = true ↔ m.Prime := by
  rw [← isPrime16_iff m hm]
  suffices h : primesLeB.contains m = isPrime16 m by rw [h]

  if hc0 : m < 50 then exact checkPrimIff_sound 0 50 rfl m (by omega) hc0
  else
  if hc1 : m < 100 then exact checkPrimIff_sound 50 50 rfl m (by omega) hc1
  else
  if hc2 : m < 150 then exact checkPrimIff_sound 100 50 rfl m (by omega) hc2
  else
  if hc3 : m < 200 then exact checkPrimIff_sound 150 50 rfl m (by omega) hc3
  else
  if hc4 : m < 250 then exact checkPrimIff_sound 200 50 rfl m (by omega) hc4
  else
  exact checkPrimIff_sound 250 37 rfl m (by omega) (by omega)

private def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 286 then primesLeB.contains n else primesLeB.all (fun q => n % q != 0)

private lemma isPrimeFast_iff (n : ℕ) (hn : n < 82369) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with hle
  · exact primesLeB_iff n hle
  · simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_contra hnp
      have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_le : n.minFac ≤ 286 := by nlinarith
      have hmem : n.minFac ∈ primesLeB := by
        simpa [List.contains_eq_mem] using (primesLeB_iff n.minFac hmin_le).mpr hmin_p
      exact h n.minFac hmem (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
    · intro hp q hqm hmod
      have hqle : q ≤ 286 := by
        have : ∀ x ∈ primesLeB, x ≤ 286 := by decide
        exact this q hqm
      have hqp : q.Prime := (primesLeB_iff q hqle).mp (by simpa [List.contains_eq_mem] using hqm)
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · have := hqp.two_le; omega
      · omega

private def checkOddWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | n :: ns =>
    let ok := if n == 0 then !isPrimeFast start
      else
        let q := n * n - start
        (start ≤ n * n) && (q < 82369) && isPrimeFast q
    ok && checkOddWits (start + 2) ns

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → start + 2 * ws.length ≤ 82369 → checkOddWits start ws = true →
      ∀ p : ℕ, p.Prime → p % 2 = 1 → start ≤ p → p < start + 2 * ws.length →
        ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q
  | _, [], _, _, _, p, _, _, h1, h2 => by simp at h2; omega
  | start, n :: ns, hst, hbd, h, p, hp_prime, hp, h1, h2 => by
    simp only [checkOddWits, Bool.and_eq_true] at h
    by_cases heq : p = start
    · subst heq
      have hok := h.1
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hok
        have hp_t : isPrimeFast p = true := (isPrimeFast_iff p (by simp at hbd; omega)).mpr hp_prime
        rw [hp_t] at hok; cases hok
      · have hn0b : (n == 0) = false := beq_false_of_ne hn0
        simp only [hn0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨hle, hqb⟩, hqp⟩
        refine ⟨(n : ℤ), n * n - p, (isPrimeFast_iff _ hqb).mp hqp, ?_⟩
        have : (n * n - p : ℕ) + p = n * n := Nat.sub_add_cancel hle
        zify [hle] at this ⊢
        linarith
    · exact checkOddWits_sound (start + 2) ns (by omega) (by simp at hbd ⊢; omega) h.2 p hp_prime hp (by omega) (by simp at h2; omega)

private def w0 : List ℕ := [4, 4, 3, 0, 4, 4, 0, 6, 6, 0, 5, 0, 0, 6, 6, 0, 0, 12, 0, 8, 12, 0, 7, 0, 0, 8, 0, 0, 8, 8, 0, 0, 18, 0, 10, 12, 0, 0, 9, 0, 10, 0, 0, 10, 0, 0, 0, 10, 0, 12]
private lemma ch0 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3 ≤ p → p < 103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3 w0 (by omega) (by decide) rfl
private def w1 : List ℕ := [12, 0, 12, 24, 0, 12, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 12, 12, 0, 0, 0, 0, 14, 18, 0, 0, 18, 0, 0, 42, 0, 13, 0, 0, 14, 0, 0, 14, 30, 0, 0, 0, 0, 14, 14, 0, 16, 30, 0]
private lemma ch1 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 103 ≤ p → p < 203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 103 w1 (by omega) (by decide) rfl
private def w2 : List ℕ := [0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 15, 0, 16, 24, 0, 16, 0, 0, 16, 18, 0, 0, 0, 0, 16, 0, 0, 18, 0, 0, 18, 0, 0, 20, 18, 0, 0, 18, 0, 18, 18, 0, 0, 0, 0, 18, 0, 0, 0, 0]
private lemma ch2 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 203 ≤ p → p < 303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 203 w2 (by omega) (by decide) rfl
private def w3 : List ℕ := [0, 0, 18, 0, 18, 18, 0, 18, 0, 0, 0, 0, 0, 0, 30, 0, 0, 24, 0, 0, 0, 0, 20, 24, 0, 20, 0, 0, 19, 0, 0, 0, 36, 0, 0, 48, 0, 0, 24, 0, 20, 0, 0, 20, 0, 0, 0, 20, 0, 22]
private lemma ch3 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 303 ≤ p → p < 403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 303 w3 (by omega) (by decide) rfl
private def w4 : List ℕ := [0, 0, 0, 24, 0, 0, 0, 0, 24, 30, 0, 0, 0, 0, 22, 30, 0, 0, 21, 0, 22, 0, 0, 24, 0, 0, 0, 30, 0, 22, 24, 0, 22, 0, 0, 0, 0, 0, 22, 0, 0, 0, 24, 0, 28, 0, 0, 0, 30, 0]
private lemma ch4 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 403 ≤ p → p < 503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 403 w4 (by omega) (by decide) rfl
private def w5 : List ℕ := [24, 0, 0, 24, 0, 0, 0, 0, 0, 28, 24, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 24, 0, 0, 0, 0, 24, 0, 0, 24, 0, 0, 24, 24, 0, 0, 36, 0, 0, 0, 0, 26, 0, 0, 26, 0, 0, 34, 42]
private lemma ch5 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 503 ≤ p → p < 603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 503 w5 (by omega) (by decide) rfl
private def w6 : List ℕ := [0, 0, 30, 0, 0, 36, 0, 26, 30, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 32, 30, 0, 26, 0, 0, 26, 0, 0, 26, 30, 0, 0, 0, 0, 0, 26, 0, 28, 0, 0, 28, 0, 0, 0, 48, 0, 0, 0, 0, 28]
private lemma ch6 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 603 ≤ p → p < 703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 603 w6 (by omega) (by decide) rfl
private def w7 : List ℕ := [0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, 0, 27, 0, 0, 30, 0, 0, 36, 0, 28, 0, 0, 0, 30, 0, 0, 60, 0, 28, 0, 0, 0, 30, 0, 28, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0]
private lemma ch7 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 703 ≤ p → p < 803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 703 w7 (by omega) (by decide) rfl
private def w8 : List ℕ := [0, 0, 0, 34, 30, 0, 0, 0, 0, 30, 42, 0, 30, 30, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 30, 0, 30, 30, 0, 30, 0, 0, 0, 0, 0, 0, 30, 0, 30, 30, 0, 30, 0, 0, 0, 0, 0, 0, 0]
private lemma ch8 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 803 ≤ p → p < 903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 803 w8 (by omega) (by decide) rfl
private def w9 : List ℕ := [0, 0, 36, 0, 32, 0, 0, 0, 54, 0, 0, 0, 0, 34, 0, 0, 0, 36, 0, 32, 0, 0, 36, 0, 0, 32, 0, 0, 0, 0, 0, 0, 42, 0, 32, 0, 0, 32, 0, 0, 32, 0, 0, 0, 42, 0, 0, 48, 0, 0]
private lemma ch9 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 903 ≤ p → p < 1003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 903 w9 (by omega) (by decide) rfl
private def w10 : List ℕ := [0, 0, 0, 54, 0, 32, 0, 0, 32, 32, 0, 0, 0, 0, 40, 36, 0, 0, 36, 0, 0, 0, 0, 34, 60, 0, 0, 0, 0, 38, 36, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 38, 54, 0, 34, 0, 0]
private lemma ch10 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1003 ≤ p → p < 1103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1003 w10 (by omega) (by decide) rfl
private def w11 : List ℕ := [34, 0, 0, 34, 0, 0, 0, 36, 0, 0, 36, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 34, 0, 0, 0, 0, 38, 0, 0, 0, 42, 0, 0, 0, 0, 38, 0, 0, 36, 0, 0, 36, 0, 0, 0, 42]
private lemma ch11 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1103 ≤ p → p < 1203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1103 w11 (by omega) (by decide) rfl
private def w12 : List ℕ := [0, 0, 0, 0, 0, 36, 0, 36, 0, 0, 35, 0, 0, 36, 90, 0, 0, 36, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 36, 36, 0, 36, 0, 0, 36, 36, 0, 0, 42, 0, 42]
private lemma ch12 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1203 ≤ p → p < 1303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1203 w12 (by omega) (by decide) rfl
private def w13 : List ℕ := [42, 0, 38, 0, 0, 0, 0, 0, 40, 42, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 37, 0, 0, 38, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0]
private lemma ch13 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1303 ≤ p → p < 1403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1303 w13 (by omega) (by decide) rfl
private def w14 : List ℕ := [0, 0, 0, 40, 0, 0, 0, 0, 0, 0, 48, 0, 38, 54, 0, 38, 0, 0, 38, 0, 0, 0, 42, 0, 40, 42, 0, 0, 60, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 42, 42, 0, 40, 54, 0, 40, 0, 0, 40, 0]
private lemma ch14 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1403 ≤ p → p < 1503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1403 w14 (by omega) (by decide) rfl
private def w15 : List ℕ := [0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 42, 0, 0, 0, 42, 0, 0, 0, 0, 0, 48, 0, 0, 54, 0, 40, 0, 0, 40, 0, 0, 0, 42, 0, 40, 0, 0, 0, 66, 0, 40, 0, 0, 0, 0, 0, 0, 40, 0, 42]
private lemma ch15 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1503 ≤ p → p < 1603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1503 w15 (by omega) (by decide) rfl
private def w16 : List ℕ := [0, 0, 42, 54, 0, 42, 0, 0, 44, 48, 0, 0, 42, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 42, 0, 42, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 42, 54, 0]
private lemma ch16 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1603 ≤ p → p < 1703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1603 w16 (by omega) (by decide) rfl
private def w17 : List ℕ := [0, 0, 0, 44, 0, 0, 0, 0, 0, 42, 42, 0, 0, 0, 0, 42, 0, 0, 0, 42, 0, 0, 42, 0, 0, 42, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 48, 0, 44, 60, 0, 0, 0, 0, 0, 48]
private lemma ch17 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1703 ≤ p → p < 1803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1703 w17 (by omega) (by decide) rfl
private def w18 : List ℕ := [0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 44, 0, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 48, 0, 0, 54, 0, 48, 48, 0, 44, 60, 0, 0, 0, 0, 44, 0, 0, 0, 0, 0, 50]
private lemma ch18 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1803 ≤ p → p < 1903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1803 w18 (by omega) (by decide) rfl
private def w19 : List ℕ := [0, 0, 44, 0, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 44, 44, 0, 0, 0, 0, 0, 0, 0, 46, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 46, 0, 0, 0, 48, 0, 0, 48, 0, 48, 60, 0]
private lemma ch19 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 1903 ≤ p → p < 2003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 1903 w19 (by omega) (by decide) rfl
private def w20 : List ℕ := [46, 0, 0, 0, 48, 0, 0, 60, 0, 0, 0, 0, 46, 54, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 46, 0, 0, 46, 0, 0, 0, 0, 0, 48, 66, 0, 46, 54, 0, 0, 0, 0, 46, 0]
private lemma ch20 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2003 ≤ p → p < 2103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2003 w20 (by omega) (by decide) rfl
private def w21 : List ℕ := [0, 0, 0, 0, 46, 46, 0, 0, 0, 0, 0, 0, 0, 54, 48, 0, 0, 48, 0, 48, 54, 0, 0, 0, 0, 48, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch21 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2103 ≤ p → p < 2203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2103 w21 (by omega) (by decide) rfl
private def w22 : List ℕ := [48, 0, 47, 0, 0, 52, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 48, 54, 0, 48, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 48, 54, 0, 48, 0, 0, 0, 48, 0, 0, 48, 0, 0, 48, 0, 48, 0, 0]
private lemma ch22 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2203 ≤ p → p < 2303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2203 w22 (by omega) (by decide) rfl
private def w23 : List ℕ := [0, 0, 0, 50, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 0, 0, 54, 60, 0, 0, 54, 0, 50, 0, 0, 52, 0, 0, 0, 0, 0, 0, 60, 0, 0, 60, 0, 58, 60, 0, 0, 90, 0, 50, 0, 0, 49, 0]
private lemma ch23 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2303 ≤ p → p < 2403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2303 w23 (by omega) (by decide) rfl
private def w24 : List ℕ := [0, 0, 0, 0, 50, 0, 0, 50, 0, 0, 52, 0, 0, 0, 0, 0, 0, 54, 0, 50, 0, 0, 50, 0, 0, 0, 0, 0, 50, 0, 0, 0, 54, 0, 0, 54, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch24 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2403 ≤ p → p < 2503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2403 w24 (by omega) (by decide) rfl
private def w25 : List ℕ := [60, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 52, 0, 0, 0, 60, 0, 54, 0, 0, 54, 60, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 52, 72, 0, 0, 0, 0]
private lemma ch25 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2503 ≤ p → p < 2603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2503 w25 (by omega) (by decide) rfl
private def w26 : List ℕ := [0, 0, 0, 54, 0, 0, 0, 60, 0, 52, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 52, 54, 0, 52, 0, 0, 0, 60, 0, 0, 54, 0, 0, 54, 0, 52, 54, 0, 52, 0, 0, 52, 0]
private lemma ch26 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2603 ≤ p → p < 2703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2603 w26 (by omega) (by decide) rfl
private def w27 : List ℕ := [0, 0, 72, 0, 58, 60, 0, 0, 54, 0, 0, 0, 0, 64, 102, 0, 0, 0, 0, 60, 0, 0, 0, 54, 0, 54, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 54, 60, 0, 0, 66, 0, 58]
private lemma ch27 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2703 ≤ p → p < 2803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2703 w27 (by omega) (by decide) rfl
private def w28 : List ℕ := [54, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 54, 0, 54, 0, 0, 54, 0, 0, 0, 72, 0, 0, 54, 0, 58, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 54, 0, 0, 0, 0, 54, 0, 0]
private lemma ch28 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2803 ≤ p → p < 2903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2803 w28 (by omega) (by decide) rfl
private def w29 : List ℕ := [54, 0, 0, 54, 0, 0, 0, 60, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 56, 0, 0, 0, 0, 0, 0, 60, 0, 56, 0, 0, 56, 0, 0, 56, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 60]
private lemma ch29 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 2903 ≤ p → p < 3003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 2903 w29 (by omega) (by decide) rfl
private def w30 : List ℕ := [0, 0, 0, 0, 58, 0, 0, 0, 90, 0, 55, 0, 0, 0, 0, 0, 0, 60, 0, 68, 0, 0, 0, 66, 0, 0, 0, 0, 0, 78, 0, 0, 66, 0, 0, 0, 0, 0, 60, 0, 56, 0, 0, 56, 0, 0, 0, 0, 0, 0]
private lemma ch30 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3003 ≤ p → p < 3103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3003 w30 (by omega) (by decide) rfl
private def w31 : List ℕ := [0, 0, 0, 60, 0, 0, 0, 0, 56, 60, 0, 0, 0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 58, 60, 0, 0, 0, 0, 0, 60, 0, 0, 72, 0, 58, 0, 0, 0, 0, 0]
private lemma ch31 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3103 ≤ p → p < 3203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3103 w31 (by omega) (by decide) rfl
private def w32 : List ℕ := [60, 0, 0, 64, 0, 0, 0, 60, 0, 60, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58, 60, 0, 58, 66, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 90]
private lemma ch32 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3203 ≤ p → p < 3303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3203 w32 (by omega) (by decide) rfl
private def w33 : List ℕ := [0, 0, 60, 0, 0, 72, 0, 0, 60, 0, 58, 0, 0, 60, 60, 0, 0, 0, 0, 0, 60, 0, 58, 0, 0, 0, 0, 0, 58, 58, 0, 0, 0, 0, 60, 60, 0, 0, 0, 0, 0, 0, 0, 60, 78, 0, 0, 0, 0, 0]
private lemma ch33 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3303 ≤ p → p < 3403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3303 w33 (by omega) (by decide) rfl
private def w34 : List ℕ := [0, 0, 60, 0, 0, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 90, 0, 60, 60, 0, 70, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 60, 0]
private lemma ch34 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3403 ≤ p → p < 3503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3403 w34 (by omega) (by decide) rfl
private def w35 : List ℕ := [0, 0, 0, 0, 60, 0, 0, 60, 0, 0, 0, 0, 60, 60, 0, 60, 0, 0, 60, 60, 0, 0, 60, 0, 0, 0, 0, 60, 60, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0, 60, 60, 0, 0, 0, 0, 60, 0, 0, 0, 0]
private lemma ch35 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3503 ≤ p → p < 3603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3503 w35 (by omega) (by decide) rfl
private def w36 : List ℕ := [0, 0, 78, 0, 0, 66, 0, 62, 0, 0, 66, 0, 0, 0, 72, 0, 0, 66, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 62, 66, 0, 62, 0, 0, 0, 0, 0, 0, 72, 0, 0, 66, 0, 72]
private lemma ch36 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3603 ≤ p → p < 3703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3603 w36 (by omega) (by decide) rfl
private def w37 : List ℕ := [0, 0, 0, 66, 0, 0, 0, 0, 61, 0, 0, 0, 78, 0, 0, 72, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 68, 66, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 66, 0, 62, 0, 0]
private lemma ch37 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3703 ≤ p → p < 3803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3703 w37 (by omega) (by decide) rfl
private def w38 : List ℕ := [62, 0, 0, 0, 0, 0, 0, 0, 0, 62, 72, 0, 0, 0, 0, 62, 0, 0, 0, 0, 0, 0, 66, 0, 68, 66, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 66, 0, 68, 0, 0, 0, 66, 0, 0, 0, 0, 0, 0]
private lemma ch38 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3803 ≤ p → p < 3903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3803 w38 (by omega) (by decide) rfl
private def w39 : List ℕ := [0, 0, 66, 0, 88, 0, 0, 64, 84, 0, 64, 0, 0, 64, 78, 0, 0, 0, 0, 0, 78, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 78]
private lemma ch39 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 3903 ≤ p → p < 4003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 3903 w39 (by omega) (by decide) rfl
private def w40 : List ℕ := [66, 0, 64, 0, 0, 64, 0, 0, 66, 72, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 90, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 64, 0, 0, 0, 0, 0, 64, 64, 0, 0, 66, 0]
private lemma ch40 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4003 ≤ p → p < 4103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4003 w40 (by omega) (by decide) rfl
private def w41 : List ℕ := [0, 0, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 66, 66, 0, 66, 0, 0, 70, 0, 0, 0, 0, 0, 0, 72, 0, 66, 66, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72]
private lemma ch41 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4103 ≤ p → p < 4203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4103 w41 (by omega) (by decide) rfl
private def w42 : List ℕ := [0, 0, 0, 0, 78, 0, 0, 66, 66, 0, 0, 0, 0, 66, 72, 0, 0, 0, 0, 68, 66, 0, 0, 0, 0, 66, 0, 0, 66, 78, 0, 0, 0, 0, 68, 66, 0, 0, 0, 0, 66, 0, 0, 66, 0, 0, 0, 66, 0, 0]
private lemma ch42 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4203 ≤ p → p < 4303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4203 w42 (by omega) (by decide) rfl
private def w43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 0, 66, 66, 0, 0, 0, 0, 66, 0, 0, 0, 72, 0, 0, 72, 0, 0, 0, 0, 68, 0, 0, 0, 0, 0, 0, 0, 0, 68, 0, 0, 68, 0, 0]
private lemma ch43 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4303 ≤ p → p < 4403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4303 w43 (by omega) (by decide) rfl
private def w44 : List ℕ := [0, 0, 0, 70, 0, 0, 0, 0, 0, 70, 72, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 78, 0, 68, 0, 0, 68, 0, 0, 74, 0, 0, 0, 0, 0, 0, 0, 0, 70, 72, 0, 0, 0, 0, 68, 0, 0, 0, 0]
private lemma ch44 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4403 ≤ p → p < 4503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4403 w44 (by omega) (by decide) rfl
private def w45 : List ℕ := [0, 0, 72, 0, 0, 78, 0, 68, 90, 0, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, 114, 0, 0, 0, 0, 0, 78, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 68, 0, 0, 0, 72, 0, 0, 72, 0, 0]
private lemma ch45 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4503 ≤ p → p < 4603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4503 w45 (by omega) (by decide) rfl
private def w46 : List ℕ := [78, 0, 0, 0, 0, 0, 0, 0, 0, 68, 0, 0, 0, 0, 0, 0, 0, 70, 84, 0, 70, 0, 0, 70, 78, 0, 0, 78, 0, 0, 72, 0, 0, 0, 0, 70, 0, 0, 74, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0]
private lemma ch46 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4603 ≤ p → p < 4703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4603 w46 (by omega) (by decide) rfl
private def w47 : List ℕ := [70, 0, 0, 0, 0, 0, 0, 0, 0, 70, 72, 0, 0, 90, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 70, 0, 0, 0, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 70, 84, 0, 70, 0, 0, 70, 72]
private lemma ch47 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4703 ≤ p → p < 4803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4703 w47 (by omega) (by decide) rfl
private def w48 : List ℕ := [0, 0, 0, 0, 0, 84, 0, 70, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 0, 0, 0, 70, 0, 0, 70, 0, 0, 0, 0, 0, 70, 0, 0, 0, 0, 0, 0]
private lemma ch48 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4803 ≤ p → p < 4903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4803 w48 (by omega) (by decide) rfl
private def w49 : List ℕ := [72, 0, 0, 90, 0, 0, 0, 0, 74, 0, 0, 0, 0, 0, 78, 72, 0, 76, 0, 0, 72, 0, 0, 0, 72, 0, 0, 72, 0, 0, 0, 0, 74, 84, 0, 72, 0, 0, 0, 0, 0, 0, 72, 0, 0, 72, 0, 0, 96, 0]
private lemma ch49 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 4903 ≤ p → p < 5003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 4903 w49 (by omega) (by decide) rfl
private def w50 : List ℕ := [72, 0, 0, 74, 72, 0, 0, 0, 0, 72, 78, 0, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 0, 0, 78, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 72, 0, 0, 72, 0, 0, 0, 0, 0, 76, 72]
private lemma ch50 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5003 ≤ p → p < 5103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5003 w50 (by omega) (by decide) rfl
private def w51 : List ℕ := [0, 0, 78, 0, 0, 72, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 72, 0, 0, 0, 0, 0, 0, 72, 0, 72, 0, 0, 0, 72, 0, 0, 0, 0, 76, 0, 0, 0, 78, 0, 0]
private lemma ch51 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5103 ≤ p → p < 5203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5103 w51 (by omega) (by decide) rfl
private def w52 : List ℕ := [0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 78, 84, 0, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 0, 0, 0, 0, 76, 0, 0, 74, 90, 0, 0, 0, 0, 0, 0, 0, 74, 0, 0]
private lemma ch52 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5203 ≤ p → p < 5303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5203 w52 (by omega) (by decide) rfl
private def w53 : List ℕ := [74, 0, 0, 74, 0, 0, 0, 0, 0, 0, 78, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 84, 0, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 74, 0, 0, 74, 0, 0, 84, 0]
private lemma ch53 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5303 ≤ p → p < 5403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5303 w53 (by omega) (by decide) rfl
private def w54 : List ℕ := [0, 0, 78, 0, 0, 90, 0, 74, 84, 0, 0, 0, 0, 0, 78, 0, 0, 78, 0, 78, 78, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 0, 0, 78, 90, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 82]
private lemma ch54 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5403 ≤ p → p < 5503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5403 w54 (by omega) (by decide) rfl
private def w55 : List ℕ := [84, 0, 76, 0, 0, 0, 0, 0, 76, 78, 0, 0, 78, 0, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 78, 0, 0, 84, 0, 80, 0, 0, 0, 78, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0]
private lemma ch55 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5503 ≤ p → p < 5603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5503 w55 (by omega) (by decide) rfl
private def w56 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75, 0, 0, 0, 0, 0, 0, 0, 76, 78, 0, 0, 84, 0, 78, 78, 0, 80, 90, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 0, 78, 0, 0, 84, 0, 76, 0, 0, 0, 78]
private lemma ch56 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5603 ≤ p → p < 5703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5603 w56 (by omega) (by decide) rfl
private def w57 : List ℕ := [0, 0, 0, 0, 78, 0, 0, 76, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 80, 90, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 80, 0, 0, 0, 78, 0, 0, 0, 0, 78]
private lemma ch57 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5703 ≤ p → p < 5803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5703 w57 (by omega) (by decide) rfl
private def w58 : List ℕ := [0, 0, 78, 0, 0, 78, 0, 0, 0, 78, 0, 0, 78, 0, 0, 0, 0, 0, 84, 0, 78, 0, 0, 90, 78, 0, 0, 78, 0, 78, 0, 0, 82, 84, 0, 0, 0, 0, 80, 102, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0]
private lemma ch58 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5803 ≤ p → p < 5903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5803 w58 (by omega) (by decide) rfl
private def w59 : List ℕ := [78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102, 0, 77, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0]
private lemma ch59 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 5903 ≤ p → p < 6003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 5903 w59 (by omega) (by decide) rfl
private def w60 : List ℕ := [0, 0, 84, 0, 78, 0, 0, 0, 0, 0, 0, 0, 0, 86, 0, 0, 0, 78, 0, 0, 78, 0, 78, 0, 0, 78, 0, 0, 0, 0, 0, 0, 78, 0, 0, 78, 0, 0, 78, 0, 0, 0, 0, 80, 108, 0, 0, 0, 0, 90]
private lemma ch60 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6003 ≤ p → p < 6103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6003 w60 (by omega) (by decide) rfl
private def w61 : List ℕ := [0, 0, 0, 0, 0, 86, 0, 0, 0, 90, 0, 0, 0, 0, 80, 96, 0, 0, 0, 0, 80, 0, 0, 0, 90, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 84, 0]
private lemma ch61 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6103 ≤ p → p < 6203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6103 w61 (by omega) (by decide) rfl
private def w62 : List ℕ := [80, 0, 0, 0, 90, 0, 0, 84, 0, 80, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 82, 0, 0, 80, 0, 0, 80, 102, 0, 0, 90, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 80, 138]
private lemma ch62 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6203 ≤ p → p < 6303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6203 w62 (by omega) (by decide) rfl
private def w63 : List ℕ := [0, 0, 0, 0, 80, 0, 0, 80, 0, 0, 82, 0, 0, 80, 0, 0, 0, 84, 0, 0, 114, 0, 0, 0, 0, 80, 0, 0, 80, 108, 0, 0, 90, 0, 0, 84, 0, 0, 84, 0, 0, 0, 0, 80, 0, 0, 0, 80, 0, 0]
private lemma ch63 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6303 ≤ p → p < 6403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6303 w63 (by omega) (by decide) rfl
private def w64 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 120, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 82, 0, 0, 0, 90, 0, 0, 0, 0, 82, 0, 0, 0, 0, 0]
private lemma ch64 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6403 ≤ p → p < 6503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6403 w64 (by omega) (by decide) rfl
private def w65 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 82, 84, 0, 0, 0, 0, 88, 0, 0, 84, 102, 0, 0, 84, 0, 88, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0]
private lemma ch65 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6503 ≤ p → p < 6603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6503 w65 (by omega) (by decide) rfl
private def w66 : List ℕ := [0, 0, 84, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0, 84, 90, 0, 0, 0, 0, 0, 84, 0, 0, 114, 0, 0, 0, 0, 84, 90, 0, 0, 0, 0, 82]
private lemma ch66 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6603 ≤ p → p < 6703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6603 w66 (by omega) (by decide) rfl
private def w67 : List ℕ := [84, 0, 0, 84, 0, 0, 0, 0, 82, 0, 0, 0, 0, 0, 0, 90, 0, 86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 84, 0, 0, 0, 0, 0, 0, 0, 84, 90, 0, 0, 0, 0, 88, 84, 0, 0, 0, 0]
private lemma ch67 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6703 ≤ p → p < 6803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6703 w67 (by omega) (by decide) rfl
private def w68 : List ℕ := [86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 84, 84, 0, 84, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 84, 0, 0, 90, 90, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 84, 0]
private lemma ch68 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6803 ≤ p → p < 6903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6803 w68 (by omega) (by decide) rfl
private def w69 : List ℕ := [0, 0, 84, 0, 92, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 84, 0, 0, 0, 0, 84, 108, 0, 0, 84, 0, 88, 0, 0, 84, 0, 0, 84, 0, 0, 0, 90, 0, 0, 84, 0, 88]
private lemma ch69 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 6903 ≤ p → p < 7003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 6903 w69 (by omega) (by decide) rfl
private def w70 : List ℕ := [0, 0, 0, 0, 0, 84, 0, 0, 84, 0, 0, 0, 84, 0, 0, 0, 0, 0, 84, 0, 84, 0, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch70 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7003 ≤ p → p < 7103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7003 w70 (by omega) (by decide) rfl
private def w71 : List ℕ := [86, 0, 0, 90, 0, 0, 0, 0, 0, 100, 0, 0, 86, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 88, 0, 0, 90, 0, 0, 0, 0]
private lemma ch71 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7103 ≤ p → p < 7203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7103 w71 (by omega) (by decide) rfl
private def w72 : List ℕ := [0, 0, 108, 0, 98, 90, 0, 0, 90, 0, 0, 0, 0, 86, 0, 0, 0, 90, 0, 0, 90, 0, 86, 0, 0, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 0, 0, 0, 0, 0, 0, 120, 0, 0]
private lemma ch72 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7203 ≤ p → p < 7303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7203 w72 (by omega) (by decide) rfl
private def w73 : List ℕ := [0, 0, 86, 96, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 90, 126, 0, 0, 0, 0, 0, 0, 0, 86, 150, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 0, 0, 0, 0]
private lemma ch73 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7303 ≤ p → p < 7403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7303 w73 (by omega) (by decide) rfl
private def w74 : List ℕ := [0, 0, 0, 0, 108, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 88, 0, 0, 0, 0, 0, 0, 0, 0, 88, 0, 0, 90, 90, 0, 0, 0, 0, 0, 0, 0, 0, 102, 0, 88, 0, 0, 88, 114, 0, 0, 0, 0, 90, 0]
private lemma ch74 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7403 ≤ p → p < 7503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7403 w74 (by omega) (by decide) rfl
private def w75 : List ℕ := [0, 0, 90, 0, 0, 0, 0, 88, 0, 0, 90, 0, 0, 90, 0, 0, 0, 90, 0, 98, 0, 0, 88, 96, 0, 0, 0, 0, 90, 102, 0, 0, 0, 0, 0, 108, 0, 88, 0, 0, 92, 0, 0, 96, 90, 0, 0, 0, 0, 0]
private lemma ch75 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7503 ≤ p → p < 7603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7503 w75 (by omega) (by decide) rfl
private def w76 : List ℕ := [96, 0, 88, 0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 88, 0, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 88, 0, 0, 0, 90, 0, 0, 114, 0, 88, 0, 0, 0, 90, 0]
private lemma ch76 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7603 ≤ p → p < 7703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7603 w76 (by omega) (by decide) rfl
private def w77 : List ℕ := [88, 0, 0, 0, 0, 0, 0, 90, 0, 0, 96, 0, 88, 0, 0, 0, 0, 0, 0, 88, 0, 0, 0, 0, 0, 90, 0, 96, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 90, 0, 0, 0, 0]
private lemma ch77 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7703 ≤ p → p < 7803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7703 w77 (by omega) (by decide) rfl
private def w78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90, 0, 0, 90, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 94, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90, 0, 90, 120, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 90]
private lemma ch78 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7803 ≤ p → p < 7903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7803 w78 (by omega) (by decide) rfl
private def w79 : List ℕ := [0, 0, 90, 0, 0, 0, 0, 0, 89, 0, 0, 0, 90, 0, 0, 90, 0, 90, 0, 0, 0, 0, 0, 90, 90, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0]
private lemma ch79 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 7903 ≤ p → p < 8003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 7903 w79 (by omega) (by decide) rfl
private def w80 : List ℕ := [0, 0, 0, 94, 90, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 90, 0, 0, 90, 90, 0, 90, 0, 0, 0, 120]
private lemma ch80 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8003 ≤ p → p < 8103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8003 w80 (by omega) (by decide) rfl
private def w81 : List ℕ := [0, 0, 0, 0, 92, 0, 0, 92, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92, 0, 0, 0, 0, 0, 0, 102, 0, 0, 96, 0, 92, 0, 0, 0, 114, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 0]
private lemma ch81 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8103 ≤ p → p < 8203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8103 w81 (by omega) (by decide) rfl
private def w82 : List ℕ := [0, 0, 0, 114, 0, 0, 0, 0, 94, 132, 0, 0, 0, 0, 92, 96, 0, 92, 0, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 96, 0, 92, 0, 0, 0, 0, 0, 0, 96, 0, 92, 102, 0, 92, 0, 0]
private lemma ch82 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8203 ≤ p → p < 8303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8203 w82 (by omega) (by decide) rfl
private def w83 : List ℕ := [0, 0, 0, 0, 120, 0, 0, 102, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 92, 0, 0, 94, 0, 0, 0, 96, 0, 0, 0, 0, 94, 96, 0, 0, 0, 0, 0, 0]
private lemma ch83 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8303 ≤ p → p < 8403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8303 w83 (by omega) (by decide) rfl
private def w84 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 92, 0, 0, 96, 102, 0, 0, 0, 0, 0, 96, 0, 92, 0, 0, 0, 0, 0, 0, 92, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98]
private lemma ch84 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8403 ≤ p → p < 8503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8403 w84 (by omega) (by decide) rfl
private def w85 : List ℕ := [0, 0, 0, 0, 0, 98, 0, 0, 0, 120, 0, 0, 102, 0, 0, 0, 0, 102, 96, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 94, 0, 0, 0, 102, 0, 0, 0, 0, 0, 0, 0, 94, 96, 0]
private lemma ch85 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8503 ≤ p → p < 8603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8503 w85 (by omega) (by decide) rfl
private def w86 : List ℕ := [0, 0, 0, 94, 0, 0, 0, 0, 0, 0, 96, 0, 98, 96, 0, 0, 0, 0, 0, 108, 0, 0, 93, 0, 0, 0, 0, 0, 0, 0, 94, 0, 0, 94, 0, 0, 0, 132, 0, 100, 0, 0, 0, 120, 0, 96, 0, 0, 94, 0]
private lemma ch86 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8603 ≤ p → p < 8703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8603 w86 (by omega) (by decide) rfl
private def w87 : List ℕ := [0, 0, 96, 0, 0, 96, 0, 0, 150, 0, 0, 0, 0, 0, 120, 0, 0, 96, 0, 98, 0, 0, 94, 0, 0, 94, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch87 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8703 ≤ p → p < 8803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8703 w87 (by omega) (by decide) rfl
private def w88 : List ℕ := [102, 0, 94, 0, 0, 0, 0, 0, 94, 102, 0, 0, 0, 0, 94, 0, 0, 96, 114, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 98, 96, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 102, 0, 0, 0, 0]
private lemma ch88 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8803 ≤ p → p < 8903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8803 w88 (by omega) (by decide) rfl
private def w89 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 120, 0, 96, 0, 0, 0, 138, 0, 0, 0, 0, 98, 0, 0, 0, 0, 0, 98, 0, 0, 100, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106, 108]
private lemma ch89 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 8903 ≤ p → p < 9003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 8903 w89 (by omega) (by decide) rfl
private def w90 : List ℕ := [0, 0, 108, 0, 98, 120, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 98, 96, 0, 0, 96, 0, 0, 0, 0, 96, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0]
private lemma ch90 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9003 ≤ p → p < 9103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9003 w90 (by omega) (by decide) rfl
private def w91 : List ℕ := [96, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 96, 0, 96, 0, 0, 0, 0, 0, 0, 132, 0, 0, 96, 0, 98, 0, 0, 0, 0, 0, 96, 0, 0, 0, 102, 0, 0, 96, 0, 0, 0, 0, 0, 96, 0]
private lemma ch91 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9103 ≤ p → p < 9203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9103 w91 (by omega) (by decide) rfl
private def w92 : List ℕ := [96, 0, 0, 96, 0, 0, 0, 0, 0, 98, 0, 0, 100, 0, 0, 0, 0, 0, 100, 102, 0, 0, 0, 0, 0, 0, 0, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 100, 108, 0, 0, 0, 0, 98, 0, 0, 0, 0]
private lemma ch92 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9203 ≤ p → p < 9303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9203 w92 (by omega) (by decide) rfl
private def w93 : List ℕ := [0, 0, 0, 0, 98, 0, 0, 0, 114, 0, 98, 0, 0, 0, 0, 0, 0, 114, 0, 98, 102, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98, 0, 0, 98, 0, 0, 0, 0, 0, 0, 102, 0, 0, 108, 0, 0]
private lemma ch93 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9303 ≤ p → p < 9403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9303 w93 (by omega) (by decide) rfl
private def w94 : List ℕ := [114, 0, 0, 0, 0, 98, 0, 0, 130, 102, 0, 0, 0, 0, 98, 102, 0, 98, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 102, 0, 98, 0, 0, 98, 0, 0, 100, 0, 0, 0, 0, 0, 98, 0, 0, 98, 0, 0]
private lemma ch94 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9403 ≤ p → p < 9503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9403 w94 (by omega) (by decide) rfl
private def w95 : List ℕ := [0, 0, 0, 0, 108, 0, 0, 0, 0, 98, 0, 0, 0, 0, 0, 98, 0, 0, 100, 0, 0, 0, 102, 0, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98, 0, 0, 0, 0, 0, 0, 98]
private lemma ch95 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9503 ≤ p → p < 9603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9503 w95 (by omega) (by decide) rfl
private def w96 : List ℕ := [0, 0, 0, 0, 0, 120, 0, 0, 126, 0, 104, 0, 0, 104, 102, 0, 0, 0, 0, 0, 102, 0, 0, 114, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 0, 0, 0, 102, 120, 0, 0, 0, 0, 100, 0, 0, 0, 114, 0, 0]
private lemma ch96 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9603 ≤ p → p < 9703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9603 w96 (by omega) (by decide) rfl
private def w97 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 100, 102, 0, 0, 0, 0, 0, 108, 0, 0, 114, 0, 100, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 100, 174, 0, 0, 0, 0, 0, 132, 0, 0, 102, 0, 102, 0, 0, 0, 0, 0]
private lemma ch97 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9703 ≤ p → p < 9803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9703 w97 (by omega) (by decide) rfl
private def w98 : List ℕ := [100, 0, 0, 0, 102, 0, 0, 102, 0, 0, 0, 0, 0, 114, 0, 100, 0, 0, 104, 0, 0, 0, 0, 0, 100, 0, 0, 102, 114, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 102, 0, 100, 0, 0, 0, 0, 0, 0, 102]
private lemma ch98 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9803 ≤ p → p < 9903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9803 w98 (by omega) (by decide) rfl
private def w99 : List ℕ := [0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 100, 108, 0, 0, 0, 0, 100, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch99 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 9903 ≤ p → p < 10003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 9903 w99 (by omega) (by decide) rfl
private def w100 : List ℕ := [0, 0, 102, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 0, 0, 102, 114, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 102, 102, 0, 0, 114, 0]
private lemma ch100 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10003 ≤ p → p < 10103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10003 w100 (by omega) (by decide) rfl
private def w101 : List ℕ := [110, 0, 0, 0, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102, 0, 0, 104, 102, 0, 0, 0, 0, 110, 0, 0, 0, 114, 0, 102, 0, 0, 104, 0, 0, 0, 102, 0, 102, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0]
private lemma ch101 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10103 ≤ p → p < 10203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10103 w101 (by omega) (by decide) rfl
private def w102 : List ℕ := [0, 0, 0, 0, 102, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 102, 0, 0, 102, 0, 0, 104, 0, 0, 0, 102, 0, 112, 102, 0, 0, 0, 0, 0, 0, 0, 106, 0, 0, 0, 0, 0, 102]
private lemma ch102 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10203 ≤ p → p < 10303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10203 w102 (by omega) (by decide) rfl
private def w103 : List ℕ := [102, 0, 0, 0, 0, 104, 0, 0, 0, 102, 0, 0, 0, 0, 102, 102, 0, 102, 0, 0, 102, 0, 0, 0, 0, 0, 0, 102, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102, 0, 0, 0, 102, 0]
private lemma ch103 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10303 ≤ p → p < 10403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10303 w103 (by omega) (by decide) rfl
private def w104 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 150, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 104, 126, 0, 104, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 110, 0, 0, 0, 0, 0, 104, 108]
private lemma ch104 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10403 ≤ p → p < 10503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10403 w104 (by omega) (by decide) rfl
private def w105 : List ℕ := [0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 110, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 114, 0, 108]
private lemma ch105 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10503 ≤ p → p < 10603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10503 w105 (by omega) (by decide) rfl
private def w106 : List ℕ := [0, 0, 103, 0, 0, 108, 0, 0, 0, 0, 0, 0, 156, 0, 108, 0, 0, 0, 114, 0, 0, 0, 0, 0, 108, 0, 0, 114, 0, 0, 114, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 110, 0, 0, 0, 0, 0]
private lemma ch106 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10603 ≤ p → p < 10703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10603 w106 (by omega) (by decide) rfl
private def w107 : List ℕ := [0, 0, 0, 104, 108, 0, 0, 0, 0, 0, 108, 0, 0, 114, 0, 104, 0, 0, 110, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 108, 0, 0, 0, 114, 0, 0, 0, 0, 104, 0]
private lemma ch107 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10703 ≤ p → p < 10803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10703 w107 (by omega) (by decide) rfl
private def w108 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 108, 0, 0, 0, 0, 106, 0, 0, 106, 0, 0, 114, 120, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 106, 0, 0, 106, 108, 0, 0, 0, 0, 0]
private lemma ch108 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10803 ≤ p → p < 10903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10803 w108 (by omega) (by decide) rfl
private def w109 : List ℕ := [108, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 120, 0, 0, 0, 0, 110, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 106, 0, 0, 106, 0, 0, 0, 108, 0, 0, 114, 0, 0, 0, 0]
private lemma ch109 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 10903 ≤ p → p < 11003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 10903 w109 (by omega) (by decide) rfl
private def w110 : List ℕ := [106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 106, 126, 0, 0, 0, 0, 106, 108, 0, 0, 0, 0, 0, 114, 0, 106, 0, 0, 108, 0, 0, 0, 0]
private lemma ch110 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11003 ≤ p → p < 11103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11003 w110 (by omega) (by decide) rfl
private def w111 : List ℕ := [0, 0, 0, 0, 0, 132, 0, 108, 114, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 110, 108, 0, 0, 0, 0, 110, 108, 0, 106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0]
private lemma ch111 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11103 ≤ p → p < 11203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11103 w111 (by omega) (by decide) rfl
private def w112 : List ℕ := [0, 0, 0, 0, 0, 106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 108, 0, 0, 0, 132, 0, 0, 144, 0, 110, 0, 0, 0, 0, 0, 110, 0, 0, 110, 0, 0, 0, 114, 0, 0, 0, 0, 0, 114, 0]
private lemma ch112 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11203 ≤ p → p < 11303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11203 w112 (by omega) (by decide) rfl
private def w113 : List ℕ := [0, 0, 0, 0, 108, 0, 0, 108, 0, 112, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 108, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 108, 0, 0, 110, 0]
private lemma ch113 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11303 ≤ p → p < 11403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11303 w113 (by omega) (by decide) rfl
private def w114 : List ℕ := [0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 108, 0, 0, 114, 0, 107, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 108, 0, 0, 0, 0, 0, 108, 0, 0, 140, 108, 0, 0, 108, 0, 0]
private lemma ch114 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11403 ≤ p → p < 11503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11403 w114 (by omega) (by decide) rfl
private def w115 : List ℕ := [114, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 0, 0, 0, 114, 0, 0, 108, 0, 108, 0, 0]
private lemma ch115 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11503 ≤ p → p < 11603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11503 w115 (by omega) (by decide) rfl
private def w116 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 108, 0, 108, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 110, 0, 0, 0, 114, 0, 0, 0, 0, 110, 120]
private lemma ch116 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11603 ≤ p → p < 11703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11603 w116 (by omega) (by decide) rfl
private def w117 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 110, 114, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 114, 0, 110, 0, 0, 110, 0, 0, 0, 0, 0, 112]
private lemma ch117 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11703 ≤ p → p < 11803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11703 w117 (by omega) (by decide) rfl
private def w118 : List ℕ := [0, 0, 110, 0, 0, 118, 0, 0, 0, 120, 0, 0, 126, 0, 110, 114, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 0, 112, 0, 0]
private lemma ch118 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11803 ≤ p → p < 11903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11803 w118 (by omega) (by decide) rfl
private def w119 : List ℕ := [110, 0, 0, 110, 0, 0, 0, 0, 0, 0, 120, 0, 110, 0, 0, 110, 0, 0, 146, 120, 0, 0, 0, 0, 0, 120, 0, 0, 120, 0, 0, 0, 0, 110, 150, 0, 0, 0, 0, 112, 0, 0, 110, 0, 0, 0, 0, 0, 0, 0]
private lemma ch119 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 11903 ≤ p → p < 12003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 11903 w119 (by omega) (by decide) rfl
private def w120 : List ℕ := [0, 0, 120, 0, 110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 110, 114, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 0, 112]
private lemma ch120 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12003 ≤ p → p < 12103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12003 w120 (by omega) (by decide) rfl
private def w121 : List ℕ := [0, 0, 120, 114, 0, 112, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 112, 0, 0, 116, 0, 0, 0, 114, 0, 112, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 112, 0, 0]
private lemma ch121 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12103 ≤ p → p < 12203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12103 w121 (by omega) (by decide) rfl
private def w122 : List ℕ := [118, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 114, 138, 0, 0, 0, 0, 112, 114, 0, 0, 0, 0, 112, 0, 0, 114, 0, 0, 0, 114, 0, 112, 0, 0, 0, 120, 0, 0, 0, 0, 0, 120]
private lemma ch122 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12203 ≤ p → p < 12303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12203 w122 (by omega) (by decide) rfl
private def w123 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 126, 0, 0, 0, 0, 0, 0, 114, 0, 112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 112, 114, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 118]
private lemma ch123 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12303 ≤ p → p < 12403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12303 w123 (by omega) (by decide) rfl
private def w124 : List ℕ := [0, 0, 0, 114, 0, 112, 0, 0, 0, 120, 0, 0, 0, 0, 0, 114, 0, 112, 0, 0, 0, 0, 0, 0, 120, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 112, 0, 0, 116, 0, 0, 0, 114, 0, 112, 0, 0, 112, 0, 0]
private lemma ch124 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12403 ≤ p → p < 12503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12403 w124 (by omega) (by decide) rfl
private def w125 : List ℕ := [112, 0, 0, 0, 120, 0, 0, 114, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 112, 112, 0, 0, 114, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 116, 0, 0, 0, 114, 0, 0, 168, 0, 0, 120, 0, 0, 0, 0, 0, 222]
private lemma ch125 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12503 ≤ p → p < 12603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12503 w125 (by omega) (by decide) rfl
private def w126 : List ℕ := [0, 0, 0, 0, 120, 114, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 118, 0, 0, 114, 0, 0, 120, 0, 0, 114, 0, 0, 0, 0, 0, 122, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 0, 144, 0, 0]
private lemma ch126 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12603 ≤ p → p < 12703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12603 w126 (by omega) (by decide) rfl
private def w127 : List ℕ := [114, 0, 0, 0, 0, 114, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 118, 0, 0, 0, 0, 0, 0, 114, 0, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 120, 0, 0, 0, 114, 0]
private lemma ch127 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12703 ≤ p → p < 12803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12703 w127 (by omega) (by decide) rfl
private def w128 : List ℕ := [0, 0, 0, 116, 0, 0, 0, 0, 0, 118, 114, 0, 0, 114, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 114, 0, 0, 114, 0]
private lemma ch128 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12803 ≤ p → p < 12903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12803 w128 (by omega) (by decide) rfl
private def w129 : List ℕ := [0, 0, 114, 0, 118, 0, 0, 114, 120, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 114, 0, 0, 114, 0, 0, 0, 114, 0, 0, 114, 0, 0, 114, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 120]
private lemma ch129 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 12903 ≤ p → p < 13003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 12903 w129 (by omega) (by decide) rfl
private def w130 : List ℕ := [132, 0, 116, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 116, 0, 0, 118, 0, 0, 130, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 120, 0]
private lemma ch130 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13003 ≤ p → p < 13103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13003 w130 (by omega) (by decide) rfl
private def w131 : List ℕ := [116, 0, 0, 116, 0, 0, 0, 0, 0, 120, 0, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 118, 0, 0, 0, 144, 0, 116, 0, 0, 0, 120, 0, 0, 120, 0, 0, 120, 0, 116, 0, 0, 0, 0, 0, 0, 0]
private lemma ch131 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13103 ≤ p → p < 13203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13103 w131 (by omega) (by decide) rfl
private def w132 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 116, 120, 0, 0, 0, 0, 116, 0, 0, 0, 0, 0, 118, 0, 0, 0, 120, 0, 0, 0, 0, 116, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 120, 0, 0]
private lemma ch132 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13203 ≤ p → p < 13303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13203 w132 (by omega) (by decide) rfl
private def w133 : List ℕ := [0, 0, 0, 120, 0, 120, 0, 0, 0, 0, 0, 0, 126, 0, 118, 0, 0, 118, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 116, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 116, 126, 0]
private lemma ch133 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13303 ≤ p → p < 13403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13303 w133 (by omega) (by decide) rfl
private def w134 : List ℕ := [0, 0, 0, 0, 132, 0, 0, 120, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 116, 0, 0, 118, 0, 0, 118, 0, 0, 124, 0, 0, 0, 126, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 124, 0]
private lemma ch134 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13403 ≤ p → p < 13503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13403 w134 (by omega) (by decide) rfl
private def w135 : List ℕ := [0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 0, 120, 0, 0, 156, 0, 0]
private lemma ch135 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13503 ≤ p → p < 13603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13503 w135 (by omega) (by decide) rfl
private def w136 : List ℕ := [0, 0, 0, 0, 0, 118, 0, 0, 134, 0, 0, 0, 120, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 124, 120, 0, 0, 117, 0, 118, 138, 0, 118, 0, 0]
private lemma ch136 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13603 ≤ p → p < 13703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13603 w136 (by omega) (by decide) rfl
private def w137 : List ℕ := [0, 0, 0, 120, 138, 0, 0, 0, 0, 122, 120, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118, 0, 0, 118, 120, 0, 124, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 126, 0, 0, 0, 0, 120, 0]
private lemma ch137 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13703 ≤ p → p < 13803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13703 w137 (by omega) (by decide) rfl
private def w138 : List ℕ := [0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 120, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 126, 0, 118, 120, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 118]
private lemma ch138 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13803 ≤ p → p < 13903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13803 w138 (by omega) (by decide) rfl
private def w139 : List ℕ := [126, 0, 118, 0, 0, 118, 0, 0, 0, 118, 0, 0, 0, 0, 122, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122, 120, 0]
private lemma ch139 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 13903 ≤ p → p < 14003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 13903 w139 (by omega) (by decide) rfl
private def w140 : List ℕ := [0, 0, 0, 124, 120, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 122, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 130, 120, 0, 120, 0, 0, 0, 0, 0, 0, 0]
private lemma ch140 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14003 ≤ p → p < 14103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14003 w140 (by omega) (by decide) rfl
private def w141 : List ℕ := [0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 120, 0, 124, 0, 0, 119, 0, 0, 0, 0, 0, 0, 120, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0]
private lemma ch141 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14103 ≤ p → p < 14203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14103 w141 (by omega) (by decide) rfl
private def w142 : List ℕ := [0, 0, 120, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 120, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0]
private lemma ch142 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14203 ≤ p → p < 14303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14203 w142 (by omega) (by decide) rfl
private def w143 : List ℕ := [120, 0, 0, 0, 0, 0, 0, 0, 0, 120, 126, 0, 120, 0, 0, 0, 0, 0, 0, 120, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 120, 120, 0, 0, 0, 0, 0, 132]
private lemma ch143 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14303 ≤ p → p < 14403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14303 w143 (by omega) (by decide) rfl
private def w144 : List ℕ := [0, 0, 138, 0, 128, 0, 0, 0, 144, 0, 122, 0, 0, 0, 150, 0, 0, 126, 0, 0, 0, 0, 124, 126, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 0]
private lemma ch144 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14403 ≤ p → p < 14503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14403 w144 (by omega) (by decide) rfl
private def w145 : List ℕ := [126, 0, 0, 0, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 0, 144, 0, 122, 0, 0, 130, 0, 0, 124, 138, 0, 0, 126, 0, 128, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122, 126, 0, 0, 0, 0]
private lemma ch145 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14503 ≤ p → p < 14603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14503 w145 (by omega) (by decide) rfl
private def w146 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 122, 0, 0, 122, 174, 0, 122, 0, 0, 121, 0, 0, 0, 0, 0, 0, 126, 0, 122, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 124, 0]
private lemma ch146 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14603 ≤ p → p < 14703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14603 w146 (by omega) (by decide) rfl
private def w147 : List ℕ := [0, 0, 0, 0, 0, 126, 0, 122, 0, 0, 124, 0, 0, 0, 132, 0, 0, 132, 0, 132, 0, 0, 122, 0, 0, 122, 0, 0, 124, 0, 0, 0, 126, 0, 122, 0, 0, 0, 126, 0, 122, 0, 0, 0, 0, 0, 0, 144, 0, 0]
private lemma ch147 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14703 ≤ p → p < 14803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14703 w147 (by omega) (by decide) rfl
private def w148 : List ℕ := [0, 0, 0, 0, 0, 122, 0, 0, 0, 162, 0, 0, 126, 0, 122, 0, 0, 0, 0, 0, 122, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 122, 144, 0, 0, 0, 0, 122, 0, 0, 0, 138, 0, 128, 0, 0, 124, 0, 0]
private lemma ch148 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14803 ≤ p → p < 14903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14803 w148 (by omega) (by decide) rfl
private def w149 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 126, 0, 0, 0, 0, 126, 0, 0, 0, 126, 0, 128, 0, 0, 124, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch149 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 14903 ≤ p → p < 15003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 14903 w149 (by omega) (by decide) rfl
private def w150 : List ℕ := [0, 0, 0, 0, 0, 126, 0, 124, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 168, 0, 0, 0, 0, 0, 132, 0, 128, 0, 0, 124, 0, 0, 0, 132, 0, 0, 0, 0, 128]
private lemma ch150 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15003 ≤ p → p < 15103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15003 w150 (by omega) (by decide) rfl
private def w151 : List ℕ := [0, 0, 124, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 132, 0, 0, 124, 174, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 132, 0, 0, 126, 0, 0, 126, 0]
private lemma ch151 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15103 ≤ p → p < 15203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15103 w151 (by omega) (by decide) rfl
private def w152 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 124, 0, 0, 126, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 124, 0, 0, 124, 132, 0, 0, 126, 0, 0, 0, 0, 124, 126, 0, 0, 0, 0, 126, 0]
private lemma ch152 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15203 ≤ p → p < 15303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15203 w152 (by omega) (by decide) rfl
private def w153 : List ℕ := [0, 0, 126, 0, 0, 126, 0, 0, 126, 0, 0, 0, 0, 124, 168, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 124, 132, 0, 0, 0, 0, 0, 124, 0, 126, 0, 0, 140, 0, 0, 0, 150, 0, 0, 0, 0, 128]
private lemma ch153 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15303 ≤ p → p < 15403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15303 w153 (by omega) (by decide) rfl
private def w154 : List ℕ := [0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 144, 0, 126, 0, 0, 0, 132, 0, 0, 0, 0, 130, 0, 0, 126, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 126, 0, 0]
private lemma ch154 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15403 ≤ p → p < 15503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15403 w154 (by omega) (by decide) rfl
private def w155 : List ℕ := [0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 132, 0, 0, 0, 126, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 130, 126, 0, 0, 0, 0, 0, 0, 0, 0, 132]
private lemma ch155 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15503 ≤ p → p < 15603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15503 w155 (by omega) (by decide) rfl
private def w156 : List ℕ := [0, 0, 126, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 128, 126, 0, 126, 126, 0, 0, 0, 0, 0, 210, 0, 0, 150, 0, 130, 0, 0, 0, 126, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch156 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15603 ≤ p → p < 15703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15603 w156 (by omega) (by decide) rfl
private def w157 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 128, 144, 0, 126, 126, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 132, 0, 0, 126, 0, 0, 126, 0, 0, 0, 0, 0, 0, 126, 0, 128, 0, 0, 126, 0, 0]
private lemma ch157 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15703 ≤ p → p < 15803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15703 w157 (by omega) (by decide) rfl
private def w158 : List ℕ := [126, 0, 0, 126, 0, 0, 0, 126, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 128, 0, 0, 130, 156, 0, 0, 0, 0, 0, 132]
private lemma ch158 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15803 ≤ p → p < 15903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15803 w158 (by omega) (by decide) rfl
private def w159 : List ℕ := [0, 0, 138, 0, 0, 132, 0, 0, 144, 0, 128, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130, 0, 0, 0, 0, 0, 130, 132, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 128]
private lemma ch159 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 15903 ≤ p → p < 16003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 15903 w159 (by omega) (by decide) rfl
private def w160 : List ℕ := [0, 0, 134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 130, 132, 0, 128, 174, 0, 128, 0, 0, 0, 0, 0, 0, 138, 0, 128, 0, 0, 132, 0, 0]
private lemma ch160 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16003 ≤ p → p < 16103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16003 w160 (by omega) (by decide) rfl
private def w161 : List ℕ := [128, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 127, 0, 0, 0, 0, 0, 130, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 128, 144, 0, 128, 0, 0, 0, 0]
private lemma ch161 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16103 ≤ p → p < 16203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16103 w161 (by omega) (by decide) rfl
private def w162 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 130, 0, 0, 136, 132, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 128, 0, 0, 0, 0, 0, 0, 138, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]
private lemma ch162 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16203 ≤ p → p < 16303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16203 w162 (by omega) (by decide) rfl
private def w163 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 134, 0, 0, 0, 0, 0, 0, 132, 0, 0, 144, 0, 0, 0, 0, 134, 0, 0, 0, 0, 0, 128, 132, 0, 0, 150, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch163 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16303 ≤ p → p < 16403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16303 w163 (by omega) (by decide) rfl
private def w164 : List ℕ := [0, 0, 0, 0, 132, 0, 0, 156, 0, 130, 0, 0, 132, 0, 0, 130, 0, 0, 0, 0, 0, 0, 132, 0, 130, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 130, 0, 0, 132, 0, 0, 136, 0, 0, 0, 0]
private lemma ch164 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16403 ≤ p → p < 16503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16403 w164 (by omega) (by decide) rfl
private def w165 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 134, 0, 0, 0, 0, 0, 0, 0, 0, 130, 0, 0, 130, 0, 0, 0, 132, 0, 0, 132, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch165 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16503 ≤ p → p < 16603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16503 w165 (by omega) (by decide) rfl
private def w166 : List ℕ := [132, 0, 130, 0, 0, 0, 0, 0, 130, 0, 0, 0, 0, 0, 130, 138, 0, 0, 0, 0, 0, 0, 0, 130, 132, 0, 0, 144, 0, 130, 0, 0, 0, 0, 0, 130, 0, 0, 0, 0, 0, 0, 0, 0, 132, 138, 0, 0, 150, 0]
private lemma ch166 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16603 ≤ p → p < 16703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16603 w166 (by omega) (by decide) rfl
private def w167 : List ℕ := [130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 132, 0, 0, 132, 0, 0, 0, 0, 0, 150, 0, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130, 0, 0, 0, 0, 0, 0, 0]
private lemma ch167 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16703 ≤ p → p < 16803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16703 w167 (by omega) (by decide) rfl
private def w168 : List ℕ := [0, 0, 0, 0, 130, 0, 0, 0, 0, 0, 132, 0, 0, 130, 132, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130, 0, 0, 0, 156, 0, 130, 0, 0, 130, 0, 0, 0, 0, 0, 132]
private lemma ch168 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16803 ≤ p → p < 16903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16803 w168 (by omega) (by decide) rfl
private def w169 : List ℕ := [132, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 150, 0, 138, 0, 0, 132, 0, 0, 134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 134, 132, 0, 0, 156, 0, 0, 132, 0, 0, 0, 0]
private lemma ch169 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 16903 ≤ p → p < 17003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 16903 w169 (by omega) (by decide) rfl
private def w170 : List ℕ := [0, 0, 0, 0, 168, 0, 0, 0, 0, 140, 0, 0, 132, 150, 0, 138, 0, 0, 0, 132, 0, 0, 138, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 134, 0]
private lemma ch170 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17003 ≤ p → p < 17103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17003 w170 (by omega) (by decide) rfl
private def w171 : List ℕ := [0, 0, 132, 0, 0, 0, 0, 132, 0, 0, 136, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 136, 132, 0, 0, 0, 0, 0]
private lemma ch171 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17103 ≤ p → p < 17203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17103 w171 (by omega) (by decide) rfl
private def w172 : List ℕ := [144, 0, 136, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 132, 0, 0, 180, 0]
private lemma ch172 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17203 ≤ p → p < 17303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17203 w172 (by omega) (by decide) rfl
private def w173 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 132, 0, 132, 0, 0, 132, 0, 0, 136, 0, 0, 0, 132, 0, 0, 0, 0, 132, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0, 0, 132, 0, 132, 144, 0, 132, 0, 0, 0, 132]
private lemma ch173 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17303 ≤ p → p < 17403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17303 w173 (by omega) (by decide) rfl
private def w174 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 132, 132, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 138, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 140, 0, 0, 134, 0, 0, 136, 0, 0, 134, 138, 0, 0, 150, 0, 0]
private lemma ch174 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17403 ≤ p → p < 17503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17403 w174 (by omega) (by decide) rfl
private def w175 : List ℕ := [0, 0, 0, 156, 0, 0, 0, 0, 136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 204, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 134, 0, 0, 170, 150, 0, 0, 0, 0, 0, 0, 0, 134, 144, 0]
private lemma ch175 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17503 ≤ p → p < 17603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17503 w175 (by omega) (by decide) rfl
private def w176 : List ℕ := [0, 0, 0, 134, 0, 0, 0, 0, 0, 0, 150, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 180, 0, 0, 0, 0, 136, 0, 0, 0, 0, 0, 158, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch176 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17603 ≤ p → p < 17703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17603 w176 (by omega) (by decide) rfl
private def w177 : List ℕ := [0, 0, 150, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 134, 0, 0, 0, 138, 0, 0, 0, 0, 138, 150, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134, 0, 0, 134, 168, 0, 0, 0, 0, 0]
private lemma ch177 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17703 ≤ p → p < 17803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17703 w177 (by omega) (by decide) rfl
private def w178 : List ℕ := [0, 0, 134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 136, 144, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0]
private lemma ch178 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17803 ≤ p → p < 17903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17803 w178 (by omega) (by decide) rfl
private def w179 : List ℕ := [134, 0, 0, 134, 168, 0, 0, 0, 0, 138, 168, 0, 0, 174, 0, 0, 0, 0, 134, 0, 0, 0, 0, 0, 0, 0, 0, 138, 144, 0, 0, 0, 0, 0, 162, 0, 0, 150, 0, 138, 0, 0, 136, 180, 0, 0, 0, 0, 0, 0]
private lemma ch179 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 17903 ≤ p → p < 18003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 17903 w179 (by omega) (by decide) rfl
private def w180 : List ℕ := [0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 144, 0, 136, 144, 0, 0, 0, 0, 144, 138, 0, 0, 0, 0, 0, 0, 0, 136, 0, 0, 0, 0, 0, 140, 0, 0, 0, 138, 0, 0]
private lemma ch180 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18003 ≤ p → p < 18103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18003 w180 (by omega) (by decide) rfl
private def w181 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 140, 162, 0, 0, 144, 0, 152, 138, 0, 0, 0, 0, 136, 0, 0, 136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 138, 0, 0, 0, 204, 0]
private lemma ch181 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18103 ≤ p → p < 18203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18103 w181 (by omega) (by decide) rfl
private def w182 : List ℕ := [0, 0, 0, 0, 150, 0, 0, 138, 0, 0, 135, 0, 0, 150, 0, 136, 0, 0, 0, 0, 0, 0, 0, 0, 142, 210, 0, 136, 0, 0, 0, 0, 0, 136, 0, 0, 0, 0, 0, 0, 0, 0, 138, 144, 0, 0, 0, 0, 0, 138]
private lemma ch182 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18203 ≤ p → p < 18303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18203 w182 (by omega) (by decide) rfl
private def w183 : List ℕ := [0, 0, 156, 0, 138, 144, 0, 0, 0, 0, 0, 0, 0, 136, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 138, 0, 138, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 138]
private lemma ch183 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18303 ≤ p → p < 18403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18303 w183 (by omega) (by decide) rfl
private def w184 : List ℕ := [0, 0, 0, 0, 0, 136, 0, 0, 0, 0, 0, 0, 138, 0, 0, 156, 0, 0, 144, 0, 136, 0, 0, 0, 138, 0, 0, 138, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 136, 0, 0, 0, 0]
private lemma ch184 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18403 ≤ p → p < 18503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18403 w184 (by omega) (by decide) rfl
private def w185 : List ℕ := [138, 0, 0, 0, 0, 0, 0, 162, 0, 138, 138, 0, 0, 0, 0, 0, 0, 0, 140, 138, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 138, 0, 0, 142, 0, 0, 0, 0]
private lemma ch185 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18503 ≤ p → p < 18603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18503 w185 (by omega) (by decide) rfl
private def w186 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 138, 0, 0, 0, 150, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 148]
private lemma ch186 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18603 ≤ p → p < 18703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18603 w186 (by omega) (by decide) rfl
private def w187 : List ℕ := [0, 0, 0, 0, 0, 138, 0, 0, 140, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 140, 0, 0, 144, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 0, 138, 0, 0, 138, 0, 142, 0, 0]
private lemma ch187 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18703 ≤ p → p < 18803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18703 w187 (by omega) (by decide) rfl
private def w188 : List ℕ := [138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 0]
private lemma ch188 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18803 ≤ p → p < 18903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18803 w188 (by omega) (by decide) rfl
private def w189 : List ℕ := [0, 0, 0, 0, 158, 138, 0, 138, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 138, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138]
private lemma ch189 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 18903 ≤ p → p < 19003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 18903 w189 (by omega) (by decide) rfl
private def w190 : List ℕ := [0, 0, 0, 150, 0, 138, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 138, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 142, 0, 0, 140, 192, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0]
private lemma ch190 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19003 ≤ p → p < 19103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19003 w190 (by omega) (by decide) rfl
private def w191 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0, 140, 150, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 146, 0, 0, 0, 0, 0, 0, 0, 0, 140, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch191 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19103 ≤ p → p < 19203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19103 w191 (by omega) (by decide) rfl
private def w192 : List ℕ := [0, 0, 174, 0, 140, 144, 0, 0, 174, 0, 0, 0, 0, 0, 162, 0, 0, 144, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 154, 0, 0, 0, 162, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 0, 0, 0, 142]
private lemma ch192 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19203 ≤ p → p < 19303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19203 w192 (by omega) (by decide) rfl
private def w193 : List ℕ := [0, 0, 0, 144, 0, 0, 0, 0, 139, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 0, 0, 150, 150, 0, 0, 162, 0, 142, 0, 0, 0, 0, 0]
private lemma ch193 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19303 ≤ p → p < 19403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19303 w193 (by omega) (by decide) rfl
private def w194 : List ℕ := [140, 0, 0, 0, 0, 0, 0, 144, 0, 140, 174, 0, 140, 144, 0, 140, 0, 0, 0, 162, 0, 0, 144, 0, 0, 0, 0, 144, 0, 0, 140, 0, 0, 140, 168, 0, 0, 144, 0, 0, 162, 0, 0, 150, 0, 0, 0, 0, 0, 150]
private lemma ch194 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19403 ≤ p → p < 19503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19403 w194 (by omega) (by decide) rfl
private def w195 : List ℕ := [0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 140, 144, 0, 0, 0, 0, 140, 0, 0, 140, 0, 0, 0, 0, 0, 140, 0, 0, 140, 0, 0, 140, 0, 0, 0, 0, 0, 0, 140, 0, 0]
private lemma ch195 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19503 ≤ p → p < 19603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19503 w195 (by omega) (by decide) rfl
private def w196 : List ℕ := [150, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 144, 0, 0, 0, 0, 142, 150, 0]
private lemma ch196 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19603 ≤ p → p < 19703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19603 w196 (by omega) (by decide) rfl
private def w197 : List ℕ := [0, 0, 0, 146, 0, 0, 0, 144, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 148, 144, 0, 0, 144, 0, 142, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 146, 0, 0, 0, 150]
private lemma ch197 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19703 ≤ p → p < 19803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19703 w197 (by omega) (by decide) rfl
private def w198 : List ℕ := [0, 0, 0, 0, 0, 150, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 148, 150, 0, 0, 0, 0, 142, 0, 0, 0, 168, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146, 150, 0, 0, 0, 0, 0]
private lemma ch198 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19803 ≤ p → p < 19903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19803 w198 (by omega) (by decide) rfl
private def w199 : List ℕ := [0, 0, 0, 0, 0, 142, 0, 0, 154, 0, 0, 0, 144, 0, 0, 0, 0, 142, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 150, 144, 0, 0, 0, 0, 142, 0, 0, 144, 0, 0, 0, 0, 0, 142, 144, 0, 142, 0, 0]
private lemma ch199 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 19903 ≤ p → p < 20003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 19903 w199 (by omega) (by decide) rfl
private def w200 : List ℕ := [0, 0, 0, 0, 228, 0, 0, 0, 0, 152, 150, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 142, 0, 0, 0, 0, 0, 142, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 150]
private lemma ch200 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20003 ≤ p → p < 20103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20003 w200 (by omega) (by decide) rfl
private def w201 : List ℕ := [0, 0, 150, 0, 0, 162, 0, 142, 0, 0, 142, 0, 0, 144, 0, 0, 0, 0, 0, 0, 144, 0, 142, 144, 0, 0, 0, 0, 0, 142, 0, 0, 0, 0, 0, 144, 0, 152, 0, 0, 148, 0, 0, 0, 0, 0, 0, 0, 0, 152]
private lemma ch201 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20103 ≤ p → p < 20203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20103 w201 (by omega) (by decide) rfl
private def w202 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 146, 0, 0, 0, 0, 0, 150, 144, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 150, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 144, 0, 0]
private lemma ch202 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20203 ≤ p → p < 20303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20203 w202 (by omega) (by decide) rfl
private def w203 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 144, 0, 0, 146, 0, 0, 0, 162, 0, 0, 144, 0, 0, 144, 0, 144, 150, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 148, 0, 0, 144, 0]
private lemma ch203 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20303 ≤ p → p < 20403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20303 w203 (by omega) (by decide) rfl
private def w204 : List ℕ := [0, 0, 156, 0, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 152, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146, 144, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch204 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20403 ≤ p → p < 20503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20403 w204 (by omega) (by decide) rfl
private def w205 : List ℕ := [0, 0, 144, 144, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 144, 0, 0, 150, 150, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 144, 0]
private lemma ch205 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20503 ≤ p → p < 20603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20503 w205 (by omega) (by decide) rfl
private def w206 : List ℕ := [0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 144, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0, 0, 148, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0]
private lemma ch206 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20603 ≤ p → p < 20703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20603 w206 (by omega) (by decide) rfl
private def w207 : List ℕ := [0, 0, 144, 0, 0, 0, 0, 144, 144, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 156, 0, 146, 264, 0, 146, 0, 0, 146, 0, 0, 0, 0, 0, 152, 162, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 0]
private lemma ch207 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20703 ≤ p → p < 20803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20703 w207 (by omega) (by decide) rfl
private def w208 : List ℕ := [0, 0, 146, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 146, 0, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 146, 150, 0]
private lemma ch208 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20803 ≤ p → p < 20903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20803 w208 (by omega) (by decide) rfl
private def w209 : List ℕ := [150, 0, 0, 0, 0, 0, 0, 0, 0, 148, 0, 0, 0, 150, 0, 0, 0, 0, 154, 0, 0, 0, 150, 0, 0, 0, 0, 0, 234, 0, 146, 0, 0, 0, 0, 0, 0, 0, 0, 168, 162, 0, 0, 0, 0, 0, 0, 0, 0, 150]
private lemma ch209 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 20903 ≤ p → p < 21003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 20903 w209 (by omega) (by decide) rfl
private def w210 : List ℕ := [0, 0, 0, 0, 150, 150, 0, 148, 150, 0, 145, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146, 150, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146, 0, 0, 0, 0, 0, 150]
private lemma ch210 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21003 ≤ p → p < 21103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21003 w210 (by omega) (by decide) rfl
private def w211 : List ℕ := [0, 0, 148, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 146, 0, 0, 146, 0, 0, 0, 162, 0, 0, 162, 0, 0, 156, 0, 0, 0, 0, 146, 0, 0, 0, 180, 0, 152, 150, 0, 0, 0, 0]
private lemma ch211 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21103 ≤ p → p < 21203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21103 w211 (by omega) (by decide) rfl
private def w212 : List ℕ := [0, 0, 0, 0, 150, 0, 0, 0, 0, 148, 0, 0, 146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 146, 0, 0, 0, 150, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch212 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21203 ≤ p → p < 21303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21203 w212 (by omega) (by decide) rfl
private def w213 : List ℕ := [0, 0, 0, 0, 0, 146, 0, 148, 150, 0, 154, 0, 0, 0, 0, 0, 0, 0, 0, 148, 0, 0, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 156, 0, 148, 0, 0, 0, 150, 0, 0, 150, 0, 148]
private lemma ch213 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21303 ≤ p → p < 21403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21303 w213 (by omega) (by decide) rfl
private def w214 : List ℕ := [0, 0, 150, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 150, 0, 0, 150, 0, 150, 156, 0, 0, 156, 0]
private lemma ch214 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21403 ≤ p → p < 21503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21403 w214 (by omega) (by decide) rfl
private def w215 : List ℕ := [148, 0, 0, 0, 0, 0, 0, 150, 0, 148, 150, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 148, 150, 0, 150, 0, 0, 156, 0, 0, 0, 174, 0, 0, 0, 0, 148, 150, 0, 0, 0, 0, 160, 162]
private lemma ch215 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21503 ≤ p → p < 21603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21503 w215 (by omega) (by decide) rfl
private def w216 : List ℕ := [0, 0, 0, 0, 148, 150, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 148, 156, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 172]
private lemma ch216 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21603 ≤ p → p < 21703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21603 w216 (by omega) (by decide) rfl
private def w217 : List ℕ := [0, 0, 0, 0, 0, 148, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 148, 150, 0, 0, 0, 0, 0, 162, 0, 0, 150, 0, 0, 0, 0, 148, 0, 0, 148, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 150, 0]
private lemma ch217 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21703 ≤ p → p < 21803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21703 w217 (by omega) (by decide) rfl
private def w218 : List ℕ := [148, 0, 0, 0, 0, 0, 0, 150, 0, 148, 0, 0, 0, 0, 0, 0, 0, 0, 150, 150, 0, 0, 0, 0, 148, 0, 0, 0, 150, 0, 148, 0, 0, 0, 162, 0, 0, 0, 0, 148, 0, 0, 0, 0, 0, 148, 0, 0, 0, 0]
private lemma ch218 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21803 ≤ p → p < 21903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21803 w218 (by omega) (by decide) rfl
private def w219 : List ℕ := [0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 150, 0, 0, 150, 0, 0]
private lemma ch219 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 21903 ≤ p → p < 22003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 21903 w219 (by omega) (by decide) rfl
private def w220 : List ℕ := [156, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 156, 0, 170, 0, 0, 150, 150, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 156, 0, 150, 0, 0, 152, 0, 0, 150, 0, 0, 0, 0, 0, 150, 156, 0, 0, 0, 0]
private lemma ch220 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22003 ≤ p → p < 22103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22003 w220 (by omega) (by decide) rfl
private def w221 : List ℕ := [0, 0, 0, 154, 150, 0, 0, 0, 0, 0, 156, 0, 0, 156, 0, 150, 0, 0, 0, 0, 0, 0, 150, 0, 0, 150, 0, 152, 174, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 150, 0, 0, 0, 0]
private lemma ch221 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22103 ≤ p → p < 22203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22103 w221 (by omega) (by decide) rfl
private def w222 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 150, 150, 0, 150, 210, 0, 152, 0, 0, 0, 222, 0, 0, 0, 0, 0]
private lemma ch222 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22203 ≤ p → p < 22303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22203 w222 (by omega) (by decide) rfl
private def w223 : List ℕ := [150, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 162, 150, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 150, 0, 0, 150, 0, 0]
private lemma ch223 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22303 ≤ p → p < 22403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22303 w223 (by omega) (by decide) rfl
private def w224 : List ℕ := [0, 0, 0, 154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, 0, 150, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 150, 150, 0, 0, 0, 0, 0, 0, 0, 0, 198]
private lemma ch224 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22403 ≤ p → p < 22503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22403 w224 (by omega) (by decide) rfl
private def w225 : List ℕ := [0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 152, 162, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 158, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch225 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22503 ≤ p → p < 22603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22503 w225 (by omega) (by decide) rfl
private def w226 : List ℕ := [0, 0, 0, 0, 0, 152, 0, 0, 154, 162, 0, 0, 0, 0, 0, 0, 0, 152, 156, 0, 152, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 158, 0, 0, 154, 156, 0]
private lemma ch226 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22603 ≤ p → p < 22703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22603 w226 (by omega) (by decide) rfl
private def w227 : List ℕ := [0, 0, 0, 156, 0, 0, 0, 156, 0, 152, 0, 0, 156, 0, 0, 0, 0, 0, 154, 168, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 156, 0, 0, 156, 0, 152, 0, 0, 0, 0, 0, 0, 0]
private lemma ch227 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22703 ≤ p → p < 22803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22703 w227 (by omega) (by decide) rfl
private def w228 : List ℕ := [0, 0, 168, 0, 152, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 154, 180, 0, 0, 0, 0, 152, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158]
private lemma ch228 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22803 ≤ p → p < 22903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22803 w228 (by omega) (by decide) rfl
private def w229 : List ℕ := [0, 0, 152, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 154, 0, 0, 0, 0, 0, 0, 0, 0, 158, 156, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0]
private lemma ch229 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 22903 ≤ p → p < 23003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 22903 w229 (by omega) (by decide) rfl
private def w230 : List ℕ := [152, 0, 0, 0, 198, 0, 0, 156, 0, 152, 0, 0, 162, 156, 0, 0, 0, 0, 154, 162, 0, 0, 0, 0, 0, 156, 0, 152, 156, 0, 152, 0, 0, 0, 168, 0, 0, 0, 0, 152, 0, 0, 152, 0, 0, 0, 0, 0, 152, 0]
private lemma ch230 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23003 ≤ p → p < 23103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23003 w230 (by omega) (by decide) rfl
private def w231 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 0, 198, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 174, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 160, 0, 0, 0, 174, 0, 160]
private lemma ch231 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23103 ≤ p → p < 23203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23103 w231 (by omega) (by decide) rfl
private def w232 : List ℕ := [162, 0, 0, 216, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 324, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 160, 168, 0, 154, 0, 0]
private lemma ch232 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23203 ≤ p → p < 23303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23203 w232 (by omega) (by decide) rfl
private def w233 : List ℕ := [0, 0, 0, 0, 192, 0, 0, 0, 0, 168, 0, 0, 154, 0, 0, 154, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 154, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154, 0]
private lemma ch233 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23303 ≤ p → p < 23403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23303 w233 (by omega) (by decide) rfl
private def w234 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 154, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0]
private lemma ch234 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23403 ≤ p → p < 23503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23403 w234 (by omega) (by decide) rfl
private def w235 : List ℕ := [0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158, 0, 0, 154, 156, 0, 0, 0, 0, 154, 0, 0, 0, 162, 0, 160, 156, 0, 154, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 156, 0, 0, 216, 0]
private lemma ch235 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23503 ≤ p → p < 23603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23503 w235 (by omega) (by decide) rfl
private def w236 : List ℕ := [154, 0, 0, 154, 0, 0, 0, 0, 0, 0, 162, 0, 154, 204, 0, 154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154, 0, 0, 154, 288, 0, 0, 156, 0, 0, 0, 0, 154, 156, 0, 0, 0, 0, 0, 0]
private lemma ch236 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23603 ≤ p → p < 23703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23603 w236 (by omega) (by decide) rfl
private def w237 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158, 156, 0, 158, 0, 0, 160, 0, 0, 0, 168, 0, 0, 156, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 158]
private lemma ch237 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23703 ≤ p → p < 23803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23703 w237 (by omega) (by decide) rfl
private def w238 : List ℕ := [0, 0, 0, 0, 0, 156, 0, 0, 170, 0, 0, 0, 156, 0, 178, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 156, 0, 156, 0, 0, 156, 0, 0, 0, 156, 0, 0, 156, 0, 0, 180, 0]
private lemma ch238 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23803 ≤ p → p < 23903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23803 w238 (by omega) (by decide) rfl
private def w239 : List ℕ := [0, 0, 0, 174, 162, 0, 0, 156, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 162, 0, 0, 156, 0, 158, 0, 0, 0, 0, 0, 158, 0, 0, 0, 162]
private lemma ch239 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 23903 ≤ p → p < 24003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 23903 w239 (by omega) (by decide) rfl
private def w240 : List ℕ := [0, 0, 162, 0, 0, 0, 0, 0, 156, 0, 155, 0, 0, 156, 0, 0, 0, 0, 0, 0, 156, 0, 0, 210, 0, 0, 0, 0, 0, 252, 0, 0, 0, 0, 168, 0, 0, 158, 0, 0, 158, 0, 0, 0, 162, 0, 0, 156, 0, 0]
private lemma ch240 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24003 ≤ p → p < 24103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24003 w240 (by omega) (by decide) rfl
private def w241 : List ℕ := [156, 0, 156, 156, 0, 156, 0, 0, 0, 192, 0, 0, 0, 0, 0, 162, 0, 156, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 156, 162, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0]
private lemma ch241 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24103 ≤ p → p < 24203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24103 w241 (by omega) (by decide) rfl
private def w242 : List ℕ := [158, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 156, 0, 0, 0, 0, 156, 0, 0, 0, 156, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch242 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24203 ≤ p → p < 24303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24203 w242 (by omega) (by decide) rfl
private def w243 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 156, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 184, 0, 0, 0, 0, 0, 158, 162, 0, 0, 174, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0]
private lemma ch243 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24303 ≤ p → p < 24403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24303 w243 (by omega) (by decide) rfl
private def w244 : List ℕ := [0, 0, 158, 0, 0, 160, 0, 0, 160, 162, 0, 0, 0, 0, 0, 0, 0, 0, 210, 0, 158, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 158, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0]
private lemma ch244 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24403 ≤ p → p < 24503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24403 w244 (by omega) (by decide) rfl
private def w245 : List ℕ := [0, 0, 0, 160, 0, 0, 0, 180, 0, 0, 0, 0, 168, 0, 0, 158, 0, 0, 0, 0, 0, 0, 162, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 166, 0, 0, 0, 0]
private lemma ch245 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24503 ≤ p → p < 24603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24503 w245 (by omega) (by decide) rfl
private def w246 : List ℕ := [0, 0, 0, 0, 158, 0, 0, 0, 0, 0, 160, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 160, 0, 0, 0, 0, 0, 158, 0, 0, 162, 0, 0, 158, 0, 0, 0, 162, 0, 0, 168, 0, 0]
private lemma ch246 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24603 ≤ p → p < 24703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24603 w246 (by omega) (by decide) rfl
private def w247 : List ℕ := [0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 162, 0, 158, 0, 0, 0, 0, 0, 0, 198, 0, 0, 0, 0, 0, 162, 0, 0, 174, 0]
private lemma ch247 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24703 ≤ p → p < 24803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24703 w247 (by omega) (by decide) rfl
private def w248 : List ℕ := [0, 0, 0, 164, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 186, 0, 158, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0]
private lemma ch248 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24803 ≤ p → p < 24903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24803 w248 (by omega) (by decide) rfl
private def w249 : List ℕ := [0, 0, 186, 0, 0, 0, 0, 158, 180, 0, 158, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 158, 0, 0, 0, 0, 0, 0, 162, 0, 168, 0, 0, 166, 174, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0]
private lemma ch249 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 24903 ≤ p → p < 25003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 24903 w249 (by omega) (by decide) rfl
private def w250 : List ℕ := [0, 0, 0, 0, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 160, 168, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 160, 0, 0]
private lemma ch250 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25003 ≤ p → p < 25103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25003 w250 (by omega) (by decide) rfl
private def w251 : List ℕ := [0, 0, 0, 0, 252, 0, 0, 180, 0, 160, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 162, 0, 0, 0, 0, 164, 0, 0, 160, 180, 0, 0, 0, 0, 0, 162, 0, 0, 174, 0, 0, 0, 0, 0, 0]
private lemma ch251 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25103 ≤ p → p < 25203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25103 w251 (by omega) (by decide) rfl
private def w252 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 164, 0, 0, 0, 174, 0, 0, 192, 0, 160, 0, 0, 160, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 172]
private lemma ch252 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25203 ≤ p → p < 25303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25203 w252 (by omega) (by decide) rfl
private def w253 : List ℕ := [162, 0, 160, 174, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 160, 0, 0, 160, 0, 0, 0, 162, 0, 0, 0, 0, 160, 0, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0]
private lemma ch253 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25303 ≤ p → p < 25403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25303 w253 (by omega) (by decide) rfl
private def w254 : List ℕ := [0, 0, 0, 160, 222, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 170, 0, 0, 0, 162, 0, 0, 180, 0, 162, 0, 0, 160, 0, 0, 160, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch254 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25403 ≤ p → p < 25503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25403 w254 (by omega) (by decide) rfl
private def w255 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 168, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 160, 210, 0, 160, 0, 0, 160, 0, 0, 0, 0, 0, 162]
private lemma ch255 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25503 ≤ p → p < 25603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25503 w255 (by omega) (by decide) rfl
private def w256 : List ℕ := [162, 0, 0, 180, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 168, 0, 0, 174, 0, 162, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 162, 0, 0, 162, 0, 0, 164, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0]
private lemma ch256 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25603 ≤ p → p < 25703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25603 w256 (by omega) (by decide) rfl
private def w257 : List ℕ := [162, 0, 0, 0, 0, 0, 0, 198, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 162, 0, 0, 168, 0, 0, 0, 0, 0, 174, 0, 170, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 164, 162]
private lemma ch257 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25703 ≤ p → p < 25803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25703 w257 (by omega) (by decide) rfl
private def w258 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 162, 180, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 166, 0, 0, 0, 0, 0, 0]
private lemma ch258 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25803 ≤ p → p < 25903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25803 w258 (by omega) (by decide) rfl
private def w259 : List ℕ := [174, 0, 0, 0, 0, 162, 0, 0, 161, 0, 0, 0, 0, 0, 162, 162, 0, 0, 174, 0, 164, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 166, 186, 0]
private lemma ch259 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 25903 ≤ p → p < 26003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 25903 w259 (by omega) (by decide) rfl
private def w260 : List ℕ := [162, 0, 0, 0, 0, 0, 0, 162, 0, 162, 0, 0, 0, 216, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 164, 0]
private lemma ch260 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26003 ≤ p → p < 26103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26003 w260 (by omega) (by decide) rfl
private def w261 : List ℕ := [0, 0, 162, 0, 168, 162, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 164, 0, 0, 0, 162, 0, 0, 0, 0, 162, 0, 0, 162, 0, 0, 162, 0, 0, 166, 0, 0, 0, 0, 0, 0]
private lemma ch261 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26103 ≤ p → p < 26203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26103 w261 (by omega) (by decide) rfl
private def w262 : List ℕ := [162, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 0, 162, 0, 0, 0, 0, 162, 0, 0, 0, 0, 0, 164, 168, 0, 0, 0, 0, 172, 174, 0, 166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 164, 0, 0]
private lemma ch262 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26203 ≤ p → p < 26303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26203 w262 (by omega) (by decide) rfl
private def w263 : List ℕ := [0, 0, 0, 164, 0, 0, 0, 168, 0, 170, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 168, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 164, 0, 0, 174, 0]
private lemma ch263 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26303 ≤ p → p < 26403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26303 w263 (by omega) (by decide) rfl
private def w264 : List ℕ := [0, 0, 192, 0, 0, 0, 0, 164, 0, 0, 168, 0, 0, 0, 192, 0, 0, 168, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 170, 0, 0, 0, 174, 0, 168]
private lemma ch264 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26403 ≤ p → p < 26503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26403 w264 (by omega) (by decide) rfl
private def w265 : List ℕ := [0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 168, 0, 0, 0, 0, 0, 166, 0, 0, 0, 0, 0, 0, 0, 0, 170, 0, 0, 168, 0, 0]
private lemma ch265 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26503 ≤ p → p < 26603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26503 w265 (by omega) (by decide) rfl
private def w266 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 164, 0, 0, 0, 168, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 168, 174, 0, 170, 0, 0, 166, 0, 0, 164, 168]
private lemma ch266 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26603 ≤ p → p < 26703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26603 w266 (by omega) (by decide) rfl
private def w267 : List ℕ := [0, 0, 0, 0, 178, 168, 0, 164, 0, 0, 164, 0, 0, 164, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 164, 0, 0, 0, 0, 0, 0, 0, 0, 168]
private lemma ch267 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26703 ≤ p → p < 26803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26703 w267 (by omega) (by decide) rfl
private def w268 : List ℕ := [0, 0, 0, 0, 0, 164, 0, 0, 0, 228, 0, 0, 0, 0, 0, 204, 0, 0, 186, 0, 0, 0, 0, 164, 0, 0, 0, 0, 0, 170, 168, 0, 0, 0, 0, 0, 0, 0, 164, 180, 0, 0, 0, 0, 164, 164, 0, 0, 0, 0]
private lemma ch268 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26803 ≤ p → p < 26903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26803 w268 (by omega) (by decide) rfl
private def w269 : List ℕ := [166, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 170, 174, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 178, 0, 0, 166, 0, 0, 166, 0, 0, 0, 0]
private lemma ch269 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 26903 ≤ p → p < 27003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 26903 w269 (by omega) (by decide) rfl
private def w270 : List ℕ := [0, 0, 0, 0, 168, 0, 0, 174, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 174, 168, 0, 0, 174, 0, 0, 168, 0, 166, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0]
private lemma ch270 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27003 ≤ p → p < 27103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27003 w270 (by omega) (by decide) rfl
private def w271 : List ℕ := [180, 0, 166, 174, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 172, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170, 0, 0, 0, 0, 0, 168, 0, 0, 166, 0, 0]
private lemma ch271 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27103 ≤ p → p < 27203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27103 w271 (by omega) (by decide) rfl
private def w272 : List ℕ := [0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 166, 168, 0, 0, 0, 0, 0, 168, 0, 0, 240, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 170, 168, 0, 0, 0, 0, 0, 0, 0, 166, 0]
private lemma ch272 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27203 ≤ p → p < 27303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27203 w272 (by omega) (by decide) rfl
private def w273 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 166, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0]
private lemma ch273 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27303 ≤ p → p < 27403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27303 w273 (by omega) (by decide) rfl
private def w274 : List ℕ := [0, 0, 166, 186, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 172, 0, 0, 168, 0, 0, 0, 0, 0, 166, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 168, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0]
private lemma ch274 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27403 ≤ p → p < 27503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27403 w274 (by omega) (by decide) rfl
private def w275 : List ℕ := [0, 0, 0, 166, 0, 0, 0, 0, 0, 0, 0, 0, 166, 180, 0, 0, 0, 0, 166, 168, 0, 0, 0, 0, 166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch275 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27503 ≤ p → p < 27603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27503 w275 (by omega) (by decide) rfl
private def w276 : List ℕ := [0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 210, 0, 0, 0, 0, 0, 0, 0, 186, 192, 0, 0, 174, 0, 168]
private lemma ch276 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27603 ≤ p → p < 27703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27603 w276 (by omega) (by decide) rfl
private def w277 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 168, 186, 0, 180, 0, 0, 170, 180, 0, 0, 0, 0, 0, 168, 0, 168, 0, 0, 172, 0, 0, 180, 0, 0, 0, 0, 0, 168, 168, 0, 0, 174, 0]
private lemma ch277 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27703 ≤ p → p < 27803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27703 w277 (by omega) (by decide) rfl
private def w278 : List ℕ := [168, 0, 0, 170, 0, 0, 0, 174, 0, 0, 168, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 210, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 168, 0, 0, 0, 192]
private lemma ch278 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27803 ≤ p → p < 27903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27803 w278 (by omega) (by decide) rfl
private def w279 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 168, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 168, 0, 168, 0, 0, 168, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 168, 0, 168]
private lemma ch279 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 27903 ≤ p → p < 28003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 27903 w279 (by omega) (by decide) rfl
private def w280 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 170, 0, 0, 0, 168, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 168, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 192, 0, 0, 168, 0, 0, 0, 0, 168, 210, 0]
private lemma ch280 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28003 ≤ p → p < 28103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28003 w280 (by omega) (by decide) rfl
private def w281 : List ℕ := [0, 0, 0, 206, 168, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0, 0, 168, 168, 0, 0, 0, 0, 0, 0, 0, 0, 168]
private lemma ch281 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28103 ≤ p → p < 28203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28103 w281 (by omega) (by decide) rfl
private def w282 : List ℕ := [0, 0, 0, 0, 168, 0, 0, 0, 168, 0, 0, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 172, 174, 0, 170, 0, 0, 174, 0, 0, 0, 174, 0, 0]
private lemma ch282 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28203 ≤ p → p < 28303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28203 w282 (by omega) (by decide) rfl
private def w283 : List ℕ := [0, 0, 170, 180, 0, 0, 0, 0, 176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 180, 0, 0, 0, 0]
private lemma ch283 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28303 ≤ p → p < 28403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28303 w283 (by omega) (by decide) rfl
private def w284 : List ℕ := [172, 0, 0, 170, 180, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 170, 0, 0, 170, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 178, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 172, 0, 0, 170, 0]
private lemma ch284 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28403 ≤ p → p < 28503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28403 w284 (by omega) (by decide) rfl
private def w285 : List ℕ := [0, 0, 0, 0, 0, 198, 0, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 170, 0, 0, 170, 180, 0, 0, 0, 0, 169, 0, 0, 0, 0, 0, 172, 192, 0, 0, 174, 0, 0, 0, 0, 0, 192, 0, 0, 180, 0, 0]
private lemma ch285 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28503 ≤ p → p < 28603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28503 w285 (by omega) (by decide) rfl
private def w286 : List ℕ := [180, 0, 170, 0, 0, 0, 0, 0, 170, 180, 0, 0, 192, 0, 170, 0, 0, 0, 0, 0, 170, 0, 0, 170, 0, 0, 0, 174, 0, 170, 174, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 210, 0, 0, 0, 0, 172, 0, 0]
private lemma ch286 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28603 ≤ p → p < 28703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28603 w286 (by omega) (by decide) rfl
private def w287 : List ℕ := [170, 0, 0, 0, 258, 0, 0, 0, 0, 0, 174, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170, 174, 0, 0, 234, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 170, 0, 0, 0, 0]
private lemma ch287 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28703 ≤ p → p < 28803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28703 w287 (by omega) (by decide) rfl
private def w288 : List ℕ := [0, 0, 180, 0, 0, 186, 0, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 170, 0, 0, 0, 174, 0, 170, 0, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 172]
private lemma ch288 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28803 ≤ p → p < 28903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28803 w288 (by omega) (by decide) rfl
private def w289 : List ℕ := [0, 0, 0, 174, 0, 0, 0, 0, 0, 228, 0, 0, 186, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 198, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch289 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 28903 ≤ p → p < 29003 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 28903 w289 (by omega) (by decide) rfl
private def w290 : List ℕ := [0, 0, 0, 180, 0, 0, 0, 174, 0, 172, 186, 0, 172, 0, 0, 182, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 172, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180]
private lemma ch290 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29003 ≤ p → p < 29103 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29003 w290 (by omega) (by decide) rfl
private def w291 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 172, 0, 0, 176, 210, 0, 0, 192, 0, 0, 0, 0, 174, 0, 0, 172, 0, 0, 0, 0, 0, 0, 174, 0, 0, 174, 0, 0, 174, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 172]
private lemma ch291 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29103 ≤ p → p < 29203 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29103 w291 (by omega) (by decide) rfl
private def w292 : List ℕ := [0, 0, 174, 180, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 172, 0, 0, 0, 0, 0, 174, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0, 204, 0, 0, 0, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 188, 0, 0]
private lemma ch292 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29203 ≤ p → p < 29303 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29203 w292 (by omega) (by decide) rfl
private def w293 : List ℕ := [172, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 172, 0, 0, 172, 0, 0, 174, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 172, 174, 0, 0, 0, 0, 174, 180]
private lemma ch293 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29303 ≤ p → p < 29403 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29303 w293 (by omega) (by decide) rfl
private def w294 : List ℕ := [0, 0, 0, 0, 172, 0, 0, 0, 0, 0, 174, 0, 0, 180, 0, 0, 0, 174, 0, 0, 180, 0, 0, 0, 0, 172, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 172, 0, 0, 0, 0, 0, 0, 0, 0, 172]
private lemma ch294 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29403 ≤ p → p < 29503 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29403 w294 (by omega) (by decide) rfl
private def w295 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 198, 0, 172, 0, 0, 172, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 172, 240, 0, 172, 0, 0, 0, 172, 0, 0, 186, 0, 0, 0, 0, 0, 174, 0]
private lemma ch295 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29503 ≤ p → p < 29603 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29503 w295 (by omega) (by decide) rfl
private def w296 : List ℕ := [0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 174, 0, 0, 0, 228, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 174, 180, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch296 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29603 ≤ p → p < 29703 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29603 w296 (by omega) (by decide) rfl
private def w297 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 176, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 174, 0, 0, 176, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0]
private lemma ch297 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29703 ≤ p → p < 29803 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29703 w297 (by omega) (by decide) rfl
private def w298 : List ℕ := [186, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 174, 0, 174, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 186, 0, 174, 0, 0, 176, 0, 0, 174, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private lemma ch298 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29803 ≤ p → p < 29903 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29803 w298 (by omega) (by decide) rfl
private def w299 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 174, 0, 182, 0, 0, 173, 0, 0, 0, 0, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 0, 174, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 180, 0, 0, 0, 0, 0]
private lemma ch299 : ∀ p : ℕ, p.Prime → p % 2 = 1 → 29903 ≤ p → p < 30001 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q :=
  checkOddWits_sound 29903 w299 (by omega) (by decide) rfl

theorem OMA.solution : OMA.R_mse_5008052_R1.H1 := by
  intro p hp hle
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact ⟨2, 2, by norm_num, by norm_num⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    if hb_15003 : p < 15003 then
      if hb_7503 : p < 7503 then
        if hb_3703 : p < 3703 then
          if hb_1803 : p < 1803 then
            if hb_903 : p < 903 then
              if hb_403 : p < 403 then
                if hb_203 : p < 203 then
                  if hb_103 : p < 103 then
                    exact ch0 p hp hodd (by omega) (by omega)
                  else
                    exact ch1 p hp hodd (by omega) (by omega)
                else
                  if hb_303 : p < 303 then
                    exact ch2 p hp hodd (by omega) (by omega)
                  else
                    exact ch3 p hp hodd (by omega) (by omega)
              else
                if hb_603 : p < 603 then
                  if hb_503 : p < 503 then
                    exact ch4 p hp hodd (by omega) (by omega)
                  else
                    exact ch5 p hp hodd (by omega) (by omega)
                else
                  if hb_703 : p < 703 then
                    exact ch6 p hp hodd (by omega) (by omega)
                  else
                    if hb_803 : p < 803 then
                      exact ch7 p hp hodd (by omega) (by omega)
                    else
                      exact ch8 p hp hodd (by omega) (by omega)
            else
              if hb_1303 : p < 1303 then
                if hb_1103 : p < 1103 then
                  if hb_1003 : p < 1003 then
                    exact ch9 p hp hodd (by omega) (by omega)
                  else
                    exact ch10 p hp hodd (by omega) (by omega)
                else
                  if hb_1203 : p < 1203 then
                    exact ch11 p hp hodd (by omega) (by omega)
                  else
                    exact ch12 p hp hodd (by omega) (by omega)
              else
                if hb_1503 : p < 1503 then
                  if hb_1403 : p < 1403 then
                    exact ch13 p hp hodd (by omega) (by omega)
                  else
                    exact ch14 p hp hodd (by omega) (by omega)
                else
                  if hb_1603 : p < 1603 then
                    exact ch15 p hp hodd (by omega) (by omega)
                  else
                    if hb_1703 : p < 1703 then
                      exact ch16 p hp hodd (by omega) (by omega)
                    else
                      exact ch17 p hp hodd (by omega) (by omega)
          else
            if hb_2703 : p < 2703 then
              if hb_2203 : p < 2203 then
                if hb_2003 : p < 2003 then
                  if hb_1903 : p < 1903 then
                    exact ch18 p hp hodd (by omega) (by omega)
                  else
                    exact ch19 p hp hodd (by omega) (by omega)
                else
                  if hb_2103 : p < 2103 then
                    exact ch20 p hp hodd (by omega) (by omega)
                  else
                    exact ch21 p hp hodd (by omega) (by omega)
              else
                if hb_2403 : p < 2403 then
                  if hb_2303 : p < 2303 then
                    exact ch22 p hp hodd (by omega) (by omega)
                  else
                    exact ch23 p hp hodd (by omega) (by omega)
                else
                  if hb_2503 : p < 2503 then
                    exact ch24 p hp hodd (by omega) (by omega)
                  else
                    if hb_2603 : p < 2603 then
                      exact ch25 p hp hodd (by omega) (by omega)
                    else
                      exact ch26 p hp hodd (by omega) (by omega)
            else
              if hb_3203 : p < 3203 then
                if hb_2903 : p < 2903 then
                  if hb_2803 : p < 2803 then
                    exact ch27 p hp hodd (by omega) (by omega)
                  else
                    exact ch28 p hp hodd (by omega) (by omega)
                else
                  if hb_3003 : p < 3003 then
                    exact ch29 p hp hodd (by omega) (by omega)
                  else
                    if hb_3103 : p < 3103 then
                      exact ch30 p hp hodd (by omega) (by omega)
                    else
                      exact ch31 p hp hodd (by omega) (by omega)
              else
                if hb_3403 : p < 3403 then
                  if hb_3303 : p < 3303 then
                    exact ch32 p hp hodd (by omega) (by omega)
                  else
                    exact ch33 p hp hodd (by omega) (by omega)
                else
                  if hb_3503 : p < 3503 then
                    exact ch34 p hp hodd (by omega) (by omega)
                  else
                    if hb_3603 : p < 3603 then
                      exact ch35 p hp hodd (by omega) (by omega)
                    else
                      exact ch36 p hp hodd (by omega) (by omega)
        else
          if hb_5603 : p < 5603 then
            if hb_4603 : p < 4603 then
              if hb_4103 : p < 4103 then
                if hb_3903 : p < 3903 then
                  if hb_3803 : p < 3803 then
                    exact ch37 p hp hodd (by omega) (by omega)
                  else
                    exact ch38 p hp hodd (by omega) (by omega)
                else
                  if hb_4003 : p < 4003 then
                    exact ch39 p hp hodd (by omega) (by omega)
                  else
                    exact ch40 p hp hodd (by omega) (by omega)
              else
                if hb_4303 : p < 4303 then
                  if hb_4203 : p < 4203 then
                    exact ch41 p hp hodd (by omega) (by omega)
                  else
                    exact ch42 p hp hodd (by omega) (by omega)
                else
                  if hb_4403 : p < 4403 then
                    exact ch43 p hp hodd (by omega) (by omega)
                  else
                    if hb_4503 : p < 4503 then
                      exact ch44 p hp hodd (by omega) (by omega)
                    else
                      exact ch45 p hp hodd (by omega) (by omega)
            else
              if hb_5103 : p < 5103 then
                if hb_4803 : p < 4803 then
                  if hb_4703 : p < 4703 then
                    exact ch46 p hp hodd (by omega) (by omega)
                  else
                    exact ch47 p hp hodd (by omega) (by omega)
                else
                  if hb_4903 : p < 4903 then
                    exact ch48 p hp hodd (by omega) (by omega)
                  else
                    if hb_5003 : p < 5003 then
                      exact ch49 p hp hodd (by omega) (by omega)
                    else
                      exact ch50 p hp hodd (by omega) (by omega)
              else
                if hb_5303 : p < 5303 then
                  if hb_5203 : p < 5203 then
                    exact ch51 p hp hodd (by omega) (by omega)
                  else
                    exact ch52 p hp hodd (by omega) (by omega)
                else
                  if hb_5403 : p < 5403 then
                    exact ch53 p hp hodd (by omega) (by omega)
                  else
                    if hb_5503 : p < 5503 then
                      exact ch54 p hp hodd (by omega) (by omega)
                    else
                      exact ch55 p hp hodd (by omega) (by omega)
          else
            if hb_6503 : p < 6503 then
              if hb_6003 : p < 6003 then
                if hb_5803 : p < 5803 then
                  if hb_5703 : p < 5703 then
                    exact ch56 p hp hodd (by omega) (by omega)
                  else
                    exact ch57 p hp hodd (by omega) (by omega)
                else
                  if hb_5903 : p < 5903 then
                    exact ch58 p hp hodd (by omega) (by omega)
                  else
                    exact ch59 p hp hodd (by omega) (by omega)
              else
                if hb_6203 : p < 6203 then
                  if hb_6103 : p < 6103 then
                    exact ch60 p hp hodd (by omega) (by omega)
                  else
                    exact ch61 p hp hodd (by omega) (by omega)
                else
                  if hb_6303 : p < 6303 then
                    exact ch62 p hp hodd (by omega) (by omega)
                  else
                    if hb_6403 : p < 6403 then
                      exact ch63 p hp hodd (by omega) (by omega)
                    else
                      exact ch64 p hp hodd (by omega) (by omega)
            else
              if hb_7003 : p < 7003 then
                if hb_6703 : p < 6703 then
                  if hb_6603 : p < 6603 then
                    exact ch65 p hp hodd (by omega) (by omega)
                  else
                    exact ch66 p hp hodd (by omega) (by omega)
                else
                  if hb_6803 : p < 6803 then
                    exact ch67 p hp hodd (by omega) (by omega)
                  else
                    if hb_6903 : p < 6903 then
                      exact ch68 p hp hodd (by omega) (by omega)
                    else
                      exact ch69 p hp hodd (by omega) (by omega)
              else
                if hb_7203 : p < 7203 then
                  if hb_7103 : p < 7103 then
                    exact ch70 p hp hodd (by omega) (by omega)
                  else
                    exact ch71 p hp hodd (by omega) (by omega)
                else
                  if hb_7303 : p < 7303 then
                    exact ch72 p hp hodd (by omega) (by omega)
                  else
                    if hb_7403 : p < 7403 then
                      exact ch73 p hp hodd (by omega) (by omega)
                    else
                      exact ch74 p hp hodd (by omega) (by omega)
      else
        if hb_11203 : p < 11203 then
          if hb_9303 : p < 9303 then
            if hb_8403 : p < 8403 then
              if hb_7903 : p < 7903 then
                if hb_7703 : p < 7703 then
                  if hb_7603 : p < 7603 then
                    exact ch75 p hp hodd (by omega) (by omega)
                  else
                    exact ch76 p hp hodd (by omega) (by omega)
                else
                  if hb_7803 : p < 7803 then
                    exact ch77 p hp hodd (by omega) (by omega)
                  else
                    exact ch78 p hp hodd (by omega) (by omega)
              else
                if hb_8103 : p < 8103 then
                  if hb_8003 : p < 8003 then
                    exact ch79 p hp hodd (by omega) (by omega)
                  else
                    exact ch80 p hp hodd (by omega) (by omega)
                else
                  if hb_8203 : p < 8203 then
                    exact ch81 p hp hodd (by omega) (by omega)
                  else
                    if hb_8303 : p < 8303 then
                      exact ch82 p hp hodd (by omega) (by omega)
                    else
                      exact ch83 p hp hodd (by omega) (by omega)
            else
              if hb_8803 : p < 8803 then
                if hb_8603 : p < 8603 then
                  if hb_8503 : p < 8503 then
                    exact ch84 p hp hodd (by omega) (by omega)
                  else
                    exact ch85 p hp hodd (by omega) (by omega)
                else
                  if hb_8703 : p < 8703 then
                    exact ch86 p hp hodd (by omega) (by omega)
                  else
                    exact ch87 p hp hodd (by omega) (by omega)
              else
                if hb_9003 : p < 9003 then
                  if hb_8903 : p < 8903 then
                    exact ch88 p hp hodd (by omega) (by omega)
                  else
                    exact ch89 p hp hodd (by omega) (by omega)
                else
                  if hb_9103 : p < 9103 then
                    exact ch90 p hp hodd (by omega) (by omega)
                  else
                    if hb_9203 : p < 9203 then
                      exact ch91 p hp hodd (by omega) (by omega)
                    else
                      exact ch92 p hp hodd (by omega) (by omega)
          else
            if hb_10203 : p < 10203 then
              if hb_9703 : p < 9703 then
                if hb_9503 : p < 9503 then
                  if hb_9403 : p < 9403 then
                    exact ch93 p hp hodd (by omega) (by omega)
                  else
                    exact ch94 p hp hodd (by omega) (by omega)
                else
                  if hb_9603 : p < 9603 then
                    exact ch95 p hp hodd (by omega) (by omega)
                  else
                    exact ch96 p hp hodd (by omega) (by omega)
              else
                if hb_9903 : p < 9903 then
                  if hb_9803 : p < 9803 then
                    exact ch97 p hp hodd (by omega) (by omega)
                  else
                    exact ch98 p hp hodd (by omega) (by omega)
                else
                  if hb_10003 : p < 10003 then
                    exact ch99 p hp hodd (by omega) (by omega)
                  else
                    if hb_10103 : p < 10103 then
                      exact ch100 p hp hodd (by omega) (by omega)
                    else
                      exact ch101 p hp hodd (by omega) (by omega)
            else
              if hb_10703 : p < 10703 then
                if hb_10403 : p < 10403 then
                  if hb_10303 : p < 10303 then
                    exact ch102 p hp hodd (by omega) (by omega)
                  else
                    exact ch103 p hp hodd (by omega) (by omega)
                else
                  if hb_10503 : p < 10503 then
                    exact ch104 p hp hodd (by omega) (by omega)
                  else
                    if hb_10603 : p < 10603 then
                      exact ch105 p hp hodd (by omega) (by omega)
                    else
                      exact ch106 p hp hodd (by omega) (by omega)
              else
                if hb_10903 : p < 10903 then
                  if hb_10803 : p < 10803 then
                    exact ch107 p hp hodd (by omega) (by omega)
                  else
                    exact ch108 p hp hodd (by omega) (by omega)
                else
                  if hb_11003 : p < 11003 then
                    exact ch109 p hp hodd (by omega) (by omega)
                  else
                    if hb_11103 : p < 11103 then
                      exact ch110 p hp hodd (by omega) (by omega)
                    else
                      exact ch111 p hp hodd (by omega) (by omega)
        else
          if hb_13103 : p < 13103 then
            if hb_12103 : p < 12103 then
              if hb_11603 : p < 11603 then
                if hb_11403 : p < 11403 then
                  if hb_11303 : p < 11303 then
                    exact ch112 p hp hodd (by omega) (by omega)
                  else
                    exact ch113 p hp hodd (by omega) (by omega)
                else
                  if hb_11503 : p < 11503 then
                    exact ch114 p hp hodd (by omega) (by omega)
                  else
                    exact ch115 p hp hodd (by omega) (by omega)
              else
                if hb_11803 : p < 11803 then
                  if hb_11703 : p < 11703 then
                    exact ch116 p hp hodd (by omega) (by omega)
                  else
                    exact ch117 p hp hodd (by omega) (by omega)
                else
                  if hb_11903 : p < 11903 then
                    exact ch118 p hp hodd (by omega) (by omega)
                  else
                    if hb_12003 : p < 12003 then
                      exact ch119 p hp hodd (by omega) (by omega)
                    else
                      exact ch120 p hp hodd (by omega) (by omega)
            else
              if hb_12603 : p < 12603 then
                if hb_12303 : p < 12303 then
                  if hb_12203 : p < 12203 then
                    exact ch121 p hp hodd (by omega) (by omega)
                  else
                    exact ch122 p hp hodd (by omega) (by omega)
                else
                  if hb_12403 : p < 12403 then
                    exact ch123 p hp hodd (by omega) (by omega)
                  else
                    if hb_12503 : p < 12503 then
                      exact ch124 p hp hodd (by omega) (by omega)
                    else
                      exact ch125 p hp hodd (by omega) (by omega)
              else
                if hb_12803 : p < 12803 then
                  if hb_12703 : p < 12703 then
                    exact ch126 p hp hodd (by omega) (by omega)
                  else
                    exact ch127 p hp hodd (by omega) (by omega)
                else
                  if hb_12903 : p < 12903 then
                    exact ch128 p hp hodd (by omega) (by omega)
                  else
                    if hb_13003 : p < 13003 then
                      exact ch129 p hp hodd (by omega) (by omega)
                    else
                      exact ch130 p hp hodd (by omega) (by omega)
          else
            if hb_14003 : p < 14003 then
              if hb_13503 : p < 13503 then
                if hb_13303 : p < 13303 then
                  if hb_13203 : p < 13203 then
                    exact ch131 p hp hodd (by omega) (by omega)
                  else
                    exact ch132 p hp hodd (by omega) (by omega)
                else
                  if hb_13403 : p < 13403 then
                    exact ch133 p hp hodd (by omega) (by omega)
                  else
                    exact ch134 p hp hodd (by omega) (by omega)
              else
                if hb_13703 : p < 13703 then
                  if hb_13603 : p < 13603 then
                    exact ch135 p hp hodd (by omega) (by omega)
                  else
                    exact ch136 p hp hodd (by omega) (by omega)
                else
                  if hb_13803 : p < 13803 then
                    exact ch137 p hp hodd (by omega) (by omega)
                  else
                    if hb_13903 : p < 13903 then
                      exact ch138 p hp hodd (by omega) (by omega)
                    else
                      exact ch139 p hp hodd (by omega) (by omega)
            else
              if hb_14503 : p < 14503 then
                if hb_14203 : p < 14203 then
                  if hb_14103 : p < 14103 then
                    exact ch140 p hp hodd (by omega) (by omega)
                  else
                    exact ch141 p hp hodd (by omega) (by omega)
                else
                  if hb_14303 : p < 14303 then
                    exact ch142 p hp hodd (by omega) (by omega)
                  else
                    if hb_14403 : p < 14403 then
                      exact ch143 p hp hodd (by omega) (by omega)
                    else
                      exact ch144 p hp hodd (by omega) (by omega)
              else
                if hb_14703 : p < 14703 then
                  if hb_14603 : p < 14603 then
                    exact ch145 p hp hodd (by omega) (by omega)
                  else
                    exact ch146 p hp hodd (by omega) (by omega)
                else
                  if hb_14803 : p < 14803 then
                    exact ch147 p hp hodd (by omega) (by omega)
                  else
                    if hb_14903 : p < 14903 then
                      exact ch148 p hp hodd (by omega) (by omega)
                    else
                      exact ch149 p hp hodd (by omega) (by omega)
    else
      if hb_22503 : p < 22503 then
        if hb_18703 : p < 18703 then
          if hb_16803 : p < 16803 then
            if hb_15903 : p < 15903 then
              if hb_15403 : p < 15403 then
                if hb_15203 : p < 15203 then
                  if hb_15103 : p < 15103 then
                    exact ch150 p hp hodd (by omega) (by omega)
                  else
                    exact ch151 p hp hodd (by omega) (by omega)
                else
                  if hb_15303 : p < 15303 then
                    exact ch152 p hp hodd (by omega) (by omega)
                  else
                    exact ch153 p hp hodd (by omega) (by omega)
              else
                if hb_15603 : p < 15603 then
                  if hb_15503 : p < 15503 then
                    exact ch154 p hp hodd (by omega) (by omega)
                  else
                    exact ch155 p hp hodd (by omega) (by omega)
                else
                  if hb_15703 : p < 15703 then
                    exact ch156 p hp hodd (by omega) (by omega)
                  else
                    if hb_15803 : p < 15803 then
                      exact ch157 p hp hodd (by omega) (by omega)
                    else
                      exact ch158 p hp hodd (by omega) (by omega)
            else
              if hb_16303 : p < 16303 then
                if hb_16103 : p < 16103 then
                  if hb_16003 : p < 16003 then
                    exact ch159 p hp hodd (by omega) (by omega)
                  else
                    exact ch160 p hp hodd (by omega) (by omega)
                else
                  if hb_16203 : p < 16203 then
                    exact ch161 p hp hodd (by omega) (by omega)
                  else
                    exact ch162 p hp hodd (by omega) (by omega)
              else
                if hb_16503 : p < 16503 then
                  if hb_16403 : p < 16403 then
                    exact ch163 p hp hodd (by omega) (by omega)
                  else
                    exact ch164 p hp hodd (by omega) (by omega)
                else
                  if hb_16603 : p < 16603 then
                    exact ch165 p hp hodd (by omega) (by omega)
                  else
                    if hb_16703 : p < 16703 then
                      exact ch166 p hp hodd (by omega) (by omega)
                    else
                      exact ch167 p hp hodd (by omega) (by omega)
          else
            if hb_17703 : p < 17703 then
              if hb_17203 : p < 17203 then
                if hb_17003 : p < 17003 then
                  if hb_16903 : p < 16903 then
                    exact ch168 p hp hodd (by omega) (by omega)
                  else
                    exact ch169 p hp hodd (by omega) (by omega)
                else
                  if hb_17103 : p < 17103 then
                    exact ch170 p hp hodd (by omega) (by omega)
                  else
                    exact ch171 p hp hodd (by omega) (by omega)
              else
                if hb_17403 : p < 17403 then
                  if hb_17303 : p < 17303 then
                    exact ch172 p hp hodd (by omega) (by omega)
                  else
                    exact ch173 p hp hodd (by omega) (by omega)
                else
                  if hb_17503 : p < 17503 then
                    exact ch174 p hp hodd (by omega) (by omega)
                  else
                    if hb_17603 : p < 17603 then
                      exact ch175 p hp hodd (by omega) (by omega)
                    else
                      exact ch176 p hp hodd (by omega) (by omega)
            else
              if hb_18203 : p < 18203 then
                if hb_17903 : p < 17903 then
                  if hb_17803 : p < 17803 then
                    exact ch177 p hp hodd (by omega) (by omega)
                  else
                    exact ch178 p hp hodd (by omega) (by omega)
                else
                  if hb_18003 : p < 18003 then
                    exact ch179 p hp hodd (by omega) (by omega)
                  else
                    if hb_18103 : p < 18103 then
                      exact ch180 p hp hodd (by omega) (by omega)
                    else
                      exact ch181 p hp hodd (by omega) (by omega)
              else
                if hb_18403 : p < 18403 then
                  if hb_18303 : p < 18303 then
                    exact ch182 p hp hodd (by omega) (by omega)
                  else
                    exact ch183 p hp hodd (by omega) (by omega)
                else
                  if hb_18503 : p < 18503 then
                    exact ch184 p hp hodd (by omega) (by omega)
                  else
                    if hb_18603 : p < 18603 then
                      exact ch185 p hp hodd (by omega) (by omega)
                    else
                      exact ch186 p hp hodd (by omega) (by omega)
        else
          if hb_20603 : p < 20603 then
            if hb_19603 : p < 19603 then
              if hb_19103 : p < 19103 then
                if hb_18903 : p < 18903 then
                  if hb_18803 : p < 18803 then
                    exact ch187 p hp hodd (by omega) (by omega)
                  else
                    exact ch188 p hp hodd (by omega) (by omega)
                else
                  if hb_19003 : p < 19003 then
                    exact ch189 p hp hodd (by omega) (by omega)
                  else
                    exact ch190 p hp hodd (by omega) (by omega)
              else
                if hb_19303 : p < 19303 then
                  if hb_19203 : p < 19203 then
                    exact ch191 p hp hodd (by omega) (by omega)
                  else
                    exact ch192 p hp hodd (by omega) (by omega)
                else
                  if hb_19403 : p < 19403 then
                    exact ch193 p hp hodd (by omega) (by omega)
                  else
                    if hb_19503 : p < 19503 then
                      exact ch194 p hp hodd (by omega) (by omega)
                    else
                      exact ch195 p hp hodd (by omega) (by omega)
            else
              if hb_20103 : p < 20103 then
                if hb_19803 : p < 19803 then
                  if hb_19703 : p < 19703 then
                    exact ch196 p hp hodd (by omega) (by omega)
                  else
                    exact ch197 p hp hodd (by omega) (by omega)
                else
                  if hb_19903 : p < 19903 then
                    exact ch198 p hp hodd (by omega) (by omega)
                  else
                    if hb_20003 : p < 20003 then
                      exact ch199 p hp hodd (by omega) (by omega)
                    else
                      exact ch200 p hp hodd (by omega) (by omega)
              else
                if hb_20303 : p < 20303 then
                  if hb_20203 : p < 20203 then
                    exact ch201 p hp hodd (by omega) (by omega)
                  else
                    exact ch202 p hp hodd (by omega) (by omega)
                else
                  if hb_20403 : p < 20403 then
                    exact ch203 p hp hodd (by omega) (by omega)
                  else
                    if hb_20503 : p < 20503 then
                      exact ch204 p hp hodd (by omega) (by omega)
                    else
                      exact ch205 p hp hodd (by omega) (by omega)
          else
            if hb_21503 : p < 21503 then
              if hb_21003 : p < 21003 then
                if hb_20803 : p < 20803 then
                  if hb_20703 : p < 20703 then
                    exact ch206 p hp hodd (by omega) (by omega)
                  else
                    exact ch207 p hp hodd (by omega) (by omega)
                else
                  if hb_20903 : p < 20903 then
                    exact ch208 p hp hodd (by omega) (by omega)
                  else
                    exact ch209 p hp hodd (by omega) (by omega)
              else
                if hb_21203 : p < 21203 then
                  if hb_21103 : p < 21103 then
                    exact ch210 p hp hodd (by omega) (by omega)
                  else
                    exact ch211 p hp hodd (by omega) (by omega)
                else
                  if hb_21303 : p < 21303 then
                    exact ch212 p hp hodd (by omega) (by omega)
                  else
                    if hb_21403 : p < 21403 then
                      exact ch213 p hp hodd (by omega) (by omega)
                    else
                      exact ch214 p hp hodd (by omega) (by omega)
            else
              if hb_22003 : p < 22003 then
                if hb_21703 : p < 21703 then
                  if hb_21603 : p < 21603 then
                    exact ch215 p hp hodd (by omega) (by omega)
                  else
                    exact ch216 p hp hodd (by omega) (by omega)
                else
                  if hb_21803 : p < 21803 then
                    exact ch217 p hp hodd (by omega) (by omega)
                  else
                    if hb_21903 : p < 21903 then
                      exact ch218 p hp hodd (by omega) (by omega)
                    else
                      exact ch219 p hp hodd (by omega) (by omega)
              else
                if hb_22203 : p < 22203 then
                  if hb_22103 : p < 22103 then
                    exact ch220 p hp hodd (by omega) (by omega)
                  else
                    exact ch221 p hp hodd (by omega) (by omega)
                else
                  if hb_22303 : p < 22303 then
                    exact ch222 p hp hodd (by omega) (by omega)
                  else
                    if hb_22403 : p < 22403 then
                      exact ch223 p hp hodd (by omega) (by omega)
                    else
                      exact ch224 p hp hodd (by omega) (by omega)
      else
        if hb_26203 : p < 26203 then
          if hb_24303 : p < 24303 then
            if hb_23403 : p < 23403 then
              if hb_22903 : p < 22903 then
                if hb_22703 : p < 22703 then
                  if hb_22603 : p < 22603 then
                    exact ch225 p hp hodd (by omega) (by omega)
                  else
                    exact ch226 p hp hodd (by omega) (by omega)
                else
                  if hb_22803 : p < 22803 then
                    exact ch227 p hp hodd (by omega) (by omega)
                  else
                    exact ch228 p hp hodd (by omega) (by omega)
              else
                if hb_23103 : p < 23103 then
                  if hb_23003 : p < 23003 then
                    exact ch229 p hp hodd (by omega) (by omega)
                  else
                    exact ch230 p hp hodd (by omega) (by omega)
                else
                  if hb_23203 : p < 23203 then
                    exact ch231 p hp hodd (by omega) (by omega)
                  else
                    if hb_23303 : p < 23303 then
                      exact ch232 p hp hodd (by omega) (by omega)
                    else
                      exact ch233 p hp hodd (by omega) (by omega)
            else
              if hb_23803 : p < 23803 then
                if hb_23603 : p < 23603 then
                  if hb_23503 : p < 23503 then
                    exact ch234 p hp hodd (by omega) (by omega)
                  else
                    exact ch235 p hp hodd (by omega) (by omega)
                else
                  if hb_23703 : p < 23703 then
                    exact ch236 p hp hodd (by omega) (by omega)
                  else
                    exact ch237 p hp hodd (by omega) (by omega)
              else
                if hb_24003 : p < 24003 then
                  if hb_23903 : p < 23903 then
                    exact ch238 p hp hodd (by omega) (by omega)
                  else
                    exact ch239 p hp hodd (by omega) (by omega)
                else
                  if hb_24103 : p < 24103 then
                    exact ch240 p hp hodd (by omega) (by omega)
                  else
                    if hb_24203 : p < 24203 then
                      exact ch241 p hp hodd (by omega) (by omega)
                    else
                      exact ch242 p hp hodd (by omega) (by omega)
          else
            if hb_25203 : p < 25203 then
              if hb_24703 : p < 24703 then
                if hb_24503 : p < 24503 then
                  if hb_24403 : p < 24403 then
                    exact ch243 p hp hodd (by omega) (by omega)
                  else
                    exact ch244 p hp hodd (by omega) (by omega)
                else
                  if hb_24603 : p < 24603 then
                    exact ch245 p hp hodd (by omega) (by omega)
                  else
                    exact ch246 p hp hodd (by omega) (by omega)
              else
                if hb_24903 : p < 24903 then
                  if hb_24803 : p < 24803 then
                    exact ch247 p hp hodd (by omega) (by omega)
                  else
                    exact ch248 p hp hodd (by omega) (by omega)
                else
                  if hb_25003 : p < 25003 then
                    exact ch249 p hp hodd (by omega) (by omega)
                  else
                    if hb_25103 : p < 25103 then
                      exact ch250 p hp hodd (by omega) (by omega)
                    else
                      exact ch251 p hp hodd (by omega) (by omega)
            else
              if hb_25703 : p < 25703 then
                if hb_25403 : p < 25403 then
                  if hb_25303 : p < 25303 then
                    exact ch252 p hp hodd (by omega) (by omega)
                  else
                    exact ch253 p hp hodd (by omega) (by omega)
                else
                  if hb_25503 : p < 25503 then
                    exact ch254 p hp hodd (by omega) (by omega)
                  else
                    if hb_25603 : p < 25603 then
                      exact ch255 p hp hodd (by omega) (by omega)
                    else
                      exact ch256 p hp hodd (by omega) (by omega)
              else
                if hb_25903 : p < 25903 then
                  if hb_25803 : p < 25803 then
                    exact ch257 p hp hodd (by omega) (by omega)
                  else
                    exact ch258 p hp hodd (by omega) (by omega)
                else
                  if hb_26003 : p < 26003 then
                    exact ch259 p hp hodd (by omega) (by omega)
                  else
                    if hb_26103 : p < 26103 then
                      exact ch260 p hp hodd (by omega) (by omega)
                    else
                      exact ch261 p hp hodd (by omega) (by omega)
        else
          if hb_28103 : p < 28103 then
            if hb_27103 : p < 27103 then
              if hb_26603 : p < 26603 then
                if hb_26403 : p < 26403 then
                  if hb_26303 : p < 26303 then
                    exact ch262 p hp hodd (by omega) (by omega)
                  else
                    exact ch263 p hp hodd (by omega) (by omega)
                else
                  if hb_26503 : p < 26503 then
                    exact ch264 p hp hodd (by omega) (by omega)
                  else
                    exact ch265 p hp hodd (by omega) (by omega)
              else
                if hb_26803 : p < 26803 then
                  if hb_26703 : p < 26703 then
                    exact ch266 p hp hodd (by omega) (by omega)
                  else
                    exact ch267 p hp hodd (by omega) (by omega)
                else
                  if hb_26903 : p < 26903 then
                    exact ch268 p hp hodd (by omega) (by omega)
                  else
                    if hb_27003 : p < 27003 then
                      exact ch269 p hp hodd (by omega) (by omega)
                    else
                      exact ch270 p hp hodd (by omega) (by omega)
            else
              if hb_27603 : p < 27603 then
                if hb_27303 : p < 27303 then
                  if hb_27203 : p < 27203 then
                    exact ch271 p hp hodd (by omega) (by omega)
                  else
                    exact ch272 p hp hodd (by omega) (by omega)
                else
                  if hb_27403 : p < 27403 then
                    exact ch273 p hp hodd (by omega) (by omega)
                  else
                    if hb_27503 : p < 27503 then
                      exact ch274 p hp hodd (by omega) (by omega)
                    else
                      exact ch275 p hp hodd (by omega) (by omega)
              else
                if hb_27803 : p < 27803 then
                  if hb_27703 : p < 27703 then
                    exact ch276 p hp hodd (by omega) (by omega)
                  else
                    exact ch277 p hp hodd (by omega) (by omega)
                else
                  if hb_27903 : p < 27903 then
                    exact ch278 p hp hodd (by omega) (by omega)
                  else
                    if hb_28003 : p < 28003 then
                      exact ch279 p hp hodd (by omega) (by omega)
                    else
                      exact ch280 p hp hodd (by omega) (by omega)
          else
            if hb_29003 : p < 29003 then
              if hb_28503 : p < 28503 then
                if hb_28303 : p < 28303 then
                  if hb_28203 : p < 28203 then
                    exact ch281 p hp hodd (by omega) (by omega)
                  else
                    exact ch282 p hp hodd (by omega) (by omega)
                else
                  if hb_28403 : p < 28403 then
                    exact ch283 p hp hodd (by omega) (by omega)
                  else
                    exact ch284 p hp hodd (by omega) (by omega)
              else
                if hb_28703 : p < 28703 then
                  if hb_28603 : p < 28603 then
                    exact ch285 p hp hodd (by omega) (by omega)
                  else
                    exact ch286 p hp hodd (by omega) (by omega)
                else
                  if hb_28803 : p < 28803 then
                    exact ch287 p hp hodd (by omega) (by omega)
                  else
                    if hb_28903 : p < 28903 then
                      exact ch288 p hp hodd (by omega) (by omega)
                    else
                      exact ch289 p hp hodd (by omega) (by omega)
            else
              if hb_29503 : p < 29503 then
                if hb_29203 : p < 29203 then
                  if hb_29103 : p < 29103 then
                    exact ch290 p hp hodd (by omega) (by omega)
                  else
                    exact ch291 p hp hodd (by omega) (by omega)
                else
                  if hb_29303 : p < 29303 then
                    exact ch292 p hp hodd (by omega) (by omega)
                  else
                    if hb_29403 : p < 29403 then
                      exact ch293 p hp hodd (by omega) (by omega)
                    else
                      exact ch294 p hp hodd (by omega) (by omega)
              else
                if hb_29703 : p < 29703 then
                  if hb_29603 : p < 29603 then
                    exact ch295 p hp hodd (by omega) (by omega)
                  else
                    exact ch296 p hp hodd (by omega) (by omega)
                else
                  if hb_29803 : p < 29803 then
                    exact ch297 p hp hodd (by omega) (by omega)
                  else
                    if hb_29903 : p < 29903 then
                      exact ch298 p hp hodd (by omega) (by omega)
                    else
                      exact ch299 p hp hodd (by omega) (by omega)
