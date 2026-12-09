import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1

/-! Finite verification of OEIS A247824 conjecture 1 for `0 < n ≤ 300`. -/

namespace OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1

private def smallPrimesRest : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277]

private def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    if n < q * q then true
    else if n % q == 0 then false
    else checkDivs n qs

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n % 2 == 0 then n == 2
  else if n % 3 == 0 then n == 3
  else if n % 5 == 0 then n == 5
  else if n % 7 == 0 then n == 7
  else checkDivs n smallPrimesRest

private lemma checkDivs_sound (n : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
    checkDivs n l = true → ∀ q ∈ l, q * q ≤ n → ¬ (q ∣ n)
  | [], _, _, _, h, _ => by cases h
  | a :: l, hp, hcd, q, hmem, hsq => by
    rw [List.pairwise_cons] at hp
    unfold checkDivs at hcd
    by_cases hlt : n < a * a
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · omega
      · have hle : a ≤ q := hp.1 q hmem'
        have : a * a ≤ q * q := Nat.mul_le_mul hle hle
        omega
    · simp only [hlt, ↓reduceIte] at hcd
      by_cases hmod : n % a == 0
      · simp [hmod] at hcd
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hcd
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · intro hdvd
          have : n % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hmod
        · exact checkDivs_sound n l hp.2 hcd q hmem' hsq

private lemma checkDivs_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ l : List ℕ, (∀ q ∈ l, 1 < q) → checkDivs n l = true
  | [], _ => rfl
  | a :: l, hgt => by
    unfold checkDivs
    have ha1 : 1 < a := hgt a (List.mem_cons_self ..)
    by_cases hlt : n < a * a
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hmod : (n % a == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0
        have hdvd : a ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hn.eq_one_or_self_of_dvd a hdvd with h1 | hself
        · omega
        · have : a < a * a := by nlinarith
          omega
      simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      exact checkDivs_of_prime hn l (fun q hq => hgt q (List.mem_cons_of_mem _ hq))

private lemma smallPrimesRest_sorted : smallPrimesRest.Pairwise (· ≤ ·) := by decide

private lemma smallPrimesRest_gt_one : ∀ q ∈ smallPrimesRest, 1 < q := by decide

private def allSmallPrimes : List ℕ := 2 :: 3 :: 5 :: 7 :: smallPrimesRest

private def isSmallPrimeOk (q : ℕ) : Bool :=
  q ≥ 281 || q < 2 || q % 2 == 0 && q != 2 || q % 3 == 0 && q != 3 ||
  q % 5 == 0 && q != 5 || q % 7 == 0 && q != 7 ||
  q % 11 == 0 && q != 11 || q % 13 == 0 && q != 13 ||
  allSmallPrimes.elem q

private def checkRangeBool : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, x, f => f x
  | d + 1, x, f => checkRangeBool d x f && checkRangeBool d (x + 2 ^ d) f

private lemma checkRangeBool_sound (d : ℕ) :
    ∀ (x : ℕ) (f : ℕ → Bool), checkRangeBool d x f = true →
      ∀ y, x ≤ y → y < x + 2 ^ d → f y = true := by
  induction d with
  | zero =>
    intro x f hf y hxy hyx
    have : y = x := by omega
    subst this; exact hf
  | succ d ih =>
    intro x f hf y hxy hyx
    unfold checkRangeBool at hf
    simp only [Bool.and_eq_true] at hf
    by_cases hlt : y < x + 2 ^ d
    · exact ih x f hf.1 y hxy hlt
    · exact ih (x + 2 ^ d) f hf.2 y (by omega) (by rw [pow_succ] at hyx; omega)

private lemma smallPrimes_complete_bool : checkRangeBool 9 0 isSmallPrimeOk = true := rfl

private lemma smallPrimes_complete (q : ℕ) (hq_lt : q < 281) (hq : Nat.Prime q) :
    q ∈ allSmallPrimes := by
  have h := checkRangeBool_sound 9 0 isSmallPrimeOk smallPrimes_complete_bool q (Nat.zero_le _) (by omega)
  unfold isSmallPrimeOk at h
  have hnot281 : ¬ q ≥ 281 := by omega
  have hnot2 : ¬ q < 2 := by have := hq.two_le; omega
  have hnot : ∀ r : ℕ, r.Prime → ¬ (q % r == 0 && q != r) = true := by
    intro r hr hm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm
    have heq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (Nat.dvd_of_mod_eq_zero hm.1)
    exact hm.2 heq.symm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((((((h281 | h2) | hm2) | hm3) | hm5) | hm7) | hm11) | hm13) | hmem
  · exact absurd h281 hnot281
  · exact absurd h2 hnot2
  · exact absurd hm2 (hnot 2 Nat.prime_two)
  · exact absurd hm3 (hnot 3 Nat.prime_three)
  · exact absurd hm5 (hnot 5 (by decide))
  · exact absurd hm7 (hnot 7 (by decide))
  · exact absurd hm11 (hnot 11 (by decide))
  · exact absurd hm13 (hnot 13 (by decide))
  · exact List.mem_of_elem_eq_true hmem

private lemma isPrimeFast_iff (n : ℕ) (hn : n < 281 * 281) :
    isPrimeFast n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    unfold isPrimeFast at h
    by_cases h2 : n < 2
    · simp [h2] at h
    simp only [h2, ↓reduceIte] at h
    by_cases hm2 : n % 2 == 0
    · simp only [hm2, ↓reduceIte, beq_iff_eq] at h; subst h; decide
    simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hm3 : n % 3 == 0
    · simp only [hm3, ↓reduceIte, beq_iff_eq] at h; subst h; decide
    simp only [hm3, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hm5 : n % 5 == 0
    · simp only [hm5, ↓reduceIte, beq_iff_eq] at h; subst h; decide
    simp only [hm5, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hm7 : n % 7 == 0
    · simp only [hm7, ↓reduceIte, beq_iff_eq] at h; subst h; decide
    simp only [hm7, Bool.false_eq_true, ↓reduceIte] at h
    by_contra hnp
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hsq : p * p ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hp_lt : p < 281 := by nlinarith
    have hp_mem := smallPrimes_complete p hp_lt hp
    have hdvd : p ∣ n := Nat.minFac_dvd n
    unfold allSmallPrimes at hp_mem
    simp only [List.mem_cons] at hp_mem
    rcases hp_mem with hq | hq | hq | hq | hrest
    · rw [hq] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (by simpa [beq_iff_eq] using hm2)
    · rw [hq] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (by simpa [beq_iff_eq] using hm3)
    · rw [hq] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (by simpa [beq_iff_eq] using hm5)
    · rw [hq] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (by simpa [beq_iff_eq] using hm7)
    · exact checkDivs_sound n smallPrimesRest smallPrimesRest_sorted h p hrest hsq hdvd
  · intro hp
    unfold isPrimeFast
    have h2 : ¬ n < 2 := by have := hp.two_le; omega
    simp only [h2, ↓reduceIte]
    by_cases hm2 : n % 2 == 0
    · simp only [hm2, ↓reduceIte, beq_iff_eq]
      exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.dvd_of_mod_eq_zero (by simpa [beq_iff_eq] using hm2)) |>.symm
    simp only [hm2, Bool.false_eq_true, ↓reduceIte]
    by_cases hm3 : n % 3 == 0
    · simp only [hm3, ↓reduceIte, beq_iff_eq]
      exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.dvd_of_mod_eq_zero (by simpa [beq_iff_eq] using hm3)) |>.symm
    simp only [hm3, Bool.false_eq_true, ↓reduceIte]
    by_cases hm5 : n % 5 == 0
    · simp only [hm5, ↓reduceIte, beq_iff_eq]
      exact (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
        (Nat.dvd_of_mod_eq_zero (by simpa [beq_iff_eq] using hm5)) |>.symm
    simp only [hm5, Bool.false_eq_true, ↓reduceIte]
    by_cases hm7 : n % 7 == 0
    · simp only [hm7, ↓reduceIte, beq_iff_eq]
      exact (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
        (Nat.dvd_of_mod_eq_zero (by simpa [beq_iff_eq] using hm7)) |>.symm
    simp only [hm7, Bool.false_eq_true, ↓reduceIte]
    exact checkDivs_of_prime hp smallPrimesRest smallPrimesRest_gt_one

private def countRangeFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n == 1 then (if isPrimeFast a then 1 else 0) else 0
  | fuel + 1, a, n =>
    if n ≤ 1 then (if n == 1 then (if isPrimeFast a then 1 else 0) else 0)
    else
      let m := n / 2
      countRangeFuel fuel a m + countRangeFuel fuel (a + m) (n - m)

private lemma countRangeFuel_one (a : ℕ) (ha : a < 281 * 281) :
    Nat.count Nat.Prime a + (if isPrimeFast a then 1 else 0) = Nat.count Nat.Prime (a + 1) := by
  have hiff := isPrimeFast_iff a ha
  by_cases h : isPrimeFast a = true
  · rw [if_pos h, Nat.count_succ, if_pos (hiff.mp h)]
  · rw [if_neg h, Nat.count_succ, if_neg (fun hp => h (hiff.mpr hp))]

private lemma countRangeFuel_eq (fuel : ℕ) :
    ∀ a n : ℕ, n ≤ 2 ^ fuel → a + n ≤ 281 * 281 →
      Nat.count Nat.Prime a + countRangeFuel fuel a n = Nat.count Nat.Prime (a + n) := by
  induction fuel with
  | zero =>
    intro a n hn hbound
    have hn1 : n ≤ 1 := by simpa using hn
    interval_cases n
    · simp [countRangeFuel]
    · simp only [countRangeFuel, beq_self_eq_true, ↓reduceIte]
      exact countRangeFuel_one a (by omega)
  | succ fuel ih =>
    intro a n hn hbound
    unfold countRangeFuel
    by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      interval_cases n
      · simp
      · simp only [beq_self_eq_true, ↓reduceIte]
        exact countRangeFuel_one a (by omega)
    · simp only [h1, ↓reduceIte]
      set m := n / 2
      have hm_le : m ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hnm_le : n - m ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
      have h1_eq := ih a m hm_le (by omega)
      have h2_eq := ih (a + m) (n - m) hnm_le (by omega)
      have hadd : a + m + (n - m) = a + n := by omega
      rw [hadd] at h2_eq
      omega

private def verifyChunk (x cnt : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], xe, ce => (x == xe) && (cnt == ce)
  | (k, p) :: rest, xe, ce =>
    (x ≤ p) && (p < 281 * 281) && (0 < k) &&
    (cnt + countRangeFuel 17 x (p - x) == k - 1) &&
    isPrimeFast p &&
    verifyChunk (p + 1) k rest xe ce

private lemma verifyChunk_sound :
    ∀ (l : List (ℕ × ℕ)) (x cnt xe ce : ℕ),
      cnt = Nat.count Nat.Prime x →
      verifyChunk x cnt l xe ce = true →
      ce = Nat.count Nat.Prime xe ∧
      (∀ kp ∈ l, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2)
  | [], x, cnt, xe, ce, hcnt, hv => by
    unfold verifyChunk at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨rfl, rfl⟩
    exact ⟨hcnt, fun _ h => by cases h⟩
  | (k, p) :: rest, x, cnt, xe, ce, hcnt, hv => by
    unfold verifyChunk at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨hxp, hpb⟩, hk0⟩, hcntp⟩, hpfast⟩, hrest⟩
    have hpx_le : p - x ≤ 2 ^ 17 := by omega
    have hsum := countRangeFuel_eq 17 x (p - x) hpx_le (by omega)
    have hadd : x + (p - x) = p := by omega
    rw [hadd, ← hcnt] at hsum
    have hcnt_p : Nat.count Nat.Prime p = k - 1 := by omega
    have hp : Nat.Prime p := (isPrimeFast_iff p hpb).mp hpfast
    have hnth : Nat.nth Nat.Prime (k - 1) = p := by
      rw [← hcnt_p]; exact Nat.nth_count hp
    have hcnt_succ : k = Nat.count Nat.Prime (p + 1) := by
      rw [Nat.count_succ, if_pos hp, hcnt_p]; omega
    have ih := verifyChunk_sound rest (p + 1) k xe ce hcnt_succ hrest
    refine ⟨ih.1, fun kp hmem => ?_⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact ⟨hk0, hnth⟩
    · exact ih.2 kp hmem'

private def nchunk_0 : List (ℕ × ℕ) := [(1, 2), (2, 3), (3, 5), (4, 7), (5, 11), (6, 13), (7, 17), (8, 19), (9, 23), (10, 29), (11, 31), (12, 37), (13, 41), (14, 43), (15, 47), (16, 53), (17, 59), (18, 61), (19, 67), (20, 71), (21, 73), (22, 79), (23, 83), (24, 89), (25, 97), (26, 101), (27, 103), (28, 107), (29, 109), (30, 113)]
private lemma vchunk_0 : verifyChunk 0 0 nchunk_0 114 30 = true := rfl
private def nchunk_1 : List (ℕ × ℕ) := [(31, 127), (32, 131), (33, 137), (34, 139), (35, 149), (36, 151), (37, 157), (38, 163), (39, 167), (40, 173), (41, 179), (42, 181), (43, 191), (44, 193), (45, 197), (46, 199), (47, 211), (48, 223), (49, 227), (50, 229), (51, 233), (52, 239), (53, 241), (54, 251), (55, 257), (56, 263), (57, 269), (58, 271), (59, 277), (60, 281)]
private lemma vchunk_1 : verifyChunk 114 30 nchunk_1 282 60 = true := rfl
private def nchunk_2 : List (ℕ × ℕ) := [(61, 283), (62, 293), (63, 307), (64, 311), (65, 313), (66, 317), (67, 331), (68, 337), (69, 347), (70, 349), (71, 353), (72, 359), (73, 367), (74, 373), (75, 379), (76, 383), (77, 389), (78, 397), (79, 401), (80, 409), (81, 419), (82, 421), (83, 431), (84, 433), (85, 439), (86, 443), (87, 449), (88, 457), (89, 461), (90, 463)]
private lemma vchunk_2 : verifyChunk 282 60 nchunk_2 464 90 = true := rfl
private def nchunk_3 : List (ℕ × ℕ) := [(91, 467), (92, 479), (93, 487), (94, 491), (95, 499), (96, 503), (97, 509), (98, 521), (99, 523), (100, 541), (101, 547), (102, 557), (103, 563), (104, 569), (105, 571), (106, 577), (107, 587), (108, 593), (109, 599), (110, 601), (111, 607), (112, 613), (113, 617), (114, 619), (115, 631), (116, 641), (117, 643), (118, 647), (119, 653), (120, 659)]
private lemma vchunk_3 : verifyChunk 464 90 nchunk_3 660 120 = true := rfl
private def nchunk_4 : List (ℕ × ℕ) := [(121, 661), (122, 673), (123, 677), (124, 683), (125, 691), (126, 701), (127, 709), (128, 719), (129, 727), (130, 733), (131, 739), (132, 743), (133, 751), (134, 757), (135, 761), (136, 769), (137, 773), (138, 787), (139, 797), (140, 809), (141, 811), (142, 821), (143, 823), (144, 827), (145, 829), (146, 839), (147, 853), (148, 857), (149, 859), (150, 863)]
private lemma vchunk_4 : verifyChunk 660 120 nchunk_4 864 150 = true := rfl
private def nchunk_5 : List (ℕ × ℕ) := [(151, 877), (152, 881), (153, 883), (154, 887), (155, 907), (156, 911), (157, 919), (158, 929), (159, 937), (160, 941), (161, 947), (162, 953), (163, 967), (164, 971), (165, 977), (166, 983), (167, 991), (168, 997), (169, 1009), (170, 1013), (171, 1019), (172, 1021), (173, 1031), (174, 1033), (175, 1039), (176, 1049), (177, 1051), (178, 1061), (179, 1063), (180, 1069)]
private lemma vchunk_5 : verifyChunk 864 150 nchunk_5 1070 180 = true := rfl
private def nchunk_6 : List (ℕ × ℕ) := [(181, 1087), (182, 1091), (183, 1093), (184, 1097), (185, 1103), (186, 1109), (187, 1117), (188, 1123), (189, 1129), (190, 1151), (191, 1153), (192, 1163), (193, 1171), (194, 1181), (195, 1187), (196, 1193), (197, 1201), (198, 1213), (199, 1217), (200, 1223), (201, 1229), (202, 1231), (203, 1237), (204, 1249), (205, 1259), (206, 1277), (207, 1279), (208, 1283), (209, 1289), (210, 1291)]
private lemma vchunk_6 : verifyChunk 1070 180 nchunk_6 1292 210 = true := rfl
private def nchunk_7 : List (ℕ × ℕ) := [(211, 1297), (212, 1301), (213, 1303), (214, 1307), (215, 1319), (216, 1321), (217, 1327), (218, 1361), (219, 1367), (220, 1373), (221, 1381), (222, 1399), (223, 1409), (224, 1423), (225, 1427), (226, 1429), (227, 1433), (228, 1439), (229, 1447), (230, 1451), (231, 1453), (232, 1459), (233, 1471), (234, 1481), (235, 1483), (236, 1487), (237, 1489), (238, 1493), (239, 1499), (240, 1511)]
private lemma vchunk_7 : verifyChunk 1292 210 nchunk_7 1512 240 = true := rfl
private def nchunk_8 : List (ℕ × ℕ) := [(241, 1523), (242, 1531), (243, 1543), (244, 1549), (245, 1553), (246, 1559), (247, 1567), (248, 1571), (249, 1579), (250, 1583), (251, 1597), (252, 1601), (253, 1607), (254, 1609), (255, 1613), (256, 1619), (257, 1621), (258, 1627), (259, 1637), (260, 1657), (261, 1663), (262, 1667), (263, 1669), (264, 1693), (265, 1697), (266, 1699), (267, 1709), (268, 1721), (269, 1723), (270, 1733)]
private lemma vchunk_8 : verifyChunk 1512 240 nchunk_8 1734 270 = true := rfl
private def nchunk_9 : List (ℕ × ℕ) := [(271, 1741), (272, 1747), (273, 1753), (274, 1759), (275, 1777), (276, 1783), (277, 1787), (278, 1789), (279, 1801), (280, 1811), (281, 1823), (282, 1831), (283, 1847), (284, 1861), (285, 1867), (286, 1871), (287, 1873), (288, 1877), (289, 1879), (290, 1889), (291, 1901), (292, 1907), (293, 1913), (294, 1931), (295, 1933), (296, 1949), (297, 1951), (298, 1973), (299, 1979), (300, 1987)]
private lemma vchunk_9 : verifyChunk 1734 270 nchunk_9 1988 300 = true := rfl
private def nchunk_10 : List (ℕ × ℕ) := [(301, 1993), (451, 3187), (534, 3851), (540, 3907), (542, 3917), (545, 3929), (550, 3989), (551, 4001), (553, 4007), (555, 4019), (557, 4027), (558, 4049), (559, 4051), (560, 4057), (566, 4111), (567, 4127), (571, 4153), (573, 4159), (574, 4177), (575, 4201), (576, 4211), (577, 4217), (580, 4231), (581, 4241), (582, 4243), (583, 4253), (587, 4273), (588, 4283), (592, 4337), (593, 4339)]
private lemma vchunk_10 : verifyChunk 1988 300 nchunk_10 4340 593 = true := rfl
private def nchunk_11 : List (ℕ × ℕ) := [(595, 4357), (597, 4373), (601, 4421), (751, 5701)]
private lemma vchunk_11 : verifyChunk 4340 593 nchunk_11 5702 751 = true := rfl
private def nchunk_12 : List (ℕ × ℕ) := [(901, 7001)]
private lemma vchunk_12 : verifyChunk 5702 751 nchunk_12 7002 901 = true := rfl
private def nchunk_13 : List (ℕ × ℕ) := [(1051, 8389)]
private lemma vchunk_13 : verifyChunk 7002 901 nchunk_13 8390 1051 = true := rfl
private def nchunk_14 : List (ℕ × ℕ) := [(1201, 9739), (1291, 10589), (1316, 10831), (1317, 10837), (1320, 10859)]
private lemma vchunk_14 : verifyChunk 8390 1051 nchunk_14 10860 1320 = true := rfl
private def nchunk_15 : List (ℕ × ℕ) := [(1328, 10937), (1329, 10939), (1330, 10949), (1333, 10979), (1351, 11159), (1382, 11467), (1385, 11489), (1392, 11551), (1393, 11579), (1396, 11597), (1501, 12569)]
private lemma vchunk_15 : verifyChunk 10860 1320 nchunk_15 12570 1501 = true := rfl
private def nchunk_16 : List (ℕ × ℕ) := [(1651, 13997)]
private lemma vchunk_16 : verifyChunk 12570 1501 nchunk_16 13998 1651 = true := rfl
private def nchunk_17 : List (ℕ × ℕ) := [(1801, 15413)]
private lemma vchunk_17 : verifyChunk 13998 1651 nchunk_17 15414 1801 = true := rfl
private def nchunk_18 : List (ℕ × ℕ) := [(1951, 16921)]
private lemma vchunk_18 : verifyChunk 15414 1801 nchunk_18 16922 1951 = true := rfl
private def nchunk_19 : List (ℕ × ℕ) := [(2101, 18329)]
private lemma vchunk_19 : verifyChunk 16922 1951 nchunk_19 18330 2101 = true := rfl
private def nchunk_20 : List (ℕ × ℕ) := [(2251, 19913)]
private lemma vchunk_20 : verifyChunk 18330 2101 nchunk_20 19914 2251 = true := rfl
private def nchunk_21 : List (ℕ × ℕ) := [(2401, 21391)]
private lemma vchunk_21 : verifyChunk 19914 2251 nchunk_21 21392 2401 = true := rfl
private def nchunk_22 : List (ℕ × ℕ) := [(2551, 22853)]
private lemma vchunk_22 : verifyChunk 21392 2401 nchunk_22 22854 2551 = true := rfl
private def nchunk_23 : List (ℕ × ℕ) := [(2701, 24317)]
private lemma vchunk_23 : verifyChunk 22854 2551 nchunk_23 24318 2701 = true := rfl
private def nchunk_24 : List (ℕ × ℕ) := [(2851, 25919)]
private lemma vchunk_24 : verifyChunk 24318 2701 nchunk_24 25920 2851 = true := rfl
private def nchunk_25 : List (ℕ × ℕ) := [(2992, 27361), (2997, 27427), (3001, 27457), (3009, 27541)]
private lemma vchunk_25 : verifyChunk 25920 2851 nchunk_25 27542 3009 = true := rfl
private def nchunk_26 : List (ℕ × ℕ) := [(3151, 28949), (3210, 29573), (3215, 29629), (3220, 29671)]
private lemma vchunk_26 : verifyChunk 27542 3009 nchunk_26 29672 3220 = true := rfl
private def nchunk_27 : List (ℕ × ℕ) := [(3301, 30577)]
private lemma vchunk_27 : verifyChunk 29672 3220 nchunk_27 30578 3301 = true := rfl
private def nchunk_28 : List (ℕ × ℕ) := [(3451, 32173)]
private lemma vchunk_28 : verifyChunk 30578 3301 nchunk_28 32174 3451 = true := rfl
private def nchunk_29 : List (ℕ × ℕ) := [(3601, 33617)]
private lemma vchunk_29 : verifyChunk 32174 3451 nchunk_29 33618 3601 = true := rfl
private def nchunk_30 : List (ℕ × ℕ) := [(3751, 35171)]
private lemma vchunk_30 : verifyChunk 33618 3601 nchunk_30 35172 3751 = true := rfl
private def nchunk_31 : List (ℕ × ℕ) := [(3901, 36787)]
private lemma vchunk_31 : verifyChunk 35172 3751 nchunk_31 36788 3901 = true := rfl
private def nchunk_32 : List (ℕ × ℕ) := [(4051, 38377)]
private lemma vchunk_32 : verifyChunk 36788 3901 nchunk_32 38378 4051 = true := rfl
private def nchunk_33 : List (ℕ × ℕ) := [(4201, 39979)]
private lemma vchunk_33 : verifyChunk 38378 4051 nchunk_33 39980 4201 = true := rfl
private def nchunk_34 : List (ℕ × ℕ) := [(4351, 41609)]
private lemma vchunk_34 : verifyChunk 39980 4201 nchunk_34 41610 4351 = true := rfl
private def nchunk_35 : List (ℕ × ℕ) := [(4501, 43063)]
private lemma vchunk_35 : verifyChunk 41610 4351 nchunk_35 43064 4501 = true := rfl
private def nchunk_36 : List (ℕ × ℕ) := [(4651, 44753)]
private lemma vchunk_36 : verifyChunk 43064 4501 nchunk_36 44754 4651 = true := rfl
private def nchunk_37 : List (ℕ × ℕ) := [(4801, 46451)]
private lemma vchunk_37 : verifyChunk 44754 4651 nchunk_37 46452 4801 = true := rfl
private def nchunk_38 : List (ℕ × ℕ) := [(4951, 48073)]
private lemma vchunk_38 : verifyChunk 46452 4801 nchunk_38 48074 4951 = true := rfl
private def nchunk_39 : List (ℕ × ℕ) := [(5101, 49667)]
private lemma vchunk_39 : verifyChunk 48074 4951 nchunk_39 49668 5101 = true := rfl
private def nchunk_40 : List (ℕ × ℕ) := [(5251, 51341)]
private lemma vchunk_40 : verifyChunk 49668 5101 nchunk_40 51342 5251 = true := rfl
private def nchunk_41 : List (ℕ × ℕ) := [(5401, 52937)]
private lemma vchunk_41 : verifyChunk 51342 5251 nchunk_41 52938 5401 = true := rfl
private def nchunk_42 : List (ℕ × ℕ) := [(5551, 54547)]
private lemma vchunk_42 : verifyChunk 52938 5401 nchunk_42 54548 5551 = true := rfl
private def nchunk_43 : List (ℕ × ℕ) := [(5701, 56197)]
private lemma vchunk_43 : verifyChunk 54548 5551 nchunk_43 56198 5701 = true := rfl
private def nchunk_44 : List (ℕ × ℕ) := [(5851, 57751)]
private lemma vchunk_44 : verifyChunk 56198 5701 nchunk_44 57752 5851 = true := rfl
private def nchunk_45 : List (ℕ × ℕ) := [(6001, 59369)]
private lemma vchunk_45 : verifyChunk 57752 5851 nchunk_45 59370 6001 = true := rfl
private def nchunk_46 : List (ℕ × ℕ) := [(6151, 61051)]
private lemma vchunk_46 : verifyChunk 59370 6001 nchunk_46 61052 6151 = true := rfl
private def nchunk_47 : List (ℕ × ℕ) := [(6301, 62791)]
private lemma vchunk_47 : verifyChunk 61052 6151 nchunk_47 62792 6301 = true := rfl
private def nchunk_48 : List (ℕ × ℕ) := [(6451, 64483)]
private lemma vchunk_48 : verifyChunk 62792 6301 nchunk_48 64484 6451 = true := rfl
private def nchunk_49 : List (ℕ × ℕ) := [(6601, 66107)]
private lemma vchunk_49 : verifyChunk 64484 6451 nchunk_49 66108 6601 = true := rfl
private def nchunk_50 : List (ℕ × ℕ) := [(6751, 67777)]
private lemma vchunk_50 : verifyChunk 66108 6601 nchunk_50 67778 6751 = true := rfl
private def nchunk_51 : List (ℕ × ℕ) := [(6866, 69143), (6881, 69313), (6901, 69497), (6910, 69691)]
private lemma vchunk_51 : verifyChunk 67778 6751 nchunk_51 69692 6910 = true := rfl
private def nchunk_52 : List (ℕ × ℕ) := [(7051, 71233)]
private lemma vchunk_52 : verifyChunk 69692 6910 nchunk_52 71234 7051 = true := rfl
private def nchunk_53 : List (ℕ × ℕ) := [(7201, 72859)]
private lemma vchunk_53 : verifyChunk 71234 7051 nchunk_53 72860 7201 = true := rfl
private def nchunk_54 : List (ℕ × ℕ) := [(7288, 73847), (7301, 73999), (7312, 74131), (7351, 74527)]
private lemma vchunk_54 : verifyChunk 72860 7201 nchunk_54 74528 7351 = true := rfl

private lemma ccnt_0 : 0 = Nat.count Nat.Prime 0 := by simp
private lemma schunk_0 : 30 = Nat.count Nat.Prime 114 ∧ (∀ kp ∈ nchunk_0, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_0 0 0 114 30 ccnt_0 vchunk_0
private lemma ccnt_1 : 30 = Nat.count Nat.Prime 114 := schunk_0.1
private lemma schunk_1 : 60 = Nat.count Nat.Prime 282 ∧ (∀ kp ∈ nchunk_1, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_1 114 30 282 60 ccnt_1 vchunk_1
private lemma ccnt_2 : 60 = Nat.count Nat.Prime 282 := schunk_1.1
private lemma schunk_2 : 90 = Nat.count Nat.Prime 464 ∧ (∀ kp ∈ nchunk_2, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_2 282 60 464 90 ccnt_2 vchunk_2
private lemma ccnt_3 : 90 = Nat.count Nat.Prime 464 := schunk_2.1
private lemma schunk_3 : 120 = Nat.count Nat.Prime 660 ∧ (∀ kp ∈ nchunk_3, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_3 464 90 660 120 ccnt_3 vchunk_3
private lemma ccnt_4 : 120 = Nat.count Nat.Prime 660 := schunk_3.1
private lemma schunk_4 : 150 = Nat.count Nat.Prime 864 ∧ (∀ kp ∈ nchunk_4, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_4 660 120 864 150 ccnt_4 vchunk_4
private lemma ccnt_5 : 150 = Nat.count Nat.Prime 864 := schunk_4.1
private lemma schunk_5 : 180 = Nat.count Nat.Prime 1070 ∧ (∀ kp ∈ nchunk_5, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_5 864 150 1070 180 ccnt_5 vchunk_5
private lemma ccnt_6 : 180 = Nat.count Nat.Prime 1070 := schunk_5.1
private lemma schunk_6 : 210 = Nat.count Nat.Prime 1292 ∧ (∀ kp ∈ nchunk_6, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_6 1070 180 1292 210 ccnt_6 vchunk_6
private lemma ccnt_7 : 210 = Nat.count Nat.Prime 1292 := schunk_6.1
private lemma schunk_7 : 240 = Nat.count Nat.Prime 1512 ∧ (∀ kp ∈ nchunk_7, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_7 1292 210 1512 240 ccnt_7 vchunk_7
private lemma ccnt_8 : 240 = Nat.count Nat.Prime 1512 := schunk_7.1
private lemma schunk_8 : 270 = Nat.count Nat.Prime 1734 ∧ (∀ kp ∈ nchunk_8, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_8 1512 240 1734 270 ccnt_8 vchunk_8
private lemma ccnt_9 : 270 = Nat.count Nat.Prime 1734 := schunk_8.1
private lemma schunk_9 : 300 = Nat.count Nat.Prime 1988 ∧ (∀ kp ∈ nchunk_9, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_9 1734 270 1988 300 ccnt_9 vchunk_9
private lemma ccnt_10 : 300 = Nat.count Nat.Prime 1988 := schunk_9.1
private lemma schunk_10 : 593 = Nat.count Nat.Prime 4340 ∧ (∀ kp ∈ nchunk_10, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_10 1988 300 4340 593 ccnt_10 vchunk_10
private lemma ccnt_11 : 593 = Nat.count Nat.Prime 4340 := schunk_10.1
private lemma schunk_11 : 751 = Nat.count Nat.Prime 5702 ∧ (∀ kp ∈ nchunk_11, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_11 4340 593 5702 751 ccnt_11 vchunk_11
private lemma ccnt_12 : 751 = Nat.count Nat.Prime 5702 := schunk_11.1
private lemma schunk_12 : 901 = Nat.count Nat.Prime 7002 ∧ (∀ kp ∈ nchunk_12, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_12 5702 751 7002 901 ccnt_12 vchunk_12
private lemma ccnt_13 : 901 = Nat.count Nat.Prime 7002 := schunk_12.1
private lemma schunk_13 : 1051 = Nat.count Nat.Prime 8390 ∧ (∀ kp ∈ nchunk_13, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_13 7002 901 8390 1051 ccnt_13 vchunk_13
private lemma ccnt_14 : 1051 = Nat.count Nat.Prime 8390 := schunk_13.1
private lemma schunk_14 : 1320 = Nat.count Nat.Prime 10860 ∧ (∀ kp ∈ nchunk_14, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_14 8390 1051 10860 1320 ccnt_14 vchunk_14
private lemma ccnt_15 : 1320 = Nat.count Nat.Prime 10860 := schunk_14.1
private lemma schunk_15 : 1501 = Nat.count Nat.Prime 12570 ∧ (∀ kp ∈ nchunk_15, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_15 10860 1320 12570 1501 ccnt_15 vchunk_15
private lemma ccnt_16 : 1501 = Nat.count Nat.Prime 12570 := schunk_15.1
private lemma schunk_16 : 1651 = Nat.count Nat.Prime 13998 ∧ (∀ kp ∈ nchunk_16, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_16 12570 1501 13998 1651 ccnt_16 vchunk_16
private lemma ccnt_17 : 1651 = Nat.count Nat.Prime 13998 := schunk_16.1
private lemma schunk_17 : 1801 = Nat.count Nat.Prime 15414 ∧ (∀ kp ∈ nchunk_17, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_17 13998 1651 15414 1801 ccnt_17 vchunk_17
private lemma ccnt_18 : 1801 = Nat.count Nat.Prime 15414 := schunk_17.1
private lemma schunk_18 : 1951 = Nat.count Nat.Prime 16922 ∧ (∀ kp ∈ nchunk_18, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_18 15414 1801 16922 1951 ccnt_18 vchunk_18
private lemma ccnt_19 : 1951 = Nat.count Nat.Prime 16922 := schunk_18.1
private lemma schunk_19 : 2101 = Nat.count Nat.Prime 18330 ∧ (∀ kp ∈ nchunk_19, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_19 16922 1951 18330 2101 ccnt_19 vchunk_19
private lemma ccnt_20 : 2101 = Nat.count Nat.Prime 18330 := schunk_19.1
private lemma schunk_20 : 2251 = Nat.count Nat.Prime 19914 ∧ (∀ kp ∈ nchunk_20, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_20 18330 2101 19914 2251 ccnt_20 vchunk_20
private lemma ccnt_21 : 2251 = Nat.count Nat.Prime 19914 := schunk_20.1
private lemma schunk_21 : 2401 = Nat.count Nat.Prime 21392 ∧ (∀ kp ∈ nchunk_21, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_21 19914 2251 21392 2401 ccnt_21 vchunk_21
private lemma ccnt_22 : 2401 = Nat.count Nat.Prime 21392 := schunk_21.1
private lemma schunk_22 : 2551 = Nat.count Nat.Prime 22854 ∧ (∀ kp ∈ nchunk_22, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_22 21392 2401 22854 2551 ccnt_22 vchunk_22
private lemma ccnt_23 : 2551 = Nat.count Nat.Prime 22854 := schunk_22.1
private lemma schunk_23 : 2701 = Nat.count Nat.Prime 24318 ∧ (∀ kp ∈ nchunk_23, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_23 22854 2551 24318 2701 ccnt_23 vchunk_23
private lemma ccnt_24 : 2701 = Nat.count Nat.Prime 24318 := schunk_23.1
private lemma schunk_24 : 2851 = Nat.count Nat.Prime 25920 ∧ (∀ kp ∈ nchunk_24, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_24 24318 2701 25920 2851 ccnt_24 vchunk_24
private lemma ccnt_25 : 2851 = Nat.count Nat.Prime 25920 := schunk_24.1
private lemma schunk_25 : 3009 = Nat.count Nat.Prime 27542 ∧ (∀ kp ∈ nchunk_25, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_25 25920 2851 27542 3009 ccnt_25 vchunk_25
private lemma ccnt_26 : 3009 = Nat.count Nat.Prime 27542 := schunk_25.1
private lemma schunk_26 : 3220 = Nat.count Nat.Prime 29672 ∧ (∀ kp ∈ nchunk_26, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_26 27542 3009 29672 3220 ccnt_26 vchunk_26
private lemma ccnt_27 : 3220 = Nat.count Nat.Prime 29672 := schunk_26.1
private lemma schunk_27 : 3301 = Nat.count Nat.Prime 30578 ∧ (∀ kp ∈ nchunk_27, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_27 29672 3220 30578 3301 ccnt_27 vchunk_27
private lemma ccnt_28 : 3301 = Nat.count Nat.Prime 30578 := schunk_27.1
private lemma schunk_28 : 3451 = Nat.count Nat.Prime 32174 ∧ (∀ kp ∈ nchunk_28, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_28 30578 3301 32174 3451 ccnt_28 vchunk_28
private lemma ccnt_29 : 3451 = Nat.count Nat.Prime 32174 := schunk_28.1
private lemma schunk_29 : 3601 = Nat.count Nat.Prime 33618 ∧ (∀ kp ∈ nchunk_29, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_29 32174 3451 33618 3601 ccnt_29 vchunk_29
private lemma ccnt_30 : 3601 = Nat.count Nat.Prime 33618 := schunk_29.1
private lemma schunk_30 : 3751 = Nat.count Nat.Prime 35172 ∧ (∀ kp ∈ nchunk_30, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_30 33618 3601 35172 3751 ccnt_30 vchunk_30
private lemma ccnt_31 : 3751 = Nat.count Nat.Prime 35172 := schunk_30.1
private lemma schunk_31 : 3901 = Nat.count Nat.Prime 36788 ∧ (∀ kp ∈ nchunk_31, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_31 35172 3751 36788 3901 ccnt_31 vchunk_31
private lemma ccnt_32 : 3901 = Nat.count Nat.Prime 36788 := schunk_31.1
private lemma schunk_32 : 4051 = Nat.count Nat.Prime 38378 ∧ (∀ kp ∈ nchunk_32, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_32 36788 3901 38378 4051 ccnt_32 vchunk_32
private lemma ccnt_33 : 4051 = Nat.count Nat.Prime 38378 := schunk_32.1
private lemma schunk_33 : 4201 = Nat.count Nat.Prime 39980 ∧ (∀ kp ∈ nchunk_33, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_33 38378 4051 39980 4201 ccnt_33 vchunk_33
private lemma ccnt_34 : 4201 = Nat.count Nat.Prime 39980 := schunk_33.1
private lemma schunk_34 : 4351 = Nat.count Nat.Prime 41610 ∧ (∀ kp ∈ nchunk_34, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_34 39980 4201 41610 4351 ccnt_34 vchunk_34
private lemma ccnt_35 : 4351 = Nat.count Nat.Prime 41610 := schunk_34.1
private lemma schunk_35 : 4501 = Nat.count Nat.Prime 43064 ∧ (∀ kp ∈ nchunk_35, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_35 41610 4351 43064 4501 ccnt_35 vchunk_35
private lemma ccnt_36 : 4501 = Nat.count Nat.Prime 43064 := schunk_35.1
private lemma schunk_36 : 4651 = Nat.count Nat.Prime 44754 ∧ (∀ kp ∈ nchunk_36, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_36 43064 4501 44754 4651 ccnt_36 vchunk_36
private lemma ccnt_37 : 4651 = Nat.count Nat.Prime 44754 := schunk_36.1
private lemma schunk_37 : 4801 = Nat.count Nat.Prime 46452 ∧ (∀ kp ∈ nchunk_37, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_37 44754 4651 46452 4801 ccnt_37 vchunk_37
private lemma ccnt_38 : 4801 = Nat.count Nat.Prime 46452 := schunk_37.1
private lemma schunk_38 : 4951 = Nat.count Nat.Prime 48074 ∧ (∀ kp ∈ nchunk_38, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_38 46452 4801 48074 4951 ccnt_38 vchunk_38
private lemma ccnt_39 : 4951 = Nat.count Nat.Prime 48074 := schunk_38.1
private lemma schunk_39 : 5101 = Nat.count Nat.Prime 49668 ∧ (∀ kp ∈ nchunk_39, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_39 48074 4951 49668 5101 ccnt_39 vchunk_39
private lemma ccnt_40 : 5101 = Nat.count Nat.Prime 49668 := schunk_39.1
private lemma schunk_40 : 5251 = Nat.count Nat.Prime 51342 ∧ (∀ kp ∈ nchunk_40, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_40 49668 5101 51342 5251 ccnt_40 vchunk_40
private lemma ccnt_41 : 5251 = Nat.count Nat.Prime 51342 := schunk_40.1
private lemma schunk_41 : 5401 = Nat.count Nat.Prime 52938 ∧ (∀ kp ∈ nchunk_41, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_41 51342 5251 52938 5401 ccnt_41 vchunk_41
private lemma ccnt_42 : 5401 = Nat.count Nat.Prime 52938 := schunk_41.1
private lemma schunk_42 : 5551 = Nat.count Nat.Prime 54548 ∧ (∀ kp ∈ nchunk_42, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_42 52938 5401 54548 5551 ccnt_42 vchunk_42
private lemma ccnt_43 : 5551 = Nat.count Nat.Prime 54548 := schunk_42.1
private lemma schunk_43 : 5701 = Nat.count Nat.Prime 56198 ∧ (∀ kp ∈ nchunk_43, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_43 54548 5551 56198 5701 ccnt_43 vchunk_43
private lemma ccnt_44 : 5701 = Nat.count Nat.Prime 56198 := schunk_43.1
private lemma schunk_44 : 5851 = Nat.count Nat.Prime 57752 ∧ (∀ kp ∈ nchunk_44, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_44 56198 5701 57752 5851 ccnt_44 vchunk_44
private lemma ccnt_45 : 5851 = Nat.count Nat.Prime 57752 := schunk_44.1
private lemma schunk_45 : 6001 = Nat.count Nat.Prime 59370 ∧ (∀ kp ∈ nchunk_45, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_45 57752 5851 59370 6001 ccnt_45 vchunk_45
private lemma ccnt_46 : 6001 = Nat.count Nat.Prime 59370 := schunk_45.1
private lemma schunk_46 : 6151 = Nat.count Nat.Prime 61052 ∧ (∀ kp ∈ nchunk_46, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_46 59370 6001 61052 6151 ccnt_46 vchunk_46
private lemma ccnt_47 : 6151 = Nat.count Nat.Prime 61052 := schunk_46.1
private lemma schunk_47 : 6301 = Nat.count Nat.Prime 62792 ∧ (∀ kp ∈ nchunk_47, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_47 61052 6151 62792 6301 ccnt_47 vchunk_47
private lemma ccnt_48 : 6301 = Nat.count Nat.Prime 62792 := schunk_47.1
private lemma schunk_48 : 6451 = Nat.count Nat.Prime 64484 ∧ (∀ kp ∈ nchunk_48, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_48 62792 6301 64484 6451 ccnt_48 vchunk_48
private lemma ccnt_49 : 6451 = Nat.count Nat.Prime 64484 := schunk_48.1
private lemma schunk_49 : 6601 = Nat.count Nat.Prime 66108 ∧ (∀ kp ∈ nchunk_49, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_49 64484 6451 66108 6601 ccnt_49 vchunk_49
private lemma ccnt_50 : 6601 = Nat.count Nat.Prime 66108 := schunk_49.1
private lemma schunk_50 : 6751 = Nat.count Nat.Prime 67778 ∧ (∀ kp ∈ nchunk_50, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_50 66108 6601 67778 6751 ccnt_50 vchunk_50
private lemma ccnt_51 : 6751 = Nat.count Nat.Prime 67778 := schunk_50.1
private lemma schunk_51 : 6910 = Nat.count Nat.Prime 69692 ∧ (∀ kp ∈ nchunk_51, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_51 67778 6751 69692 6910 ccnt_51 vchunk_51
private lemma ccnt_52 : 6910 = Nat.count Nat.Prime 69692 := schunk_51.1
private lemma schunk_52 : 7051 = Nat.count Nat.Prime 71234 ∧ (∀ kp ∈ nchunk_52, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_52 69692 6910 71234 7051 ccnt_52 vchunk_52
private lemma ccnt_53 : 7051 = Nat.count Nat.Prime 71234 := schunk_52.1
private lemma schunk_53 : 7201 = Nat.count Nat.Prime 72860 ∧ (∀ kp ∈ nchunk_53, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_53 71234 7051 72860 7201 ccnt_53 vchunk_53
private lemma ccnt_54 : 7201 = Nat.count Nat.Prime 72860 := schunk_53.1
private lemma schunk_54 : 7351 = Nat.count Nat.Prime 74528 ∧ (∀ kp ∈ nchunk_54, 0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2) := verifyChunk_sound nchunk_54 72860 7201 74528 7351 ccnt_54 vchunk_54
private lemma ccnt_55 : 7351 = Nat.count Nat.Prime 74528 := schunk_54.1

private def allChunks : List (List (ℕ × ℕ)) :=
  [nchunk_0, nchunk_1, nchunk_2, nchunk_3, nchunk_4, nchunk_5, nchunk_6, nchunk_7, nchunk_8, nchunk_9, nchunk_10, nchunk_11, nchunk_12, nchunk_13, nchunk_14, nchunk_15, nchunk_16, nchunk_17, nchunk_18, nchunk_19, nchunk_20, nchunk_21, nchunk_22, nchunk_23, nchunk_24, nchunk_25, nchunk_26, nchunk_27, nchunk_28, nchunk_29, nchunk_30, nchunk_31, nchunk_32, nchunk_33, nchunk_34, nchunk_35, nchunk_36, nchunk_37, nchunk_38, nchunk_39, nchunk_40, nchunk_41, nchunk_42, nchunk_43, nchunk_44, nchunk_45, nchunk_46, nchunk_47, nchunk_48, nchunk_49, nchunk_50, nchunk_51, nchunk_52, nchunk_53, nchunk_54]

private lemma allChunks_sound : ∀ c ∈ allChunks, ∀ kp ∈ c,
    0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2 := by
  intro c hc kp hkp
  unfold allChunks at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_0.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_1.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_2.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_3.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_4.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_5.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_6.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_7.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_8.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_9.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_10.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_11.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_12.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_13.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_14.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_15.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_16.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_17.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_18.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_19.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_20.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_21.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_22.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_23.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_24.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_25.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_26.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_27.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_28.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_29.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_30.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_31.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_32.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_33.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_34.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_35.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_36.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_37.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_38.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_39.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_40.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_41.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_42.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_43.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_44.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_45.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_46.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_47.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_48.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_49.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_50.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_51.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_52.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_53.2 kp hkp
  rcases List.mem_cons.mp hc with rfl | hc
  · exact schunk_54.2 kp hkp
  cases hc

private def inNeeded (kp : ℕ × ℕ) : Bool :=
  allChunks.any (fun c => c.elem kp)

private lemma inNeeded_sound {kp : ℕ × ℕ} (h : inNeeded kp = true) :
    0 < kp.1 ∧ Nat.nth Nat.Prime (kp.1 - 1) = kp.2 := by
  unfold inNeeded at h
  rw [List.any_eq_true] at h
  obtain ⟨c, hc, hmem⟩ := h
  exact allChunks_sound c hc kp (List.mem_of_elem_eq_true hmem)

private def witnessChunks : List (List (ℕ × ℕ × ℕ × ℕ)) :=
[
  [(1, 1, 2, 2), (2, 5, 3, 11), (3, 5, 5, 11), (4, 5, 7, 11), (5, 2, 11, 3), (6, 2, 13, 3), (7, 38, 17, 163), (8, 16, 19, 53), (9, 40, 23, 173), (10, 12, 29, 37), (11, 13, 31, 41), (12, 1, 37, 2), (13, 11, 41, 31), (14, 1, 43, 2), (15, 11, 47, 31), (16, 4, 53, 7), (17, 35, 59, 149), (18, 38, 61, 163), (19, 35, 67, 149), (20, 35, 71, 149), (21, 38, 73, 163), (22, 35, 79, 149), (23, 35, 83, 149), (24, 36, 89, 151), (25, 31, 97, 127), (26, 31, 101, 127), (27, 33, 103, 137), (28, 33, 107, 137), (29, 36, 109, 151), (30, 36, 113, 151)],
  [(31, 25, 127, 97), (32, 25, 131, 97), (33, 2, 137, 3), (34, 25, 139, 97), (35, 4, 149, 7), (36, 3, 151, 5), (37, 4, 157, 7), (38, 6, 163, 13), (39, 6, 167, 13), (40, 8, 173, 19), (41, 222, 179, 1399), (42, 8, 181, 19), (43, 95, 191, 499), (44, 223, 193, 1409), (45, 99, 197, 523), (46, 98, 199, 521), (47, 95, 211, 499), (48, 88, 223, 457), (49, 222, 227, 1399), (50, 94, 229, 491), (51, 93, 233, 487), (52, 94, 239, 491), (53, 95, 241, 499), (54, 92, 251, 479), (55, 226, 257, 1429), (56, 88, 263, 457), (57, 83, 269, 431), (58, 92, 271, 479), (59, 225, 277, 1427), (60, 92, 281, 479)],
  [(61, 93, 283, 487), (62, 88, 293, 457), (63, 223, 307, 1409), (64, 80, 311, 409), (65, 91, 313, 467), (66, 84, 317, 433), (67, 75, 331, 379), (68, 74, 337, 373), (69, 71, 347, 353), (70, 223, 349, 1409), (71, 69, 353, 347), (72, 226, 359, 1429), (73, 71, 367, 353), (74, 1, 373, 2), (75, 67, 379, 331), (76, 1, 383, 2), (77, 67, 389, 331), (78, 2, 397, 3), (79, 226, 401, 1429), (80, 64, 409, 311), (81, 5, 419, 11), (82, 223, 421, 1409), (83, 57, 431, 269), (84, 4, 433, 7), (85, 5, 439, 11), (86, 4, 443, 7), (87, 5, 449, 11), (88, 6, 457, 13), (89, 57, 461, 269), (90, 4, 463, 7)],
  [(91, 65, 467, 313), (92, 54, 479, 251), (93, 9, 487, 23), (94, 8, 491, 19), (95, 11, 499, 31), (96, 12, 503, 37), (97, 11, 509, 31), (98, 22, 521, 79), (99, 15, 523, 47), (100, 574, 541, 4177), (101, 1291, 547, 10589), (102, 221, 557, 1381), (103, 221, 563, 1381), (104, 221, 569, 1381), (105, 587, 571, 4273), (106, 6866, 577, 69143), (107, 221, 587, 1381), (108, 221, 593, 1381), (109, 221, 599, 1381), (110, 582, 601, 4243), (111, 6881, 607, 69313), (112, 580, 613, 4231), (113, 581, 617, 4241), (114, 238, 619, 1493), (115, 581, 631, 4241), (116, 221, 641, 1381), (117, 575, 643, 4201), (118, 576, 647, 4211), (119, 1320, 653, 10859), (120, 1317, 659, 10837)],
  [(121, 238, 661, 1493), (122, 1316, 673, 10831), (123, 1329, 677, 10939), (124, 1330, 683, 10949), (125, 1330, 691, 10949), (126, 221, 701, 1381), (127, 218, 709, 1361), (128, 2992, 719, 27361), (129, 575, 727, 4201), (130, 1329, 733, 10939), (131, 577, 739, 4217), (132, 1328, 743, 10937), (133, 1328, 751, 10937), (134, 1333, 757, 10979), (135, 2997, 761, 27427), (136, 6910, 769, 69691), (137, 3009, 773, 27541), (138, 206, 787, 1277), (139, 207, 797, 1279), (140, 210, 809, 1291), (141, 208, 811, 1283), (142, 210, 821, 1291), (143, 208, 823, 1283), (144, 207, 827, 1279), (145, 206, 829, 1277), (146, 207, 839, 1279), (147, 205, 853, 1259), (148, 210, 857, 1291), (149, 208, 859, 1283), (150, 207, 863, 1279)],
  [(151, 205, 877, 1259), (152, 210, 881, 1291), (153, 208, 883, 1283), (154, 207, 887, 1279), (155, 199, 907, 1217), (156, 198, 911, 1213), (157, 199, 919, 1217), (158, 197, 929, 1201), (159, 194, 937, 1181), (160, 197, 941, 1201), (161, 197, 947, 1201), (162, 197, 953, 1201), (163, 190, 967, 1151), (164, 193, 971, 1171), (165, 193, 977, 1171), (166, 193, 983, 1171), (167, 190, 991, 1151), (168, 190, 997, 1151), (169, 581, 1009, 4241), (170, 191, 1013, 1153), (171, 191, 1019, 1153), (172, 190, 1021, 1151), (173, 191, 1031, 1153), (174, 190, 1033, 1151), (175, 190, 1039, 1151), (176, 191, 1049, 1153), (177, 190, 1051, 1151), (178, 191, 1061, 1153), (179, 190, 1063, 1151), (180, 190, 1069, 1151)],
  [(181, 182, 1087, 1091), (182, 181, 1091, 1087), (183, 593, 1093, 4339), (184, 191, 1097, 1153), (185, 191, 1103, 1153), (186, 191, 1109, 1153), (187, 595, 1117, 4357), (188, 592, 1123, 4337), (189, 597, 1129, 4373), (190, 163, 1151, 967), (191, 170, 1153, 1013), (192, 163, 1163, 967), (193, 3, 1171, 5), (194, 4, 1181, 7), (195, 4, 1187, 7), (196, 4, 1193, 7), (197, 5, 1201, 11), (198, 7, 1213, 17), (199, 6, 1217, 13), (200, 6, 1223, 13), (201, 6, 1229, 13), (202, 5, 1231, 11), (203, 5, 1237, 11), (204, 7, 1249, 17), (205, 8, 1259, 19), (206, 14, 1277, 43), (207, 13, 1279, 41), (208, 11, 1283, 31), (209, 11, 1289, 31), (210, 9, 1291, 23)],
  [(211, 9, 1297, 23), (212, 8, 1301, 19), (213, 7, 1303, 17), (214, 6, 1307, 13), (215, 8, 1319, 19), (216, 7, 1321, 17), (217, 7, 1327, 17), (218, 21, 1361, 73), (219, 21, 1367, 73), (220, 21, 1373, 73), (221, 23, 1381, 83), (222, 30, 1399, 113), (223, 42, 1409, 181), (224, 60, 1423, 281), (225, 46, 1427, 199), (226, 45, 1429, 197), (227, 42, 1433, 181), (228, 42, 1439, 181), (229, 45, 1447, 197), (230, 42, 1451, 181), (231, 30, 1453, 113), (232, 30, 1459, 113), (233, 45, 1471, 197), (234, 46, 1481, 199), (235, 45, 1483, 197), (236, 42, 1487, 181), (237, 30, 1489, 113), (238, 29, 1493, 109), (239, 29, 1499, 109), (240, 42, 1511, 181)],
  [(241, 46, 1523, 199), (242, 60, 1531, 281), (243, 567, 1543, 4127), (244, 574, 1549, 4177), (245, 61, 1553, 283), (246, 61, 1559, 283), (247, 1385, 1567, 11489), (248, 61, 1571, 283), (249, 587, 1579, 4273), (250, 61, 1583, 283), (251, 1382, 1597, 11467), (252, 1392, 1601, 11551), (253, 587, 1607, 4273), (254, 582, 1609, 4243), (255, 61, 1613, 283), (256, 61, 1619, 283), (257, 60, 1621, 281), (258, 60, 1627, 281), (259, 61, 1637, 283), (260, 3210, 1657, 29573), (261, 587, 1663, 4273), (262, 588, 1667, 4283), (263, 583, 1669, 4253), (264, 3210, 1693, 29573), (265, 567, 1697, 4127), (266, 1396, 1699, 11597), (267, 3215, 1709, 29629), (268, 3220, 1721, 29671), (269, 1396, 1723, 11597), (270, 7288, 1733, 73847)],
  [(271, 571, 1741, 4153), (272, 1396, 1747, 11597), (273, 567, 1753, 4127), (274, 574, 1759, 4177), (275, 573, 1777, 4159), (276, 566, 1783, 4111), (277, 1396, 1787, 11597), (278, 1393, 1789, 11579), (279, 7301, 1801, 73999), (280, 566, 1811, 4111), (281, 551, 1823, 4001), (282, 558, 1831, 4049), (283, 555, 1847, 4019), (284, 540, 1861, 3907), (285, 557, 1867, 4027), (286, 7301, 1871, 73999), (287, 553, 1873, 4007), (288, 550, 1877, 3989), (289, 551, 1879, 4001), (290, 7312, 1889, 74131), (291, 553, 1901, 4007), (292, 560, 1907, 4057), (293, 559, 1913, 4051), (294, 540, 1931, 3907), (295, 7351, 1933, 74527), (296, 542, 1949, 3917), (297, 557, 1951, 4027), (298, 534, 1973, 3851), (299, 545, 1979, 3929), (300, 534, 1987, 3851)]
]

private def checkChunkCover : ℕ → List (List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | _, [] => true
  | start, ch :: rest =>
    (ch.map Prod.fst == List.range' start 30) && checkChunkCover (start + 30) rest

private lemma checkChunkCover_sound :
    ∀ (chunks : List (List (ℕ × ℕ × ℕ × ℕ))) (start : ℕ),
      checkChunkCover start chunks = true →
      ∀ n, start ≤ n → n < start + 30 * chunks.length →
        ∃ ch ∈ chunks, ∃ w ∈ ch, w.1 = n
  | [], _, _, n, h1, h2 => by simp at h2; omega
  | ch :: rest, start, h, n, h1, h2 => by
    unfold checkChunkCover at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    by_cases hlt : n < start + 30
    · have hmem : n ∈ List.range' start 30 := List.mem_range'_1.mpr ⟨h1, hlt⟩
      rw [← h.1, List.mem_map] at hmem
      obtain ⟨w, hw, hwn⟩ := hmem
      exact ⟨ch, List.mem_cons_self .., w, hw, hwn⟩
    · simp only [List.length_cons] at h2
      obtain ⟨c, hc, w, hw, hwn⟩ :=
        checkChunkCover_sound rest (start + 30) h.2 n (by omega) (by omega)
      exact ⟨c, List.mem_cons_of_mem _ hc, w, hw, hwn⟩

private lemma witnessChunks_cover : checkChunkCover 1 witnessChunks = true := rfl

private lemma witnessChunks_len : witnessChunks.length = 10 := rfl

private lemma witnessChunks_valid :
    witnessChunks.all (fun ch => ch.all fun w =>
      0 < w.2.1 &&
      (w.2.2.2 + w.2.2.1) % (w.2.1 + w.1) == 0 &&
      inNeeded (w.1, w.2.2.1) &&
      inNeeded (w.2.1, w.2.2.2)) = true := rfl

end OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H1 := by
  intro n hn0 hn300
  obtain ⟨ch, hch_mem, ⟨n', m, pn, pm⟩, hw_mem, hwn⟩ :=
    OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.checkChunkCover_sound
      OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.witnessChunks 1
      OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.witnessChunks_cover n (by omega)
      (by rw [OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.witnessChunks_len]; omega)
  dsimp only at hwn
  subst hwn
  have hch_ok := List.all_eq_true.mp
    OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.witnessChunks_valid ch hch_mem
  have hval := List.all_eq_true.mp hch_ok (n', m, pn, pm) hw_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
  rcases hval with ⟨⟨⟨hm0, hmod⟩, hpn_in⟩, hpm_in⟩
  have hpn := (OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.inNeeded_sound hpn_in).2
  have hpm := (OMA.P_OeisA247824_conjecture_1_R1_H1_R1_H1.inNeeded_sound hpm_in).2
  refine ⟨m, hm0, ?_⟩
  rw [hpm, hpn]
  exact Nat.dvd_of_mod_eq_zero hmod
