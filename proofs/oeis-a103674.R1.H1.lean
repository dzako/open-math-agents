import OMAReductions.R_oeis_a103674_R1

namespace OMA.P_oeis_a103674_R1_H1

private lemma digits_two_suffix : ∀ k r q : ℕ, r < 2 ^ k → 0 < q →
    ∃ pre : List ℕ, Nat.digits 2 (r + 2 ^ k * q) = pre ++ Nat.digits 2 q
  | 0, r, q, hr, _ => by
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; exact ⟨[], by simp⟩
  | k + 1, r, q, hr, hq => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have heq : r + 2 ^ (k + 1) * q = r % 2 + 2 * (r / 2 + 2 ^ k * q) := by rw [hpow, mul_assoc]; omega
    have hne : r / 2 + 2 ^ k * q ≠ 0 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have : 1 ≤ 2 ^ k * q := Nat.mul_pos (by omega) hq
      omega
    rw [heq, Nat.digits_add 2 (by omega) (r % 2) (r / 2 + 2 ^ k * q) (by omega) (Or.inr hne)]
    obtain ⟨pre, hpre⟩ := digits_two_suffix k (r / 2) q (by omega) hq
    exact ⟨(r % 2) :: pre, by simp [hpre]⟩

private lemma digits_two_720_prefix (q : ℕ) :
    ∃ suf : List ℕ, Nat.digits 2 (720 + 1024 * q) = Nat.digits 2 720 ++ suf := by
  by_cases hq : q = 0
  · subst hq; exact ⟨[], by simp⟩
  · have h720 : Nat.digits 2 720 = [0, 0, 0, 0, 1, 0, 1, 1, 0, 1] := by decide
    rw [h720]
    refine ⟨Nat.digits 2 q, ?_⟩
    have h1 : 720 + 1024 * q = 0 + 2 * (360 + 512 * q) := by omega
    have h2 : 360 + 512 * q = 0 + 2 * (180 + 256 * q) := by omega
    have h3 : 180 + 256 * q = 0 + 2 * (90 + 128 * q) := by omega
    have h4 : 90 + 128 * q = 0 + 2 * (45 + 64 * q) := by omega
    have h5 : 45 + 64 * q = 1 + 2 * (22 + 32 * q) := by omega
    have h6 : 22 + 32 * q = 0 + 2 * (11 + 16 * q) := by omega
    have h7 : 11 + 16 * q = 1 + 2 * (5 + 8 * q) := by omega
    have h8 : 5 + 8 * q = 1 + 2 * (2 + 4 * q) := by omega
    have h9 : 2 + 4 * q = 0 + 2 * (1 + 2 * q) := by omega
    rw [h1, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h2, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h3, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h4, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h5, Nat.digits_add 2 (by omega) 1 _ (by omega) (Or.inr (by omega))]
    rw [h6, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [h7, Nat.digits_add 2 (by omega) 1 _ (by omega) (Or.inr (by omega))]
    rw [h8, Nat.digits_add 2 (by omega) 1 _ (by omega) (Or.inr (by omega))]
    rw [h9, Nat.digits_add 2 (by omega) 0 _ (by omega) (Or.inr (by omega))]
    rw [Nat.digits_add 2 (by omega) 1 q (by omega) (Or.inr hq)]
    rfl

private lemma infix_720_of_shift {m k : ℕ} (h : (m >>> k) % 1024 = 720) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 m).reverse := by
  rw [Nat.shiftRight_eq_div_pow] at h
  have hqpos : 0 < m / 2 ^ k := by have := Nat.mod_add_div (m / 2 ^ k) 1024; omega
  have hm : m = m % 2 ^ k + 2 ^ k * (m / 2 ^ k) := (Nat.mod_add_div m (2 ^ k)).symm
  obtain ⟨pre, hpre⟩ := digits_two_suffix k (m % 2 ^ k) (m / 2 ^ k) (Nat.mod_lt m (by positivity)) hqpos
  have hdiv : m / 2 ^ k = 720 + 1024 * ((m / 2 ^ k) / 1024) := by omega
  obtain ⟨suf, hsuf⟩ := digits_two_720_prefix ((m / 2 ^ k) / 1024)
  have hinf : Nat.digits 2 720 <:+: Nat.digits 2 m := by
    refine ⟨pre, suf, ?_⟩
    rw [hm, hpre, hdiv, hsuf]
    simp [List.append_assoc]
  exact List.reverse_infix.mpr hinf

private def checkStep (n f : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => decide ((f >>> k) % 1024 = 720) && checkStep (n + 1) ((n + 1) * f) ks

private lemma checkStep_sound : ∀ (W : List ℕ) (lo n : ℕ),
    lo ≤ n → n < lo + W.length → checkStep lo (Nat.factorial lo) W = true →
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse
  | [], _, _, h1, h2, _ => by simp at h2; omega
  | k :: ks, lo, n, h1, h2, hchk => by
    unfold checkStep at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases heq : n = lo
    · subst heq
      exact infix_720_of_shift hchk.1
    · have hfact : (lo + 1) * Nat.factorial lo = Nat.factorial (lo + 1) := rfl
      rw [hfact] at hchk
      exact checkStep_sound ks (lo + 1) n (by omega) (by simp at h2; omega) hchk.2

private def w803 : List ℕ := [1452, 1303, 1420, 927, 1198, 4636, 1049, 1502, 2220, 3119, 2068, 830, 1168, 2684, 1376, 3044, 1771, 2032, 1510, 1969, 1105, 1205, 1465, 942, 893, 1483, 4074, 1225, 1107, 1215, 3185, 1961, 857, 1570, 1613, 1082, 1228, 1156, 2131, 2081, 6515, 923, 1695, 1093, 949, 1158, 917, 1399, 1040, 2004]
set_option maxRecDepth 8000 in
private lemma chk803 : checkStep 803 (Nat.factorial 803) w803 = true := by rfl
private def w853 : List ℕ := [843, 3010, 2541, 1596, 1155, 1509, 2401, 3384, 1747, 4761, 2052, 856, 1084, 1016, 1788, 1661, 3773, 991, 1701, 3736, 2445, 3309, 2143, 1111, 939, 867, 2293, 1368, 2537, 872, 919, 1643, 3144, 875, 897, 1848, 889, 2694, 1177, 3096, 1111, 1465, 3753, 2323, 1413, 2389, 1607, 892, 2152, 4631]
set_option maxRecDepth 8000 in
private lemma chk853 : checkStep 853 (Nat.factorial 853) w853 = true := by rfl
private def w903 : List ℕ := [3845, 1062, 1176, 1276, 1581, 1360, 3609, 1601, 2959, 904, 983, 1247, 1776, 1189, 2513, 2950, 2246, 3401, 4123, 1093, 4516, 1053, 1502, 955, 3345, 2303, 1457, 2282, 2806, 2787, 1550, 2829, 1078, 2875, 1475, 1135, 2827, 3992, 1279, 1444, 1522, 5490, 3215, 936, 1700, 3309, 2617, 1246, 982, 942]
set_option maxRecDepth 8000 in
private lemma chk903 : checkStep 903 (Nat.factorial 903) w903 = true := by rfl
private def w953 : List ℕ := [2035, 1796, 1241, 1829, 1030, 1410, 1601, 1166, 1110, 1592, 1181, 955, 2483, 1181, 2591, 959, 1208, 1116, 1950, 993, 1910, 1203, 1921, 1350, 1673, 1463, 3487, 1141, 2816, 5363, 988, 1216, 3185, 7014, 2676, 2121, 1017, 1034, 988, 2876, 2982, 1931, 984, 1604, 1309, 2370, 2536, 1121, 2356, 1092]
set_option maxRecDepth 8000 in
private lemma chk953 : checkStep 953 (Nat.factorial 953) w953 = true := by rfl
private def w1003 : List ℕ := [1011, 1004, 1220, 1498, 1540, 2048, 1738, 1129, 1182, 1503, 4414, 1450, 1422, 2536, 2593, 1074, 1224, 3868, 1737, 2480, 1371, 1381, 3205, 1053, 1025, 2701, 2850, 2162, 1234, 2319, 1044, 1122, 4921, 1504, 1354, 2076, 1704, 3515, 1218, 3329, 4378, 4343, 2378, 1852, 1685, 2352, 2523, 1400, 3768, 1323]
set_option maxRecDepth 8000 in
private lemma chk1003 : checkStep 1003 (Nat.factorial 1003) w1003 = true := by rfl
private def w1053 : List ℕ := [2238, 1139, 1539, 1260, 4006, 1091, 1276, 1734, 2936, 1054, 1480, 3053, 1356, 2347, 2018, 3205, 1261, 1399, 1218, 1260, 1201, 4954, 1226, 1710, 1577, 1490, 1089, 3074, 1072, 2818, 2381, 1075, 1497, 2078, 3867, 1207, 1461, 1644, 1282, 1530, 4015, 3518, 2220, 1184, 2114, 2028, 1652, 1485, 2756, 1486]
set_option maxRecDepth 8000 in
private lemma chk1053 : checkStep 1053 (Nat.factorial 1053) w1053 = true := by rfl
private def w1103 : List ℕ := [1857, 2934, 2630, 1396, 1395, 1898, 4174, 1535, 1866, 2253, 2664, 1128, 2114, 1794, 4480, 4553, 1710, 1113, 1457, 3425, 3239, 4582, 3085, 4934, 2052, 1485, 1288, 1594, 1314, 3809, 2765, 1440, 2244, 1168, 1204, 2405, 3070, 1857, 1882, 1521, 1351, 3195, 1135, 1345, 1252, 1197, 3287, 2776, 1289, 1722]
set_option maxRecDepth 8000 in
private lemma chk1103 : checkStep 1103 (Nat.factorial 1103) w1103 = true := by rfl
private def w1153 : List ℕ := [2152, 4948, 1369, 5316, 1351, 1366, 2502, 1687, 2611, 1752, 1471, 2155, 1487, 1612, 2131, 1624, 4268, 1380, 4754, 1351, 2885, 1386, 1203, 4658, 1208, 2643, 3178, 6378, 1799, 5390, 1490, 2151, 1386, 1922, 1262, 2059, 1636, 2019, 2120, 1698, 1337, 1185, 1815, 2827, 4201, 3675, 2032, 2446, 2270, 1527]
set_option maxRecDepth 8000 in
private lemma chk1153 : checkStep 1153 (Nat.factorial 1153) w1153 = true := by rfl
private def w1203 : List ℕ := [1218, 1883, 1315, 3443, 1196, 1290, 1364, 1502, 2858, 3317, 2317, 2988, 1637, 1418, 1703, 2010, 1749, 3237, 1455, 2242, 2138, 1852, 2386, 1502, 2027, 1807, 2534, 2205, 1368, 2022, 1235, 2208, 1420, 1587, 1868, 4589, 2874, 2220, 3128, 2366, 2769, 1377, 1888, 2384, 2049, 1240, 1916, 1504, 2248, 3168]
set_option maxRecDepth 8000 in
private lemma chk1203 : checkStep 1203 (Nat.factorial 1203) w1203 = true := by rfl
private def w1253 : List ℕ := [1620, 2055, 2080, 1575, 1591, 2923, 5095, 3213, 1812, 1307, 3939, 1491, 3999, 3271, 1590, 1429, 2187, 1326, 1958, 1975, 3146, 1368, 1561, 1492, 1987, 4125, 3559, 3433, 1554, 5753, 1289, 1649, 2309, 1581, 1441, 1541, 1726, 1630, 1490, 2032, 2328, 1565, 2891, 2683, 1366, 1780, 2703, 1894, 4216, 3840]
set_option maxRecDepth 8000 in
private lemma chk1253 : checkStep 1253 (Nat.factorial 1253) w1253 = true := by rfl
private def w1303 : List ℕ := [1506, 2088, 1623, 1810, 2758, 2150, 1885, 1349, 2708, 3620, 1752, 3788, 2661, 2446, 3442, 2929, 1309, 3907, 1337, 1328, 3386, 1545, 2442, 1486, 2337, 1435, 1818, 2832, 3055, 1396, 1548, 1693, 1455, 2678, 1421, 1476, 2164, 4350, 1757, 1404, 1339, 5028, 4770, 1453, 1876, 1376, 1767, 2157, 2288, 4133]
set_option maxRecDepth 8000 in
private lemma chk1303 : checkStep 1303 (Nat.factorial 1303) w1303 = true := by rfl
private def w1353 : List ℕ := [3670, 1772, 5486, 1347, 6677, 4809, 1668, 2766, 2128, 3305, 1899, 1820, 4374, 1607, 2407, 1378, 1704, 1495, 2645, 2519, 1362, 1523, 2124, 4836, 2772, 1811, 3401, 2588, 1746, 1452, 2355, 1543, 1469, 1938, 1461, 3597, 2257, 3299, 1908, 2213, 2385, 1951, 4140, 1610, 5849, 1479, 3824, 1755, 2033, 1725]
set_option maxRecDepth 8000 in
private lemma chk1353 : checkStep 1353 (Nat.factorial 1353) w1353 = true := by rfl
private def w1403 : List ℕ := [2607, 1629, 4744, 4532, 1846, 2524, 1460, 2257, 1439, 1505, 1463, 1673, 6844, 1863, 2307, 2916, 1449, 1925, 1705, 3153, 3496, 5055, 2025, 1818, 2422, 1659, 1740, 3366, 1641, 4396, 1482, 1521, 1812, 1747, 1524, 4542, 2786, 2275, 5326, 1926, 2328, 1780, 1498, 2412, 3396, 2895, 2717, 1552, 2523, 1442]
set_option maxRecDepth 8000 in
private lemma chk1403 : checkStep 1403 (Nat.factorial 1403) w1403 = true := by rfl
private def w1453 : List ℕ := [1585, 1569, 4133, 3146, 2070, 4488, 1484, 4061, 4869, 4649, 3137, 1966, 1568, 2148, 2249, 2074, 1647, 1663, 1498, 1898, 3294, 2816, 1817, 3108, 1987, 5031, 1487, 2644, 3204, 2726, 2242, 4099, 1810, 1989, 2052, 1831, 1764, 1546, 1944, 2191, 1482, 2741, 4623, 1519, 1778, 2656, 1520, 1646]
set_option maxRecDepth 8000 in
private lemma chk1453 : checkStep 1453 (Nat.factorial 1453) w1453 = true := by rfl

private lemma solve_step {lo n : ℕ} {W : List ℕ}
    (h1 : lo ≤ n) (h2 : n < lo + W.length) (hchk : checkStep lo (Nat.factorial lo) W = true) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse :=
  checkStep_sound W lo n h1 h2 hchk

end OMA.P_oeis_a103674_R1_H1

theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := by
  intro n h802 hle
  by_cases h_1153 : n < 1153
  ·
    by_cases h_953 : n < 953
    ·
      by_cases h_853 : n < 853
      ·
        exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w803.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk803
      ·
        by_cases h_903 : n < 903
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w853.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk853
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w903.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk903
    ·
      by_cases h_1053 : n < 1053
      ·
        by_cases h_1003 : n < 1003
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w953.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk953
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1003.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1003
      ·
        by_cases h_1103 : n < 1103
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1053.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1053
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1103.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1103
  ·
    by_cases h_1303 : n < 1303
    ·
      by_cases h_1203 : n < 1203
      ·
        exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1153.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1153
      ·
        by_cases h_1253 : n < 1253
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1203.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1203
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1253.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1253
    ·
      by_cases h_1403 : n < 1403
      ·
        by_cases h_1353 : n < 1353
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1303.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1303
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1353.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1353
      ·
        by_cases h_1453 : n < 1453
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1403.length = 50 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1403
        ·
          exact OMA.P_oeis_a103674_R1_H1.solve_step (by omega) (by have : OMA.P_oeis_a103674_R1_H1.w1453.length = 48 := rfl; omega) OMA.P_oeis_a103674_R1_H1.chk1453
