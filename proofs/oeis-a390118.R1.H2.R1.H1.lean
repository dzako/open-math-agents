import OMAReductions.R_oeis_a390118_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a390118.R1.H2.R1.H1: an explicit prime p with m n + 1 = p^2 and 0 < m ≤ (n+5)(n-1),
-- for each 300 < n ≤ 400 (norm_num).

theorem OMA.solution : OMA.R_oeis_a390118_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a390118_R1_H2_R1.H1
  intro n h1 h2 _
  interval_cases n
  · exact ⟨1200, 601, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2724, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1216, 607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9576, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1224, 613, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1232, 617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11208, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11256, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 157, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11400, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨672, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1280, 641, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1296, 647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1104, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1308, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1304, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨240, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1320, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8340, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨216, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1344, 673, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨336, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨152, 227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨408, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5496, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨348, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12480, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22320, 2791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨180, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨165, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35280, 3529, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨352, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨912, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨160, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨360, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1440, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23088, 2887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3264, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨160, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨528, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨368, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1464, 733, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5976, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨168, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨210, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨144, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨380, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1512, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨680, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨384, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6120, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨456, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1548, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨480, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13992, 2333, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨176, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1572, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1008, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14280, 2381, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨396, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
