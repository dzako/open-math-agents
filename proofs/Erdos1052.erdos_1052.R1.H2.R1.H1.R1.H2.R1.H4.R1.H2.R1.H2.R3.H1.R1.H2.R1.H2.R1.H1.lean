import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1
/- References:
AlfredMelson, successor-factor rules and abundance tail, 2026, https://github.com/lefttosolve2/open-math-agents/pull/42452
CodeWhale44, bounded multiplier cover, 2026, https://github.com/lefttosolve2/open-math-agents/pull/71475
JinhyeokYun, compulsory fourth supplier reduction, 2026, https://github.com/lefttosolve2/open-math-agents/pull/125634
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
  (source_rules upper_tail balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1
  (cover)

namespace Erdos1052FourthSupplier

private def candidates : List ℕ :=
  [3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 5323, 5503, 8191, 9811, 16381,
    30271, 58321, 78487, 82903, 117127, 131071]

private def exceptional : List ℕ := [3, 5, 7, 31, 61]

private def support : List ℕ :=
  2 :: 11 :: candidates.filter (fun q => decide (q ∉ exceptional))

/- Each row records a possible successor k and a proper divisor of k-1.
   A zero witness marks a row discharged by a different test. -/
private def rows : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (4, 0), (8, 0), (11, 0), (16, 3), (22, 3), (32, 0),
   (43, 0), (44, 0), (64, 3), (86, 5), (88, 3), (121, 0), (127, 0), (128, 0),
   (172, 3), (176, 5), (223, 0), (241, 0), (242, 0), (254, 11), (256, 3), (344, 7),
   (352, 3), (446, 5), (473, 0), (482, 13), (484, 3), (508, 3), (512, 7), (688, 3),
   (704, 19), (892, 3), (946, 3), (964, 3), (967, 0), (968, 0), (1016, 5), (1024, 3),
   (1331, 0), (1376, 5), (1397, 0), (1408, 3), (1784, 0), (1849, 0), (1892, 31), (1928, 41),
   (1934, 0), (1936, 3), (2032, 3), (2048, 23), (2453, 0), (2651, 0), (2662, 3), (2752, 3),
   (2794, 3), (2816, 5), (3568, 3), (3698, 0), (3784, 3), (3856, 3), (3868, 3), (3872, 7),
   (4064, 17), (4096, 3), (4906, 3), (5203, 0), (5302, 3), (5323, 0), (5324, 0), (5461, 0),
   (5503, 0), (5504, 0), (5588, 37), (5632, 3), (7136, 5), (7396, 3), (7568, 7), (7712, 11),
   (7736, 5), (7744, 3), (8128, 3), (8191, 0), (8192, 0), (9589, 0), (9811, 0), (9812, 0),
   (10363, 0), (10406, 5), (10604, 23), (10637, 0), (10646, 5), (10648, 3), (10922, 67), (11006, 5),
   (11008, 3), (11176, 3), (11264, 7), (14272, 3), (14641, 0), (14792, 7), (15136, 3), (15367, 0),
   (15424, 3), (15472, 3), (15488, 17), (16129, 0), (16256, 5), (16381, 0), (16382, 0), (16384, 3),
   (19178, 127), (19622, 7), (19624, 3), (20339, 0), (20726, 5), (20812, 3), (21208, 3), (21274, 3),
   (21292, 3), (21296, 5), (21844, 3), (22012, 3), (22016, 5), (22352, 7), (22528, 3), (26983, 0),
   (28321, 0), (28544, 17), (29161, 0), (29282, 7), (29584, 3), (30271, 0), (30272, 0), (30607, 0),
   (30734, 73), (30848, 109), (30944, 11), (30976, 3), (32258, 0), (32512, 3), (32762, 181), (32764, 3),
   (32768, 7), (38356, 3), (39244, 3), (39248, 13), (40678, 3), (41452, 3), (41581, 0), (41624, 107),
   (42416, 5), (42548, 157), (42584, 97), (42592, 3), (43688, 7), (44024, 7), (44032, 3), (44704, 3),
   (45056, 5), (49729, 0), (53743, 0), (53966, 5), (56642, 13), (57088, 3), (57233, 0), (58081, 0),
   (58321, 0), (58322, 0), (58553, 0), (58564, 3), (59168, 0), (60071, 0), (60533, 0), (60542, 13),
   (60544, 3), (61214, 41), (61468, 3), (61696, 3), (61888, 3), (61952, 41), (64516, 3), (65024, 7),
   (65524, 3), (65528, 7), (65536, 3), (76712, 41), (78487, 0), (78488, 0), (78496, 3), (79507, 0),
   (81356, 5), (82903, 0), (82904, 0), (83162, 13), (83248, 3), (84832, 3), (85096, 3), (85168, 3),
   (85184, 7), (87376, 3), (88048, 3), (88064, 83), (89408, 29), (90101, 0), (90112, 3), (99458, 271),
   (105479, 0), (107486, 5), (107921, 0), (107932, 3), (113284, 3), (113993, 0), (114176, 5), (114466, 3),
   (116162, 17), (116642, 7), (116644, 3), (117007, 0), (117106, 3), (117127, 0), (117128, 0), (118336, 3),
   (120142, 3), (121066, 3), (121084, 3), (121088, 19), (122428, 3), (122809, 0), (122936, 5), (123392, 163),
   (123776, 5), (123904, 3), (129032, 7), (130048, 3), (131048, 7), (131056, 3), (131071, 0), (131072, 0),
   (153424, 3), (156974, 79), (156976, 3), (156992, 37), (159014, 0), (161051, 0), (162712, 3), (165806, 5),
   (165808, 3), (166324, 3), (166496, 5), (169037, 0), (169664, 13), (170192, 7), (170336, 5), (170368, 3),
   (174752, 37), (176096, 5), (176128, 3), (177419, 0), (178816, 3), (180191, 0), (180202, 3), (180224, 229),
   (198916, 3)]

private def values : List ℕ := rows.map Prod.fst

set_option maxRecDepth 8000 in
private theorem values_closed :
    (support.all fun q => values.all fun k =>
      decide (200001 ≤ k*q) || values.contains (k*q)) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem row_certificate :
    (rows.all fun (k,d) => decide
       (¬ 2 ∣ k ∨ k ≤ 2 ∨ k-1 ∈ candidates ∨ k = 1784 ∨ k = 1934 ∨
        43*43 ∣ k ∨ 127*127 ∣ k ∨ (1 < d ∧ d < k-1 ∧ d ∣ k-1))) = true := by
  decide +kernel

private theorem small_candidates {P : Finset ℕ} {a b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h223 : 223 ∈ P) (ha : a%4=2) (hb : b%4=2)
    (E : (2^a+1)*(1+11^b)*∏ p ∈ P,(p+1) = 2^(a+1)*11^b*∏ p ∈ P,p)
    (no1783 : 1783 ∉ P) (no1933 : 1933 ∉ P) :
    ∀ p ∈ P, p < 200000 → p ∈ candidates := by
  have rules := source_rules hP E ha hb
  obtain ⟨_, _, unique, _, _, square, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    by_cases special : p = 5 ∨ p = 61 ∨ p = 223
    · rcases special with rfl | rfl | rfl <;> decide
    obtain ⟨pp, p2⟩ := hP p hp
    have allowed (q : ℕ) (qp : q.Prime) (qd : q ∣ p+1) : q ∈ support := by
      by_cases q2 : q = 2
      · subst q
        exact List.mem_cons_self
      by_cases q11 : q = 11
      · subst q
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have ⟨hq, ⟨r3, r31, n5, n61⟩, _⟩ := rules p hp q qp q2 q11 qd
      have qlt : q < p := by
        have := two_mul_le qp q2 pp p2 qd
        have := qp.two_le
        omega
      have n3 : q ≠ 3 := fun eq => special (Or.inl (r3 eq))
      have n31 : q ≠ 31 := fun eq => special (Or.inr (Or.inl (r31 eq)))
      have n7 : q ≠ 7 := by
        rintro rfl
        exact special (Or.inr (Or.inr
          (unique 7 (by decide) (by decide) (by decide) p hp 223 h223 qd (by decide))))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨ih q qlt hq (qlt.trans hlt), by
          simp [exceptional, n3, n5, n7, n31, n61]⟩))
    have kMem : p+1 ∈ values :=
      cover support values 200001 (by decide) values_closed (p+1) (by omega) (by omega) allowed
    obtain ⟨⟨k,d⟩, hrow, hk⟩ := List.mem_map.mp kMem
    change k = p+1 at hk
    subst k
    have row := of_decide_eq_true (List.all_eq_true.mp row_certificate (p+1,d) hrow)
    change ¬2 ∣ p+1 ∨ p+1 ≤ 2 ∨ p+1-1 ∈ candidates ∨ p+1=1784 ∨ p+1=1934 ∨
      43*43∣p+1 ∨ 127*127∣p+1 ∨ (1<d ∧ d<p+1-1 ∧ d∣p+1-1) at row
    simp only [Nat.add_sub_cancel] at row
    rcases row with odd | tiny | mem | e1783 | e1933 | d43 | d127 | ⟨d1, dp, dd⟩
    · exact (odd (even_iff_two_dvd.mp ((pp.odd_of_ne_two p2).add_odd odd_one))).elim
    · have := pp.two_le
      omega
    · exact mem
    · have eq : p = 1783 := by omega
      exact (no1783 (eq ▸ hp)).elim
    · have eq : p = 1933 := by omega
      exact (no1933 (eq ▸ hp)).elim
    · exact (square 43 (by decide) (by decide) (by decide) p hp d43).elim
    · exact (square 127 (by decide) (by decide) (by decide) p hp d127).elim
    · rcases (Nat.dvd_prime pp).mp dd with eq | eq <;> omega

private theorem bound :
    (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6) *
      ((∏ p ∈ candidates.toFinset, (1+1/(p:ℚ))) *
       (((200001:ℚ)/199999)^candidates.length *
        (((200001:ℚ)/199997)^5 * ((11:ℚ)^5/(11^5-5))))) < 2 := by
  rw [List.prod_toFinset _ (by decide : candidates.Nodup)]
  norm_num [candidates, List.prod_cons]

end Erdos1052FourthSupplier

open Erdos1052FourthSupplier in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro P a b hP _ _ h223 a20 b6 ha hb E
  by_contra absent
  push_neg at absent
  have small := small_candidates hP h223 ha hb E absent.1 absent.2
  have rules := source_rules hP E ha hb
  obtain ⟨_, _, unique, _⟩ :=
    facts hP (prime_dvd_prime_pow (z:=11) (e:=b) (by decide)) E
  let W : ℕ → ℚ := fun p => 1+1/(p:ℚ)
  have W_nonneg (p : ℕ) : 0 ≤ W p := by dsimp [W]; positivity
  have W_one (p : ℕ) : 1 ≤ W p := by
    dsimp [W]
    exact le_add_of_nonneg_right (by positivity)
  have head_bound :
      ∏ p ∈ P.filter (fun p => p ∈ candidates), W p ≤ ∏ p ∈ candidates.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => W_nonneg p) (fun p _ _ => W_one p)
  have tail := upper_tail (P:=P) (X:=candidates) (N:=200000) (J:=5) (by decide) (by decide) hP
    (fun q hq h2 h11 p hp hd => (rules p hp q hq h2 h11 hd).1)
    (fun q hq h2 h11 => unique q hq h2 (by simpa using h11)) small
  have tail_bound : ∏ p ∈ P.filter (fun p => p ∉ candidates), W p ≤
      ((200001:ℚ)/199999)^candidates.length *
        (((200001:ℚ)/199997)^5*((11:ℚ)^5/(11^5-5))) := by
    convert tail using 1 <;> norm_num [W]
  have aCap : 1/(2:ℚ)^a ≤ 1/2^20 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) a20)
  have bCap : 1/(11:ℚ)^b ≤ 1/11^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) b6)
  have seeds := mul_le_mul (add_le_add_right aCap 1) (add_le_add_right bCap 1)
    (by positivity : (0:ℚ) ≤ 1+1/11^b) (by norm_num : (0:ℚ) ≤ 1+1/2^20)
  have bal := balance_q hP E
  change (1+1/(2:ℚ)^a)*(1+1/(11:ℚ)^b)*(∏ p ∈ P, W p) = 2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ candidates) W] at bal
  have total := mul_le_mul seeds
    (mul_le_mul head_bound tail_bound (Finset.prod_nonneg fun p _ => W_nonneg p)
      (Finset.prod_nonneg fun p _ => W_nonneg p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => W_nonneg p)
      (Finset.prod_nonneg fun p _ => W_nonneg p)) (by norm_num)
  rw [bal] at total
  exact (not_lt_of_ge total) bound
