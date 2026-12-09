import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1

/-!
Odd primitive abundant multiples of 3 with 10 prime factors and ¬5,7,11,13,17,19∣n.

If `n` has 10 distinct prime factors, `3 ∣ n`, and `5, 7, 11, 13, 17, 19 ∤ n`, then the
nine primes other than `3` are at least `23, 29, 31, 37, 41, 43, 47, 53, 59`.
Multiplying the geometric-series bounds gives `abundancyIndex n < (3/2) * ∏ p/(p-1) < 2`,
contradicting `n.Abundant`.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.LateTen

private noncomputable def factorRatio (n p : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p

private noncomputable def ratLim (q : ℕ) : ℚ :=
  (q : ℚ) / ((q : ℚ) - 1)

private lemma abundancyIndex_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, factorRatio n p := by
  have hsigma :=
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  rw [ArithmeticFunction.sigma_one_apply] at hsigma
  simp only [mul_one] at hsigma
  have hpow := Nat.prod_primeFactors_pow_factorization hn
  rw [Nat.abundancyIndex, hsigma]
  conv_lhs =>
    arg 2
    rw [hpow]
  simp only [factorRatio, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]

private lemma factorRatio_nonneg (n p : ℕ) : 0 ≤ factorRatio n p := by
  unfold factorRatio
  positivity

private lemma factorRatio_le {n p q : ℕ} (hq : 1 < q) (hqp : q ≤ p) :
    factorRatio n p ≤ ratLim q := by
  unfold factorRatio ratLim
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hp' : (1 : ℚ) < p := by exact_mod_cast (hq.trans_le hqp)
  have hqp' : (q : ℚ) ≤ p := by exact_mod_cast hqp
  have hq1 : (0 : ℚ) < q - 1 := sub_pos.mpr hq'
  have hp1 : (0 : ℚ) < p - 1 := sub_pos.mpr hp'
  have hpow : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by positivity
  calc
    (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p
      ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        rw [div_le_div_iff₀ hpow hp1, geom_sum_mul, pow_succ]
        linarith
    _ ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        rw [div_le_div_iff₀ hp1 hq1]
        linarith

private lemma prime_ge_of_gt {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (hb : ∀ x ∈ Finset.Ioo a b, ¬ x.Prime) : b ≤ p := by
  by_contra! h
  exact hb p (Finset.mem_Ioo.mpr ⟨ha, h⟩) hp

private lemma step_gt {a b : ℕ} {t : List ℕ} (h : (a :: b :: t).Pairwise (· < ·)) :
    a < b ∧ (b :: t).Pairwise (· < ·) := by
  rw [List.pairwise_cons] at h
  exact ⟨h.1 b (by simp), h.2⟩

private lemma step_mul {n p q : ℕ} {rhs bnd : ℚ} (hq : 1 < q) (hqp : q ≤ p)
    (h : 0 ≤ rhs ∧ rhs ≤ bnd) :
    0 ≤ factorRatio n p * rhs ∧ factorRatio n p * rhs ≤ ratLim q * bnd := by
  have hp : 0 ≤ factorRatio n p := factorRatio_nonneg n p
  have hle : factorRatio n p ≤ ratLim q := factorRatio_le hq hqp
  exact ⟨mul_nonneg hp h.1, mul_le_mul hle h.2 h.1 (hp.trans hle)⟩

private lemma list_eq_nine {α : Type*} :
    ∀ {L : List α}, L.length = 9 →
      ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8, L = [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8], _ =>
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, rfl⟩
  | [], h => by simp only [List.length_nil] at h; omega
  | [_], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by
    simp only [List.length_cons] at h
    omega

theorem h1Case :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.H1 := by
  intro n _ ho ha _ h3 hcard _ _ h5 ⟨h7, h11, h13, h17, h19⟩
  have hn : n ≠ 0 := ha.pos.ne'
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn⟩
  let S := n.primeFactors.erase 3
  let L := S.sort (· ≤ ·)
  have hprod : n.abundancyIndex = factorRatio n 3 * (L.map (factorRatio n)).prod := by
    rw [abundancyIndex_eq_prod hn, ← Finset.insert_erase h3mem,
      Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors)]
    congr 1
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hmem : ∀ p ∈ L, p.Prime ∧ 23 ≤ p := by
    intro p hp
    have hps : p ∈ S := by simpa [L] using hp
    have ⟨hp3, hpf⟩ := Finset.mem_erase.mp hps
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hp7 : p ≠ 7 := fun h => h7 (h ▸ hdvd)
    have hp11 : p ≠ 11 := fun h => h11 (h ▸ hdvd)
    have hp13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hp17 : p ≠ 17 := fun h => h17 (h ▸ hdvd)
    have hp19 : p ≠ 19 := fun h => h19 (h ▸ hdvd)
    have hp9 : p ≠ 9 := by rintro rfl; exact absurd hprime (by decide)
    have hp15 : p ≠ 15 := by rintro rfl; exact absurd hprime (by decide)
    have hp21 : p ≠ 21 := by rintro rfl; exact absurd hprime (by decide)
    have h1 : 1 < p := hprime.one_lt
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hdvd
    exact ⟨hprime, by omega⟩
  have hpair : L.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
  have hlen : L.length = 9 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem h3mem, hcard]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, hL⟩ := list_eq_nine hlen
  rw [hL] at hprod hmem hpair
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
  obtain ⟨h01, t1⟩ := step_gt hpair
  obtain ⟨h12, t2⟩ := step_gt t1
  obtain ⟨h23, t3⟩ := step_gt t2
  obtain ⟨h34, t4⟩ := step_gt t3
  obtain ⟨h45, t5⟩ := step_gt t4
  obtain ⟨h56, t6⟩ := step_gt t5
  obtain ⟨h67, t7⟩ := step_gt t6
  obtain ⟨h78, _⟩ := step_gt t7
  obtain ⟨pr0, q0⟩ := hmem p0 (by simp)
  obtain ⟨pr1, _⟩ := hmem p1 (by simp)
  obtain ⟨pr2, _⟩ := hmem p2 (by simp)
  obtain ⟨pr3, _⟩ := hmem p3 (by simp)
  obtain ⟨pr4, _⟩ := hmem p4 (by simp)
  obtain ⟨pr5, _⟩ := hmem p5 (by simp)
  obtain ⟨pr6, _⟩ := hmem p6 (by simp)
  obtain ⟨pr7, _⟩ := hmem p7 (by simp)
  obtain ⟨pr8, _⟩ := hmem p8 (by simp)
  have q1 : 29 ≤ p1 := prime_ge_of_gt pr1 (by omega : 23 < p1) (by decide)
  have q2 : 31 ≤ p2 := prime_ge_of_gt pr2 (by omega : 29 < p2) (by decide)
  have q3 : 37 ≤ p3 := prime_ge_of_gt pr3 (by omega : 31 < p3) (by decide)
  have q4 : 41 ≤ p4 := prime_ge_of_gt pr4 (by omega : 37 < p4) (by decide)
  have q5 : 43 ≤ p5 := prime_ge_of_gt pr5 (by omega : 41 < p5) (by decide)
  have q6 : 47 ≤ p6 := prime_ge_of_gt pr6 (by omega : 43 < p6) (by decide)
  have q7 : 53 ≤ p7 := prime_ge_of_gt pr7 (by omega : 47 < p7) (by decide)
  have q8 : 59 ≤ p8 := prime_ge_of_gt pr8 (by omega : 53 < p8) (by decide)
  have s8 : 0 ≤ factorRatio n p8 ∧ factorRatio n p8 ≤ ratLim 59 :=
    ⟨factorRatio_nonneg n p8, factorRatio_le (by decide) q8⟩
  have s7 := step_mul (n := n) (by decide) q7 s8
  have s6 := step_mul (n := n) (by decide) q6 s7
  have s5 := step_mul (n := n) (by decide) q5 s6
  have s4 := step_mul (n := n) (by decide) q4 s5
  have s3 := step_mul (n := n) (by decide) q3 s4
  have s2 := step_mul (n := n) (by decide) q2 s3
  have s1 := step_mul (n := n) (by decide) q1 s2
  have s0 := step_mul (n := n) (by decide) q0 s1
  have sAll := step_mul (n := n) (by decide) (le_refl 3) s0
  have hlt : ratLim 3 * (ratLim 23 * (ratLim 29 * (ratLim 31 * (ratLim 37 *
      (ratLim 41 * (ratLim 43 * (ratLim 47 * (ratLim 53 * ratLim 59)))))))) < 2 := by
    norm_num [ratLim]
  have hab2 : 2 < n.abundancyIndex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  exfalso
  linarith [sAll.2]

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.LateTen

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.LateTen.h1Case
