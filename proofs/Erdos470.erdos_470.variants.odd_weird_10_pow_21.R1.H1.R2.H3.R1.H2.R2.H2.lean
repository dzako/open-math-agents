import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2

/-! Rules out `v_3(n) = 1`, `ω(n) = 7`, `¬ 5 ∣ n`, `¬ 7 ∣ n` via `σ(n) / n < 2`. -/

open Finset

private lemma sigma_prime_pow_ub {p e : ℕ} (hp : p.Prime) :
    (p - 1) * ∑ k ∈ range (e + 1), p ^ k < p * p ^ e := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hmul : (p - 1) * ∑ i ∈ range (e + 1), p ^ i = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih]
      have hk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
      have hk2 : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      have hsub : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.mul_sub_right_distrib, one_mul, ← pow_succ']
      rw [hsub, show k + 1 + 1 = k + 2 by rfl]; omega
  rw [hmul, ← pow_succ']
  exact Nat.sub_lt (Nat.one_le_pow _ _ hp.pos) Nat.one_pos

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2.H2 := by
  intro n _ ho ha _ h3 hcard hv3 hn5 hn7
  exfalso
  have hn0 : n ≠ 0 := ho.pos.ne'
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  let S := n.primeFactors.erase 3
  have hS_card : S.card = 6 := by rw [card_erase_of_mem h3_mem, hcard]
  have hprod_n : n = 3 * ∏ p ∈ S, p ^ n.factorization p := by
    have h1 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← n.support_factorization]; exact Nat.prod_factorization_pow_eq_self hn0
    rw [← insert_erase h3_mem, prod_insert (notMem_erase 3 _), hv3, pow_one] at h1
    exact h1.symm
  have hsum_n : ∑ d ∈ n.divisors, d = 4 * ∏ p ∈ S, ∑ k ∈ range (n.factorization p + 1), p ^ k := by
    have h1 := Nat.sum_divisors hn0
    rw [← insert_erase h3_mem, prod_insert (notMem_erase 3 _), hv3] at h1
    simpa [sum_range_succ] using h1
  have hL_len : (S.sort (· ≤ ·)).length = 6 := by rw [length_sort, hS_card]
  have hL_ex : ∃ p0 p1 p2 p3 p4 p5, S.sort (· ≤ ·) = [p0, p1, p2, p3, p4, p5] := by
    suffices ∀ L : List ℕ, L.length = 6 → ∃ p0 p1 p2 p3 p4 p5, L = [p0, p1, p2, p3, p4, p5] from
      this (S.sort (· ≤ ·)) hL_len
    rintro (_ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩) h <;>
      first | exact ⟨p0, p1, p2, p3, p4, p5, rfl⟩ | (simp at h; try omega)
  obtain ⟨p0, p1, p2, p3, p4, p5, hL⟩ := hL_ex
  have hpw := S.sortedLT_sort.pairwise
  rw [hL] at hpw
  have h01 : p0 < p1 := List.rel_of_pairwise_cons hpw (by simp)
  have h12 : p1 < p2 := List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 (by simp)
  have h23 : p2 < p3 := List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2 (by simp)
  have h34 : p3 < p4 := List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2 (by simp)
  have h45 : p4 < p5 := List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).2 (by simp)
  have hp_info : ∀ p ∈ [p0, p1, p2, p3, p4, p5], p.Prime ∧ Odd p ∧ 11 ≤ p := fun p hp => by
    have hpS : p ∈ S := (S.mem_sort (· ≤ ·)).mp (hL ▸ hp)
    have hpF := erase_subset 3 _ hpS
    have hpr := Nat.prime_of_mem_primeFactors hpF
    have hdvd := Nat.dvd_of_mem_primeFactors hpF
    have hne2 : p ≠ 2 := fun h => by subst h; obtain ⟨k, hk⟩ := ho; exact absurd hdvd (by omega)
    have hne3 : p ≠ 3 := ne_of_mem_erase hpS
    have hne5 : p ≠ 5 := fun h => hn5 (h ▸ hdvd)
    have hne7 : p ≠ 7 := fun h => hn7 (h ▸ hdvd)
    have h11 : 11 ≤ p := by
      by_contra hlt
      have hne : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
    exact ⟨hpr, hpr.odd_of_ne_two hne2, h11⟩
  obtain ⟨hp0, _, hb0⟩ := hp_info p0 (by simp)
  obtain ⟨hp1, ho1, _⟩ := hp_info p1 (by simp)
  obtain ⟨hp2, ho2, _⟩ := hp_info p2 (by simp)
  obtain ⟨hp3, ho3, _⟩ := hp_info p3 (by simp)
  obtain ⟨hp4, ho4, _⟩ := hp_info p4 (by simp)
  obtain ⟨hp5, ho5, _⟩ := hp_info p5 (by simp)
  have hb1 : 13 ≤ p1 := by obtain ⟨k, hk⟩ := ho1; omega
  have hb2 : 17 ≤ p2 := by
    have hnp : ¬ Nat.Prime 15 := by decide
    obtain ⟨k, hk⟩ := ho2; by_contra hlt
    have : p2 = 15 := by omega
    exact hnp (this ▸ hp2)
  have hb3 : 19 ≤ p3 := by obtain ⟨k, hk⟩ := ho3; omega
  have hb4 : 23 ≤ p4 := by
    have hnp : ¬ Nat.Prime 21 := by decide
    obtain ⟨k, hk⟩ := ho4; by_contra hlt
    have : p4 = 21 := by omega
    exact hnp (this ▸ hp4)
  have hb5 : 29 ≤ p5 := by
    have hnp : ¬ Nat.Prime 25 ∧ ¬ Nat.Prime 27 := by decide
    obtain ⟨k, hk⟩ := ho5; by_contra hlt
    have : p5 = 25 ∨ p5 = 27 := by omega
    rcases this with h | h
    · exact hnp.1 (h ▸ hp5)
    · exact hnp.2 (h ▸ hp5)
  let σ (p : ℕ) := ∑ k ∈ range (n.factorization p + 1), p ^ k
  let f (p : ℕ) := p ^ n.factorization p
  have hprod_eq : ∀ g : ℕ → ℕ, ∏ p ∈ S, g p = g p0 * (g p1 * (g p2 * (g p3 * (g p4 * g p5)))) := fun g => by
    have : ∏ p ∈ S, g p = (S.sort.map g).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, S.sort_eq]; rfl
    rw [this, hL]; simp
  have u0 := sigma_prime_pow_ub (e := n.factorization p0) hp0
  have u1 := sigma_prime_pow_ub (e := n.factorization p1) hp1
  have u2 := sigma_prime_pow_ub (e := n.factorization p2) hp2
  have u3 := sigma_prime_pow_ub (e := n.factorization p3) hp3
  have u4 := sigma_prime_pow_ub (e := n.factorization p4) hp4
  have u5 := sigma_prime_pow_ub (e := n.factorization p5) hp5
  let M := (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)
  let P := p0 * p1 * p2 * p3 * p4 * p5
  have hub : M * (∑ d ∈ n.divisors, d) * 3 < P * n * 4 := by
    conv_lhs => rw [hsum_n, hprod_eq (fun p => ∑ k ∈ range (n.factorization p + 1), p ^ k)]
    conv_rhs => rw [hprod_n, hprod_eq (fun p => p ^ n.factorization p)]
    have h5 := Nat.mul_lt_mul_of_lt_of_le u4 u5.le (by positivity)
    have h4 := Nat.mul_lt_mul_of_lt_of_le u3 h5.le (by positivity)
    have h3 := Nat.mul_lt_mul_of_lt_of_le u2 h4.le (by positivity)
    have h2 := Nat.mul_lt_mul_of_lt_of_le u1 h3.le (by positivity)
    have h1 := Nat.mul_lt_mul_of_lt_of_le u0 h2.le (by positivity)
    have hmul12 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < 12 by decide)
    calc M * (4 * (σ p0 * (σ p1 * (σ p2 * (σ p3 * (σ p4 * σ p5)))))) * 3
        = ((p0 - 1) * σ p0) * (((p1 - 1) * σ p1) * (((p2 - 1) * σ p2) *
            (((p3 - 1) * σ p3) * (((p4 - 1) * σ p4) * ((p5 - 1) * σ p5))))) * 12 := by
          dsimp [M]; ring
      _ < (p0 * f p0) * ((p1 * f p1) * ((p2 * f p2) * ((p3 * f p3) * ((p4 * f p4) * (p5 * f p5))))) * 12 := hmul12
      _ = P * (3 * (f p0 * (f p1 * (f p2 * (f p3 * (f p4 * f p5)))))) * 4 := by
          dsimp [P]; ring
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right ha n
  have hMpos : 0 < M := by
    dsimp [M]; refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_ <;> omega
  have hmain : 3 * M < 2 * P := by
    have hlt1 : M * (2 * n) * 3 < M * (∑ d ∈ n.divisors, d) * 3 := by nlinarith only [hab, hMpos]
    have hlt2 : 3 * M * n < 2 * P * n := by linarith only [hlt1, hub]
    exact Nat.lt_of_mul_lt_mul_right hlt2
  have c0 : 10 * p0 ≤ 11 * (p0 - 1) := by omega
  have c1 : 12 * p1 ≤ 13 * (p1 - 1) := by omega
  have c2 : 16 * p2 ≤ 17 * (p2 - 1) := by omega
  have c3 : 18 * p3 ≤ 19 * (p3 - 1) := by omega
  have c4 : 22 * p4 ≤ 23 * (p4 - 1) := by omega
  have c5 : 28 * p5 ≤ 29 * (p5 - 1) := by omega
  have hcross : (10 * p0) * (12 * p1) * (16 * p2) * (18 * p3) * (22 * p4) * (28 * p5) ≤
      (11 * (p0 - 1)) * (13 * (p1 - 1)) * (17 * (p2 - 1)) * (19 * (p3 - 1)) * (23 * (p4 - 1)) * (29 * (p5 - 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c0 c1) c2) c3) c4) c5
  have hcross' : 21288960 * P ≤ 30808063 * M := by
    calc 21288960 * P = (10 * p0) * (12 * p1) * (16 * p2) * (18 * p3) * (22 * p4) * (28 * p5) := by dsimp [P]; ring
      _ ≤ (11 * (p0 - 1)) * (13 * (p1 - 1)) * (17 * (p2 - 1)) * (19 * (p3 - 1)) * (23 * (p4 - 1)) * (29 * (p5 - 1)) := hcross
      _ = 30808063 * M := by dsimp [M]; ring
  linarith only [hmain, hcross']
