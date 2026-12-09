import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1

/-!
# Abundance upper bound for `k = 8, 2 ≤ v_3 < 22, ¬ 5,7,11,13 ∣ n`
-/

namespace Erdos470H4

open Finset

private lemma mul_geom_lt (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.range (e + 1), p ^ k < p * p ^ e := by
  have h1 : (p - 1) * ∑ k ∈ Finset.range (e + 1), p ^ k = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have ha : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      have hc : p ^ (e + 1 + 1) = p * p ^ (e + 1) := pow_succ' p (e + 1)
      have hb : p ^ (e + 1) ≤ p * p ^ (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.sub_mul, one_mul, hc]
      omega
  have h2 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  rw [h1, ← pow_succ' p e]
  omega

private lemma sub_mul_le {a q : ℕ} (ha : 1 ≤ a) (h : a ≤ q) : (a - 1) * q ≤ a * (q - 1) := by
  rcases a with _ | a; · omega
  rcases q with _ | q; · omega
  simp only [Nat.add_sub_cancel]
  nlinarith

private lemma nxt_prime {a b q : ℕ} (ha : a < q) (hq : q.Prime) (hb : b ≤ 42)
    (hc : ∀ x : Fin 42, a < x.val → x.val < b → ¬ x.val.Prime) : b ≤ q := by
  by_contra! hlt
  exact hc ⟨q, by omega⟩ ha hlt hq

end Erdos470H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1.H4 := by
  classical
  intro n _ hodd hab _ h3 hcard _ _ h5 h7 h11_13
  have hn0 : n ≠ 0 := hab.pos.ne'
  have h11 : ¬ 11 ∣ n := h11_13 11 (by simp)
  have h13 : ¬ 13 ∣ n := h11_13 13 (by simp)
  let S := n.primeFactors
  have hL_len : (S.sort (· ≤ ·)).length = 8 := by simp [S, hcard]
  have hL_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hL_pw : (S.sort (· ≤ ·)).Pairwise (· < ·) := List.pairwise_iff_get.mpr fun i j hij =>
    lt_of_le_of_ne (List.pairwise_iff_get.mp (S.pairwise_sort (· ≤ ·)) i j hij)
      (fun h => hij.ne (hL_nd.get_inj_iff.mp h))
  have hL_mem : ∀ q ∈ S.sort (· ≤ ·), q.Prime ∧ q ∣ n := fun q hq => by
    have hqS : q ∈ S := (S.mem_sort (· ≤ ·)).mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hqS, Nat.dvd_of_mem_primeFactors hqS⟩
  generalize hL : S.sort (· ≤ ·) = L at hL_len hL_nd hL_pw hL_mem
  rcases L with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, r⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hL_len; done)
  rcases r with _ | ⟨_, _⟩
  swap
  · simp at hL_len
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hL_pw
  rcases hL_pw with ⟨⟨h01, _⟩, ⟨h12, _⟩, ⟨h23, _⟩, ⟨h34, _⟩, ⟨h45, _⟩, ⟨h56, _⟩, h67, _⟩
  have hq_info : ∀ q ∈ [q0, q1, q2, q3, q4, q5, q6, q7],
      q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 := by
    intro q hq
    obtain ⟨hq_pr, hq_d⟩ := hL_mem q hq
    refine ⟨hq_pr, hq_d, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have := Nat.odd_iff.mp hodd; omega
    · rintro rfl; exact h5 hq_d
    · rintro rfl; exact h7 hq_d
    · rintro rfl; exact h11 hq_d
    · rintro rfl; exact h13 hq_d
  obtain ⟨hp0, _, hq0_ne2, _⟩ := hq_info q0 (by simp)
  obtain ⟨hp1, _, hq1_ne2, hq1_ne5, hq1_ne7, hq1_ne11, hq1_ne13⟩ := hq_info q1 (by simp)
  obtain ⟨hp2, _⟩ := hq_info q2 (by simp)
  obtain ⟨hp3, _⟩ := hq_info q3 (by simp)
  obtain ⟨hp4, _⟩ := hq_info q4 (by simp)
  obtain ⟨hp5, _⟩ := hq_info q5 (by simp)
  obtain ⟨hp6, _⟩ := hq_info q6 (by simp)
  obtain ⟨hp7, _⟩ := hq_info q7 (by simp)
  have hq0_ge : 3 ≤ q0 := by have := hp0.two_le; omega
  have h17 : 17 ≤ q1 := by
    by_contra! h
    have hc : ∀ i : Fin 17, i.val.Prime → i.val ∈ [2, 3, 5, 7, 11, 13] := by decide
    have := hc ⟨q1, h⟩ hp1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h' | h' | h' | h' | h' | h' <;> omega
  have h19 : 19 ≤ q2 := Erdos470H4.nxt_prime (by omega : 17 < q2) hp2 (by decide) (by decide)
  have h23 : 23 ≤ q3 := Erdos470H4.nxt_prime (by omega : 19 < q3) hp3 (by decide) (by decide)
  have h29 : 29 ≤ q4 := Erdos470H4.nxt_prime (by omega : 23 < q4) hp4 (by decide) (by decide)
  have h31 : 31 ≤ q5 := Erdos470H4.nxt_prime (by omega : 29 < q5) hp5 (by decide) (by decide)
  have h37 : 37 ≤ q6 := Erdos470H4.nxt_prime (by omega : 31 < q6) hp6 (by decide) (by decide)
  have h41 : 41 ≤ q7 := Erdos470H4.nxt_prime (by omega : 37 < q7) hp7 (by decide) (by decide)
  have h_prod_le : (∏ p ∈ S, (p - 1)) * ∑ d ∈ n.divisors, d ≤ (∏ p ∈ S, p) * n := by
    rw [Nat.sum_divisors hn0]
    conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn0]
    dsimp only [S]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun p hp =>
      (Erdos470H4.mul_geom_lt p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le).le
  have h2n : 2 * n < ∑ d ∈ n.divisors, d := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rw [Nat.Abundant] at hab; omega
  have hpos_sub : 0 < ∏ p ∈ S, (p - 1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have h_strict : 2 * ∏ p ∈ S, (p - 1) < ∏ p ∈ S, p := by
    have hmul : 2 * (∏ p ∈ S, (p - 1)) * n < (∏ p ∈ S, p) * n := by
      calc 2 * (∏ p ∈ S, (p - 1)) * n = (∏ p ∈ S, (p - 1)) * (2 * n) := by ring
        _ < (∏ p ∈ S, (p - 1)) * ∑ d ∈ n.divisors, d := Nat.mul_lt_mul_of_pos_left h2n hpos_sub
        _ ≤ (∏ p ∈ S, p) * n := h_prod_le
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hS_eq : ([q0, q1, q2, q3, q4, q5, q6, q7] : List ℕ).toFinset = S := by
    rw [← hL]; exact S.sort_toFinset (· ≤ ·)
  have h_num : ∏ p ∈ S, p = q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7 := by
    rw [← hS_eq, List.prod_toFinset (fun p => p) hL_nd]; simp; ring
  have h_den : ∏ p ∈ S, (p - 1) =
      (q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) := by
    rw [← hS_eq, List.prod_toFinset (fun p => p - 1) hL_nd]; simp; ring
  have hm0 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 3) hq0_ge
  have hm1 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 17) h17
  have hm2 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 19) h19
  have hm3 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 23) h23
  have hm4 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 29) h29
  have hm5 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 31) h31
  have hm6 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 37) h37
  have hm7 := Erdos470H4.sub_mul_le (by decide : 1 ≤ 41) h41
  have hmul_le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 hm1) hm2) hm3) hm4) hm5) hm6) hm7
  have h_all : 2 * (2 * 16 * 18 * 22 * 28 * 30 * 36 * 40) *
      (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) <
      (3 * 17 * 19 * 23 * 29 * 31 * 37 * 41) * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) := by
    calc 2 * (2 * 16 * 18 * 22 * 28 * 30 * 36 * 40) * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7)
        = 2 * ((3 - 1) * q0 * ((17 - 1) * q1) * ((19 - 1) * q2) * ((23 - 1) * q3) *
            ((29 - 1) * q4) * ((31 - 1) * q5) * ((37 - 1) * q6) * ((41 - 1) * q7)) := by ring
      _ ≤ 2 * (3 * (q0 - 1) * (17 * (q1 - 1)) * (19 * (q2 - 1)) * (23 * (q3 - 1)) *
            (29 * (q4 - 1)) * (31 * (q5 - 1)) * (37 * (q6 - 1)) * (41 * (q7 - 1))) :=
          Nat.mul_le_mul_left 2 hmul_le
      _ = (3 * 17 * 19 * 23 * 29 * 31 * 37 * 41) * (2 * ∏ p ∈ S, (p - 1)) := by rw [h_den]; ring
      _ < (3 * 17 * 19 * 23 * 29 * 31 * 37 * 41) * ∏ p ∈ S, p :=
          Nat.mul_lt_mul_of_pos_left h_strict (by decide)
      _ = (3 * 17 * 19 * 23 * 29 * 31 * 37 * 41) * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) := by rw [h_num]
  have h_fin := Nat.lt_of_mul_lt_mul_right h_all
  exact absurd h_fin (by decide)
