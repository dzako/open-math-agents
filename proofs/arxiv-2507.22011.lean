import OMAStatements.S_arxiv_2507_22011
import Mathlib

namespace OMA.P_arxiv_2507_22011

open OMA.S_arxiv_2507_22011

/-- Gaussian binomial coefficient via the q-Pascal recurrence. -/
noncomputable def qb (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qb q n k + q ^ (k + 1) * qb q n (k + 1)

/-- Triangular numbers. -/
def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + k

lemma tri_spec (k : ℕ) : 2 * tri k + k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tri]; nlinarith

lemma qb_zero_right (q : ℝ) (n : ℕ) : qb q n 0 = 1 := by
  cases n <;> rfl

lemma qb_eq_zero (q : ℝ) : ∀ n k : ℕ, n < k → qb q n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [qb]
      rw [qb_eq_zero q n k (by omega), qb_eq_zero q n (k + 1) (by omega)]
      ring

lemma qPoch_zero (q : ℝ) : qPoch q 0 = 1 := by simp [qPoch]

lemma qPoch_succ (q : ℝ) (n : ℕ) : qPoch q (n + 1) = qPoch q n * (1 - q ^ (n + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_ne_zero (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro r _
  have : q ^ (r + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
  linarith

lemma qb_spec (q : ℝ) : ∀ n k : ℕ, k ≤ n →
    qb q n k * qPoch q k * qPoch q (n - k) = qPoch q n
  | 0, 0, _ => by simp [qb, qPoch_zero]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, 0, _ => by simp [qb, qPoch_zero]
  | n + 1, k + 1, h => by
      simp only [qb]
      rcases Nat.lt_or_ge k n with hk | hk
      · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
        have h1 := qb_spec q (k + 1 + m) k (by omega)
        have h2 := qb_spec q (k + 1 + m) (k + 1) (by omega)
        have e1 : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
        have e2 : k + 1 + m - k = m + 1 := by omega
        have e3 : k + 1 + m - (k + 1) = m := by omega
        rw [e1]
        rw [e2] at h1
        rw [e3] at h2
        rw [qPoch_succ q m] at h1 ⊢
        rw [qPoch_succ q k] at h2 ⊢
        rw [qPoch_succ q (k + 1 + m)]
        linear_combination (1 - q ^ (k + 1)) * h1 + q ^ (k + 1) * (1 - q ^ (m + 1)) * h2
      · have hkn : k = n := by omega
        subst hkn
        have h1 := qb_spec q k k le_rfl
        rw [qb_eq_zero q k (k + 1) (by omega)]
        simp only [Nat.sub_self, qPoch_zero] at *
        rw [qPoch_succ]
        linear_combination (1 - q ^ (k + 1)) * h1

/-- Signed q-binomial sum. -/
noncomputable def S (q : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), qb q n k * (-1) ^ k * q ^ tri k * z ^ k

lemma S_succ (q : ℝ) (n : ℕ) (z : ℝ) : S q (n + 1) z = S q n (z * q) * (1 - z) := by
  have hext : S q n (z * q) = ∑ k ∈ Finset.range (n + 2),
      qb q n k * (-1) ^ k * q ^ tri k * (z * q) ^ k := by
    unfold S
    rw [Finset.sum_range_succ _ (n + 1), qb_eq_zero q n (n + 1) (by omega)]
    ring
  have h2 : S q n (z * q) * (1 - z) = S q n (z * q) - ∑ k ∈ Finset.range (n + 1),
      z * (qb q n k * (-1) ^ k * q ^ tri k * (z * q) ^ k) := by
    rw [← Finset.mul_sum]
    unfold S
    ring
  calc S q (n + 1) z = ∑ k ∈ Finset.range (n + 1),
        (qb q n (k + 1) * (-1) ^ (k + 1) * q ^ tri (k + 1) * (z * q) ^ (k + 1)
          - z * (qb q n k * (-1) ^ k * q ^ tri k * (z * q) ^ k)) + 1 := by
        unfold S
        rw [Finset.sum_range_succ']
        congr 1
        · apply Finset.sum_congr rfl
          intro k _
          simp only [qb, tri]
          ring
        · rw [qb_zero_right]
          simp [tri]
    _ = S q n (z * q) * (1 - z) := by
        have e := Finset.sum_range_succ'
          (fun k => qb q n k * (-1) ^ k * q ^ tri k * (z * q) ^ k) (n + 1)
        beta_reduce at e
        rw [h2, hext, e, Finset.sum_sub_distrib, qb_zero_right]
        simp only [tri, pow_zero]
        ring

lemma qbinom (q : ℝ) : ∀ (n : ℕ) (z : ℝ),
    S q n z = ∏ i ∈ Finset.range n, (1 - z * q ^ i)
  | 0, z => by simp [S, qb, tri]
  | n + 1, z => by
      rw [S_succ, qbinom q n (z * q), Finset.prod_range_succ']
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        ring
      · simp

lemma expo (a b : ℕ) : (((a : ℤ) - b) ^ 2 + a + b) / 2
    = ((tri (a + 1) : ℕ) : ℤ) + ((tri b : ℕ) : ℤ) + (1 - (a : ℤ)) * (b : ℤ) := by
  have t1 := tri_spec (a + 1)
  have t2 := tri_spec b
  have c1 : (2 : ℤ) * (tri (a + 1) : ℤ) + ((a : ℤ) + 1) = ((a : ℤ) + 1) * ((a : ℤ) + 1) := by
    exact_mod_cast t1
  have c2 : (2 : ℤ) * (tri b : ℤ) + (b : ℤ) = (b : ℤ) * (b : ℤ) := by exact_mod_cast t2
  have hnum : ((a : ℤ) - b) ^ 2 + a + b
      = 2 * (((tri (a + 1) : ℕ) : ℤ) + ((tri b : ℕ) : ℤ) + (1 - (a : ℤ)) * (b : ℤ)) := by
    linear_combination (-1 : ℤ) * c1 - c2
  rw [hnum, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma term_eq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (N a b : ℕ) (hb : b ≤ N) :
    (-1) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (qPoch q (N - a) * qPoch q a * qPoch q (N - b) * qPoch q b)
      = ((-1) ^ a * q ^ tri (a + 1) / (qPoch q (N - a) * qPoch q a * qPoch q N)) *
        (qb q N b * (-1) ^ b * q ^ tri b * (q ^ ((1 : ℤ) - a)) ^ b) := by
  have hq0 : q ≠ 0 := h0.ne'
  have hP := qPoch_ne_zero q h0 h1
  rw [expo, zpow_add₀ hq0, zpow_add₀ hq0, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast]
  have hs := qb_spec q N b hb
  have hqb : qb q N b = qPoch q N / (qPoch q b * qPoch q (N - b)) := by
    rw [eq_div_iff (mul_ne_zero (hP b) (hP (N - b))), ← mul_assoc]
    exact hs
  rw [hqb]
  have := hP N
  have := hP a
  have := hP b
  have := hP (N - a)
  have := hP (N - b)
  field_simp
  ring

lemma inner_eq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (N a : ℕ) (ha : a ≤ N) :
    ∑ b ∈ Finset.range (N + 1), (-1) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (qPoch q (N - a) * qPoch q a * qPoch q (N - b) * qPoch q b)
      = if a = 0 then 1 / qPoch q N else 0 := by
  have hq0 : q ≠ 0 := h0.ne'
  have hP := qPoch_ne_zero q h0 h1
  rw [Finset.sum_congr rfl (fun b hb => term_eq q h0 h1 N a b
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))), ← Finset.mul_sum]
  have hS : ∑ b ∈ Finset.range (N + 1), qb q N b * (-1) ^ b * q ^ tri b * (q ^ ((1 : ℤ) - a)) ^ b
      = S q N (q ^ ((1 : ℤ) - a)) := rfl
  rw [hS, qbinom]
  split_ifs with h
  · subst h
    have hprod : ∏ i ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - ((0 : ℕ) : ℤ)) * q ^ i) = qPoch q N := by
      unfold qPoch
      apply Finset.prod_congr rfl
      intro i _
      simp only [Nat.cast_zero, sub_zero, zpow_one]
      ring
    rw [hprod]
    have := hP N
    simp only [Nat.sub_zero, qPoch_zero, tri, pow_zero, zero_add]
    field_simp
  · have hz : ∏ i ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - a) * q ^ i) = 0 := by
      apply Finset.prod_eq_zero (i := a - 1)
      · rw [Finset.mem_range]; omega
      · rw [← zpow_natCast, ← zpow_add₀ hq0]
        have : (1 : ℤ) - a + ((a - 1 : ℕ) : ℤ) = 0 := by omega
        rw [this, zpow_zero, sub_self]
    rw [hz, mul_zero]

theorem solution_main : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro N q h0 h1
  rw [Finset.sum_congr rfl (fun a ha => inner_eq q h0 h1 N a
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))]
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) 0]
  simp

end OMA.P_arxiv_2507_22011

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main :=
  OMA.P_arxiv_2507_22011.solution_main
