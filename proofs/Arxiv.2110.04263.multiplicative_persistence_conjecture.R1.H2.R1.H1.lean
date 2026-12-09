import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1
import Mathlib

namespace MPW
open Arxiv.«2110.04263»

lemma dp_pos (n : ℕ) (h : 0 < n) : digitProduct n = (Nat.digits 10 n).prod := by
  cases n with
  | zero => omega
  | succ k => rfl

lemma dp_fix (x : ℕ) (hx : x < 10) : digitProduct x = x := by
  cases x with
  | zero => rfl
  | succ k =>
    rw [dp_pos _ (by omega), Nat.digits_of_lt 10 (k + 1) (by omega) hx]
    simp

lemma it_fix (j x : ℕ) (hx : x < 10) : digitProduct^[j] x = x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, dp_fix x hx, ih]

end MPW

open Arxiv.«2110.04263» in
theorem OMA.solution : OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1.H1 := by
  intro h b c d
  have hodd : (3 ^ b * 5 ^ (c + 1) * 7 ^ d) % 2 = 1 := by
    apply Nat.odd_iff.mp
    exact ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
  have h5 : 5 ∣ 3 ^ b * 5 ^ (c + 1) * 7 ^ d :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (Nat.succ_ne_zero c)) _) _
  have hpos : 0 < 3 ^ b * 5 ^ (c + 1) * 7 ^ d := by positivity
  have hcases : (b = 0 ∧ c = 0 ∧ d = 0) ∨ (1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) := by omega
  generalize hN : 3 ^ b * 5 ^ (c + 1) * 7 ^ d = N at hodd h5 hpos h
  have hN10 : N % 10 = 5 := by omega
  have hdN : digitProduct N = 5 * (Nat.digits 10 (N / 10)).prod := by
    rw [MPW.dp_pos N hpos, Nat.digits_def' (by norm_num) hpos, List.prod_cons, hN10]
  rw [Function.iterate_succ_apply, hdN]
  rcases Nat.eq_zero_or_pos (N / 10) with hz | hz
  · rw [hz]
    simp only [Nat.digits_zero, List.prod_nil, mul_one]
    rw [MPW.it_fix 9 5 (by norm_num)]
    norm_num
  · rw [← MPW.dp_pos _ hz]
    rcases Nat.even_or_odd (digitProduct (N / 10)) with he | ho
    · obtain ⟨t, ht⟩ := he
      rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply]
      have h0 : digitProduct (5 * digitProduct (N / 10)) = 0 := by
        rcases Nat.eq_zero_or_pos (5 * digitProduct (N / 10)) with h0 | h0
        · rw [h0]; rfl
        · rw [MPW.dp_pos _ h0, Nat.digits_def' (by norm_num) h0, List.prod_cons,
            show 5 * digitProduct (N / 10) % 10 = 0 by omega, zero_mul]
      rw [h0, MPW.it_fix 8 0 (by norm_num)]
      norm_num
    · rcases hcases with ⟨rfl, rfl, rfl⟩ | hbcd
      · subst hN
        norm_num at hz
      · rw [← hN] at ho ⊢
        have := h b c d hbcd
        rw [hN] at this ho ⊢
        exact this ho
