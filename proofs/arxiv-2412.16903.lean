import OMAStatements.S_arxiv_2412_16903
import Mathlib

namespace P2412

open OMA.S_arxiv_2412_16903

variable (S : Set ℕ)

theorem mul_zero_left (v : ℕ+ →₀ ℤ) : mul S 0 v = 0 := by simp [mul]

theorem mul_zero_right (u : ℕ+ →₀ ℤ) : mul S u 0 = 0 := by simp [mul]

theorem mul_add_left (u1 u2 v : ℕ+ →₀ ℤ) : mul S (u1 + u2) v = mul S u1 v + mul S u2 v := by
  unfold mul
  rw [Finsupp.sum_add_index' (fun s => by simp)
    (fun s a1 a2 => by simp only [add_mul, add_smul, Finsupp.sum_add])]

theorem mul_add_right (u v1 v2 : ℕ+ →₀ ℤ) : mul S u (v1 + v2) = mul S u v1 + mul S u v2 := by
  unfold mul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr (fun s _ => ?_)
  rw [Finsupp.sum_add_index' (fun t => by simp)
    (fun t b1 b2 => by simp only [mul_add, add_smul])]

theorem mul_single_single (s t : ℕ+) (a b : ℤ) :
    mul S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  simp [mul]

theorem mul_smul_left (k : ℤ) (u v : ℕ+ →₀ ℤ) : mul S (k • u) v = k • mul S u v := by
  unfold mul
  rw [Finsupp.sum_smul_index (fun s => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun s _ => ?_)
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun t _ => ?_)
  rw [smul_smul, mul_assoc]

theorem mul_smul_right (k : ℤ) (u v : ℕ+ →₀ ℤ) : mul S u (k • v) = k • mul S u v := by
  unfold mul
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun s _ => ?_)
  rw [Finsupp.sum_smul_index (fun t => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun t _ => ?_)
  rw [smul_smul]; ring_nf

theorem mul_two_left (u v : ℕ+ →₀ ℤ) : mul S (2 • u) v = 2 • mul S u v := by
  rw [two_nsmul, mul_add_left, two_nsmul]

theorem mul_two_right (u v : ℕ+ →₀ ℤ) : mul S u (2 • v) = 2 • mul S u v := by
  rw [two_nsmul, mul_add_right, two_nsmul]

theorem bp_symm (s t : ℕ+) : bp S s t = bp S t s := by
  unfold bp
  by_cases h : (s : ℕ) = t
  · have : s = t := PNat.coe_injective h
    subst this; rfl
  · rw [if_neg h, if_neg (Ne.symm h), min_comm]

theorem mul_comm' (u v : ℕ+ →₀ ℤ) : mul S u v = mul S v u := by
  unfold mul
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr (fun t _ => Finsupp.sum_congr (fun s _ => ?_))
  rw [mul_comm, bp_symm]

theorem x_zero : x 0 = 0 := by simp [x]

open Classical in
theorem mulxx (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    mul S (x n) (x m) = if n = m then (if n ∈ S then x (n - 1) + x (n + 1) else 2 • x n)
      else 2 • x (min n m) := by
  rw [x, x, if_pos hn, if_pos hm, mul_single_single, one_mul, one_smul]
  unfold bp
  simp [Nat.toPNat'_coe, hn, hm, x]

theorem M1 (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (h : n ≠ m) :
    mul S (x n) (x m) = 2 • x (min n m) := by
  rw [mulxx S n m hn hm, if_neg h]

theorem M2 (n : ℕ) (hn : 0 < n) (h : n ∉ S) : mul S (x n) (x n) = 2 • x n := by
  rw [mulxx S n n hn hn, if_pos rfl, if_neg h]

theorem M3 (n : ℕ) (hn : 0 < n) (h : n ∈ S) :
    mul S (x n) (x n) = x (n - 1) + x (n + 1) := by
  rw [mulxx S n n hn hn, if_pos rfl, if_pos h]

theorem xpred (s r : ℕ) (hs : 0 < s) (hr : 0 < r) (hrs : s ≤ r) (hS : s - 1 ∉ S ∨ s - 1 ≠ r) :
    mul S (x (s - 1)) (x r) = 2 • x (s - 1) := by
  rcases Nat.eq_zero_or_pos (s - 1) with h0 | h0
  · rw [h0, x_zero, mul_zero_left, smul_zero]
  · rw [M1 S _ _ h0 hr (by omega), min_eq_left (by omega)]

theorem caseB (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s r : ℕ) (hs : 0 < s) (hr : 0 < r) (hsr : s ≠ r) :
    mul S (mul S (x s) (x s)) (x r) = mul S (x s) (mul S (x s) (x r)) := by
  rw [M1 S s r hs hr hsr, mul_two_right]
  by_cases hsS : s ∈ S
  · rw [M3 S s hs hsS, mul_add_left]
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · rw [min_eq_left hlt.le, M3 S s hs hsS, smul_add]
      congr 1
      · rcases Nat.eq_zero_or_pos (s - 1) with h0 | h0
        · rw [h0, x_zero, mul_zero_left, smul_zero]
        · rw [M1 S _ _ h0 hr (by omega), min_eq_left (by omega)]
      · by_cases hr1 : r = s + 1
        · rw [hr1, M2 S _ (by omega) (hS s hsS)]
        · rw [M1 S _ _ (by omega) hr (by omega), min_eq_left (by omega)]
    · rw [min_eq_right hgt.le, M1 S s r hs hr hsr, min_eq_right hgt.le]
      have e1 : mul S (x (s - 1)) (x r) = 2 • x r := by
        by_cases hr1 : r = s - 1
        · have hnot : s - 1 ∉ S := by
            intro hm
            have := hS (s - 1) hm
            rw [show s - 1 + 1 = s by omega] at this
            exact this hsS
          rw [← hr1, M2 S _ hr (by rw [hr1]; exact hnot)]
        · rw [M1 S _ _ (by omega) hr (by omega), min_eq_right (by omega)]
      have e2 : mul S (x (s + 1)) (x r) = 2 • x r := by
        rw [M1 S _ _ (by omega) hr (by omega), min_eq_right (by omega)]
      rw [e1, e2, ← add_smul, smul_smul]
      norm_num
  · rw [M2 S s hs hsS, mul_two_left, M1 S s r hs hr hsr]
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · rw [min_eq_left hlt.le, M2 S s hs hsS]
    · rw [min_eq_right hgt.le, M1 S s r hs hr hsr, min_eq_right hgt.le]

theorem core (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s t r : ℕ) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    mul S (mul S (x s) (x t)) (x r) = mul S (x s) (mul S (x t) (x r)) := by
  by_cases hst : s = t
  · subst hst
    by_cases hsr : s = r
    · subst hsr
      rw [mul_comm' S (x s) (mul S (x s) (x s))]
    · exact caseB S hS s r hs hr hsr
  · by_cases htr : t = r
    · subst htr
      rw [mul_comm' S (x s) (x t), mul_comm' S (mul S (x t) (x s)) (x t),
        mul_comm' S (x s) (mul S (x t) (x t))]
      exact (caseB S hS t s ht hs (Ne.symm hst)).symm
    · rw [M1 S s t hs ht hst, M1 S t r ht hr htr, mul_two_left, mul_two_right]
      have hm : 0 < min s t := lt_min hs ht
      have hm' : 0 < min t r := lt_min ht hr
      by_cases h : min s t = r
      · have hsr : s = r := by
          rcases min_choice s t with h' | h' <;> rw [h'] at h
          · exact h
          · exact absurd h htr
        have h2 : min t r = s := by rw [hsr]; exact min_eq_right (h ▸ min_le_right s t)
        rw [h, h2, hsr]
      · have h' : s ≠ min t r := by
          intro he
          rcases min_choice t r with h2 | h2 <;> rw [h2] at he
          · exact hst he
          · apply h
            rw [he]
            exact min_eq_left (min_eq_right_iff.mp h2)
        rw [M1 S _ _ hm hr h, M1 S _ _ hs hm' h', min_assoc]

theorem xs (s : ℕ+) : x (s : ℕ) = Finsupp.single s 1 := by
  simp [x]

theorem assoc (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : ℕ+ →₀ ℤ) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [mul_zero_left]
  | add u1 u2 h1 h2 => rw [mul_add_left, mul_add_left, h1, h2, mul_add_left]
  | single s a =>
    induction v using Finsupp.induction_linear with
    | zero => simp only [mul_zero_left, mul_zero_right]
    | add v1 v2 h1 h2 => rw [mul_add_right, mul_add_left, h1, h2, mul_add_left, mul_add_right]
    | single t b =>
      induction w using Finsupp.induction_linear with
      | zero => simp only [mul_zero_right]
      | add w1 w2 h1 h2 => rw [mul_add_right, h1, h2, mul_add_right, mul_add_right]
      | single r c =>
        have e1 : Finsupp.single s a = a • x (s : ℕ) := by rw [xs]; simp
        have e2 : Finsupp.single t b = b • x (t : ℕ) := by rw [xs]; simp
        have e3 : Finsupp.single r c = c • x (r : ℕ) := by rw [xs]; simp
        rw [e1, e2, e3]
        simp only [mul_smul_left, mul_smul_right]
        rw [core S hS s t r s.pos t.pos r.pos]
        all_goals (simp only [smul_smul]; ring_nf)

theorem f_add (u v : ℕ+ →₀ ℤ) : f (u + v) = f u + f v := by
  unfold f
  rw [Finsupp.sum_add_index' (fun s => by simp) (fun s a b => by ring)]

theorem f_smul (k : ℤ) (u : ℕ+ →₀ ℤ) : f (k • u) = k * f u := by
  unfold f
  rw [Finsupp.sum_smul_index (fun s => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun s _ => ?_)
  ring

theorem f_x (n : ℕ) : f (x n) = n := by
  unfold f x
  split_ifs with h
  · rw [Finsupp.sum_single_index (by simp)]
    simp [Nat.toPNat'_coe, h]
  · simp at h; subst h; simp

theorem x_nonneg (n : ℕ) (j : ℕ+) : 0 ≤ x n j := by
  unfold x
  split_ifs
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · simp

end P2412

open P2412 OMA.S_arxiv_2412_16903 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := by
  intro S hS
  refine ⟨assoc S hS, mul_comm' S, ?_, ?_, ?_⟩
  · intro s t r
    rw [mul_single_single, one_mul, one_smul]
    unfold bp
    split_ifs
    · rw [Finsupp.add_apply]; exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
    · exact nsmul_nonneg (x_nonneg _ _) 2
    · exact nsmul_nonneg (x_nonneg _ _) 2
  · rw [mul_single_single, one_mul, one_smul]
    unfold bp
    rw [if_neg (by decide)]
    rw [show min ((1 : ℕ+) : ℕ) ((2 : ℕ+) : ℕ) = ((1 : ℕ+) : ℕ) by decide, xs]
  · intro s t
    rw [mul_single_single, one_mul, one_smul]
    unfold bp
    have hs := s.pos
    split_ifs with h1 h2
    · rw [f_add, f_x, f_x, ← h1, min_self]
      push_cast [Nat.cast_sub (show 1 ≤ (s : ℕ) from hs)]
      ring
    · rw [two_nsmul, f_add, f_x, ← h1, min_self]
      ring
    · rw [two_nsmul, f_add, f_x]
      push_cast
      ring
