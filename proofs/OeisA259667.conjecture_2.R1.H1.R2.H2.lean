import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, `4^243 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A259667.period (P M q r : ℕ) (h : 4 ^ P % M = 1) : 4 ^ (P * q + r) % M = 4 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma OMA.P89A259667.c243_27 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 27) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 568 := by
    rw [show j = 243 * (j / 243) + 27 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_39 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 39) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 577 := by
    rw [show j = 243 * (j / 243) + 39 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_48 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 48) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 523 := by
    rw [show j = 243 * (j / 243) + 48 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_85 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 85) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 499 := by
    rw [show j = 243 * (j / 243) + 85 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_91 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 91) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 517 := by
    rw [show j = 243 * (j / 243) + 91 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_112 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 112) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 580 := by
    rw [show j = 243 * (j / 243) + 112 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_117 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 117) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 514 := by
    rw [show j = 243 * (j / 243) + 117 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_118 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 118) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 598 := by
    rw [show j = 243 * (j / 243) + 118 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_156 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 156) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 604 := by
    rw [show j = 243 * (j / 243) + 156 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_162 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 162) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 487 := by
    rw [show j = 243 * (j / 243) + 162 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_163 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 163) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 490 := by
    rw [show j = 243 * (j / 243) + 163 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_174 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 174) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 496 := by
    rw [show j = 243 * (j / 243) + 174 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_175 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 175) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 526 := by
    rw [show j = 243 * (j / 243) + 175 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_190 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 190) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 571 := by
    rw [show j = 243 * (j / 243) + 190 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_202 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 202) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 607 := by
    rw [show j = 243 * (j / 243) + 202 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_225 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 225) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 595 := by
    rw [show j = 243 * (j / 243) + 225 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H2 := by
  intro j hj _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A259667.c243_27 j hj h
  · exact OMA.P89A259667.c243_39 j hj h
  · exact OMA.P89A259667.c243_48 j hj h
  · exact OMA.P89A259667.c243_85 j hj h
  · exact OMA.P89A259667.c243_91 j hj h
  · exact OMA.P89A259667.c243_112 j hj h
  · exact OMA.P89A259667.c243_117 j hj h
  · exact OMA.P89A259667.c243_118 j hj h
  · exact OMA.P89A259667.c243_156 j hj h
  · exact OMA.P89A259667.c243_162 j hj h
  · exact OMA.P89A259667.c243_163 j hj h
  · exact OMA.P89A259667.c243_174 j hj h
  · exact OMA.P89A259667.c243_175 j hj h
  · exact OMA.P89A259667.c243_190 j hj h
  · exact OMA.P89A259667.c243_202 j hj h
  · exact OMA.P89A259667.c243_225 j hj h
