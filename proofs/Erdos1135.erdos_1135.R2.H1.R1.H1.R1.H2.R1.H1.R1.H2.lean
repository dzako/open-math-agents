import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2: the listed residue classes modulo 16384 descend under the
-- accelerated Collatz map within 13 steps.

/-!
For n = 16384 q + r the parities of the first steps depend on r only, so each step is an affine
map of q; after k steps the value is a q + c with a < 16384 and c < r (or c < 16384 + r when
r <= 2048, where q >= 1). Each step is checked by linear arithmetic.
-/

namespace E1135b

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem d4199 (q : ℕ) : T^[13] (16384 * q + 4199) = 13122 * q + 3364 := by
  have s0 : T (16384 * q + 4199) = 24576 * q + 6299 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 6299) = 36864 * q + 9449 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 9449) = 55296 * q + 14174 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 14174) = 27648 * q + 7087 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 7087) = 41472 * q + 10631 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 10631) = 62208 * q + 15947 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 15947) = 93312 * q + 23921 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 23921) = 139968 * q + 35882 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 35882) = 69984 * q + 17941 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 17941) = 104976 * q + 26912 := by unfold T; split_ifs <;> omega
  have s10 : T (104976 * q + 26912) = 52488 * q + 13456 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 13456) = 26244 * q + 6728 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 6728) = 13122 * q + 3364 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 4199) = 16384 * q + 4199 := rfl
  have e1 : T^[1] (16384 * q + 4199) = 24576 * q + 6299 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 4199)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 4199) = 36864 * q + 9449 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 4199)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 4199) = 55296 * q + 14174 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 4199)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 4199) = 27648 * q + 7087 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 4199)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 4199) = 41472 * q + 10631 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 4199)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 4199) = 62208 * q + 15947 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 4199)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 4199) = 93312 * q + 23921 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 4199)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 4199) = 139968 * q + 35882 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 4199)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 4199) = 69984 * q + 17941 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 4199)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 4199) = 104976 * q + 26912 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 4199)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 4199) = 52488 * q + 13456 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 4199)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 4199) = 26244 * q + 6728 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 4199)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 4199) = 13122 * q + 3364 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 4199)).trans (by rw [e12, s12])
  exact e13

theorem d12391 (q : ℕ) : T^[13] (16384 * q + 12391) = 13122 * q + 9925 := by
  have s0 : T (16384 * q + 12391) = 24576 * q + 18587 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 18587) = 36864 * q + 27881 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 27881) = 55296 * q + 41822 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 41822) = 27648 * q + 20911 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 20911) = 41472 * q + 31367 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 31367) = 62208 * q + 47051 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 47051) = 93312 * q + 70577 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 70577) = 139968 * q + 105866 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 105866) = 69984 * q + 52933 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 52933) = 104976 * q + 79400 := by unfold T; split_ifs <;> omega
  have s10 : T (104976 * q + 79400) = 52488 * q + 39700 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 39700) = 26244 * q + 19850 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 19850) = 13122 * q + 9925 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 12391) = 16384 * q + 12391 := rfl
  have e1 : T^[1] (16384 * q + 12391) = 24576 * q + 18587 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 12391)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 12391) = 36864 * q + 27881 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 12391)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 12391) = 55296 * q + 41822 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 12391)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 12391) = 27648 * q + 20911 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 12391)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 12391) = 41472 * q + 31367 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 12391)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 12391) = 62208 * q + 47051 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 12391)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 12391) = 93312 * q + 70577 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 12391)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 12391) = 139968 * q + 105866 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 12391)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 12391) = 69984 * q + 52933 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 12391)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 12391) = 104976 * q + 79400 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 12391)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 12391) = 52488 * q + 39700 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 12391)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 12391) = 26244 * q + 19850 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 12391)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 12391) = 13122 * q + 9925 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 12391)).trans (by rw [e12, s12])
  exact e13

end E1135b

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn hmem
  change ∃ k : ℕ, E1135b.T^[k] n < n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hq : n = 16384 * (n / 16384) + n % 16384 := by omega
  rcases hmem with h | h
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135b.d4199]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135b.d12391]
    omega
