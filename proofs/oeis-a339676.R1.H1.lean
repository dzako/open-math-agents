import OMAReductions.R_oeis_a339676_R1
import Mathlib

open OMA.S_oeis_a339676 in
theorem OMA.solution : OMA.R_oeis_a339676_R1.H1 := by
  intro n hn hn' k hk hk'
  unfold IsPalindrome
  interval_cases n <;> interval_cases k <;> norm_num
