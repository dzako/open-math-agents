import OMAStatements.S_wp_what_is_the_smallest_skewes_s_number
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_smallest_skewes_s_number.main := by
  have h1 : OMA.S_wp_what_is_the_smallest_skewes_s_number.li ((2 : ℕ) : ℝ) = 0 := by
    unfold OMA.S_wp_what_is_the_smallest_skewes_s_number.li
    norm_num
  have h2 : Nat.primeCounting 2 = 1 := by decide
  have h3 : ((Nat.primeCounting 2 : ℕ) : ℝ) >
      OMA.S_wp_what_is_the_smallest_skewes_s_number.li ((2 : ℕ) : ℝ) := by
    rw [h1, h2]; norm_num
  refine ⟨fun y hy => ?_, ?_⟩
  · have h : ¬ (((Nat.primeCounting y : ℕ) : ℝ) >
        OMA.S_wp_what_is_the_smallest_skewes_s_number.li (y : ℝ)) :=
      Nat.notMem_of_lt_sInf hy
    exact not_lt.mp h
  · have hne : (setOf (fun x : ℕ => (Nat.primeCounting x : ℝ) >
        OMA.S_wp_what_is_the_smallest_skewes_s_number.li (x : ℝ))).Nonempty := ⟨2, h3⟩
    exact Nat.sInf_mem hne
