import OMAStatements.S_arxiv_2411_12652
import Mathlib

open OMA.S_arxiv_2411_12652 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn ho
  refine ⟨?_, ?_⟩
  · simp only [Component.excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · intro i _
    obtain ⟨L, e, o, N, ha, ht, hno⟩ := C i
    simp only [Component.excess, Component.genus]
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      have ht' := ht rfl
      have hno' := hno rfl
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN
          have := hno' rfl rfl
          omega
        · omega
      · omega
    · omega
