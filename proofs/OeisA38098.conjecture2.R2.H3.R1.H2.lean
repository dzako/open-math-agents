import OMAReductions.R_OeisA38098_conjecture2_R2_H3_R1
import Mathlib

/-! `π(b) = #{p < b + 1 prime}` splits over `[0, a]` and `(a, b]` for `a ≤ b`. -/

namespace A38098H2

open Finset

theorem pc_add (a b : ℕ) (h : a ≤ b) :
    a.primeCounting + ((Ioc a b).filter Nat.Prime).card = b.primeCounting := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hd : Disjoint ((range (a + 1)).filter Nat.Prime) ((Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter, mem_range, mem_Ioc] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union]
  congr 2
  ext x
  simp only [mem_union, mem_range, mem_Ioc]
  omega

end A38098H2

theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R2_H3_R1.H2 := by
  intro n
  exact A38098H2.pc_add _ _ (Nat.pow_le_pow_left (Nat.le_succ n) 2)
