import OMAStatements.S_arxiv_2609_31843
import Mathlib

namespace OMA.P_arxiv_2609_31843
open OMA.S_arxiv_2609_31843

theorem solution_main : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [evolve]
  | cons p ps ih =>
    intro v
    obtain ⟨a, i⟩ := p
    simp only [evolve, ih, applyInstruction, List.count_cons, beq_iff_eq, Prod.mk.injEq]
    push_cast
    cases i <;> split_ifs <;> (try simp only [reduceCtorEq, and_true, true_and, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true] at *) <;> omega

end OMA.P_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main :=
  OMA.P_arxiv_2609_31843.solution_main
