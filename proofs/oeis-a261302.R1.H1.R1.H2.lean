import OMAReductions.R_oeis_a261302_R1_H1_R1
import Mathlib

-- Step oeis-a261302.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a261302.R1.H1.R1

/-!
# oeis-a261302.R1.H1.R1.H2

The candidate identity is the lemma `candidate_step` proved in the merged parent reduction
`reductions/oeis-a261302.R1.lean`.
-/

theorem OMA.solution : OMA.R_oeis_a261302_R1_H1_R1.H2 :=
  fun n hn ha => OMA.R_oeis_a261302_R1.candidate_step n hn ha
