import OMAReductions.R_oeis_a223087_R1
import Mathlib

namespace A223087W
open OMA.S_oeis_a223087

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range' 2 299).all (fun n => a n != a 1) = true := by decide +kernel

end A223087W

theorem OMA.solution : OMA.R_oeis_a223087_R1.H1 := by
  intro n h1 h2
  have := A223087W.all_ok
  rw [List.all_eq_true] at this
  have h := this n (by rw [List.mem_range'_1]; omega)
  simpa using h
