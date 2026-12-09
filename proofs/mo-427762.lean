import OMAStatements.S_mo_427762
import Mathlib
open OMA.S_mo_427762
 theorem OMA.solution : type_of% @OMA.S_mo_427762.main := by
  intro n C d hC h a old newA ho hn s t
  have hp : 0 < wt (fun i => C + d i) s t := by
    unfold wt
    exact mul_pos (mul_pos (Finset.prod_pos fun i _ => h i) (Finset.prod_pos fun i _ => inv_pos.mpr (h i))) (Finset.prod_pos fun i _ => inv_pos.mpr (h i))
  apply mul_left_cancel₀ hp.ne'
  rw [hn, ho, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_compl.mp hi
  simp only [Finset.mem_union, not_or] at hh
  simp only [wt, Finset.prod_insert hh.1, Finset.prod_insert hh.2]
  field_simp [ne_of_gt (h i)]
  <;> ring
