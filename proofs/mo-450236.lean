import OMAStatements.S_mo_450236
import Mathlib

/-!
Since `sqrt 3 * sqrt 3 = 3`, `dot i j` is the integer inner product of the sign vectors
divided by `3`: this is `3 / 3 = 1` on the diagonal and `-1 / 3` off it (checked for each
pair). `arccos (-1/3) > 0` because `-1/3 < 1`, so `radius > 0` and
`radius * arccos (-1/3) = 1`.
-/

open OMA.S_mo_450236 in
theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdot : ∀ i j : Fin 4, dot i j = (∑ k, vertices i k * vertices j k) / 3 := by
    intro i j
    unfold dot unitVertex
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [div_mul_div_comm, hs]
  have hall : ∀ i j : Fin 4, dot i j = if i = j then 1 else -1/3 := by
    intro i j
    rw [hdot]
    fin_cases i <;> fin_cases j <;> norm_num [vertices, Fin.sum_univ_three, Matrix.cons_val_two]
  have ha : 0 < Real.arccos (-1/3) := Real.arccos_pos.2 (by norm_num)
  refine ⟨fun i => by rw [hall, if_pos rfl], one_div_pos.2 ha, fun i j hij => ?_⟩
  have hd : dot i j = -1/3 := by rw [hall, if_neg hij]
  refine ⟨hd, ?_⟩
  rw [hd]
  unfold radius
  rw [one_div, inv_mul_cancel₀ ha.ne']
