import OMAStatements.S_mo_251723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hM hdet
  have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = 1 := by
    have h := congrFun (congrFun hM 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    exact h
  have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 := by
    have h := congrFun (congrFun hM 0) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_ne (show (0:Fin 2) ≠ 1 by decide)] at h
    exact h
  have h10 : M 1 0 * M 0 0 + M 1 1 * M 1 0 = 0 := by
    have h := congrFun (congrFun hM 1) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_ne (show (1:Fin 2) ≠ 0 by decide)] at h
    exact h
  have h11 : M 1 0 * M 0 1 + M 1 1 * M 1 1 = 1 := by
    have h := congrFun (congrFun hM 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    exact h
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by
    rw [← hdet, Matrix.det_fin_two]
  have ht : M 0 0 + M 1 1 = 0 := by
    by_contra ht
    have hb : M 0 1 = 0 := by
      have h : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination h01
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h ht
    have hc : M 1 0 = 0 := by
      have h : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination h10
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h ht
    have hadiff : M 0 0 - M 1 1 = 0 := by
      have h : (M 0 0 - M 1 1) * (M 0 0 + M 1 1) = 0 := by linear_combination h00 - h11
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h ht
    have h2 : (2:K) = 0 := by
      linear_combination -h00 + hd + M 0 0 * hadiff + 2 * M 1 0 * hb
    exact two_ne_zero h2
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, ht, hdet]
    simp [sub_eq_add_neg]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0:Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1:Fin 2) ≠ 0 by decide)]
    linear_combination hd - ht
  · rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0:Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1:Fin 2) ≠ 0 by decide)]
    linear_combination hd + ht
