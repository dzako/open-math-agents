import OMAStatements.S_mo_172463
import Mathlib

/-!
The kernel matrix is `[[0, -c], [c, 0]]` with `c = a / (1 + a^2)`, so `Kᵀ K = c^2 I`, which is
checked entry by entry. The limit follows from continuity of `a ↦ (a / (1 + a^2))^2`, whose
denominator never vanishes, and its value `0` at `a = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  refine ⟨?_, ?_⟩
  · intro a p K i j
    fin_cases i <;> fin_cases j <;> simp [K, p, Fin.sum_univ_two]
    all_goals ring
  · have hc : Continuous (fun a : ℝ => (a / (1 + a ^ 2)) ^ 2) :=
      (continuous_id.div (continuous_const.add (continuous_id.pow 2))
        (fun x => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne')).pow 2
    simpa using hc.tendsto 0
