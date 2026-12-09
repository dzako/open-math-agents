import OMAStatements.S_mo_408565

/-!
# Non-differentiability of sublevel-set volume on `(0, 1)`

We prove `OMA.S_mo_408565.main`: `V(r) = vol({x ∈ (0, 1) | x < r}) = max (min r 1) 0`
for all `r : ℝ`, and `V` has left derivative `0` and right derivative `1` at `0`,
hence is not differentiable at `0`.
-/

open MeasureTheory Set

namespace OMA.P_mo_408565

private lemma V_eq (r : ℝ) : OMA.S_mo_408565.V r = max (min r 1) 0 := by
  have hset : {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ x < r} = Ioo (0 : ℝ) (min r 1) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, lt_min_iff]
    tauto
  rw [OMA.S_mo_408565.V, hset, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal']

end OMA.P_mo_408565

/-- Proof of `OMA.S_mo_408565.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  refine ⟨OMA.P_mo_408565.V_eq, ?_⟩
  intro hdiff
  have hleft : HasDerivWithinAt OMA.S_mo_408565.V 0 (Iic (0 : ℝ)) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr ?_ ?_
    · intro x hx
      rw [OMA.P_mo_408565.V_eq]
      exact max_eq_right (min_le_of_left_le hx)
    · rw [OMA.P_mo_408565.V_eq]
      norm_num
  have hright : HasDerivWithinAt OMA.S_mo_408565.V 1 (Icc (0 : ℝ) 1) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1)).congr ?_ ?_
    · intro x hx
      rw [OMA.P_mo_408565.V_eq, min_eq_left hx.2, max_eq_left hx.1]
      rfl
    · rw [OMA.P_mo_408565.V_eq]
      norm_num
  have uleft : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) 0 :=
    uniqueDiffOn_Iic (0 : ℝ) 0 (by simp)
  have uright : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, by norm_num⟩
  have hd0 : deriv OMA.S_mo_408565.V 0 = 0 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Iic (0 : ℝ))).derivWithin uleft).symm.trans
      (hleft.derivWithin uleft)
  have hd1 : deriv OMA.S_mo_408565.V 0 = 1 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).derivWithin uright).symm.trans
      (hright.derivWithin uright)
  linarith
