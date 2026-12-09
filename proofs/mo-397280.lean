import OMAStatements.S_mo_397280

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x h n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [h n, pow_succ]
    let t := Real.pi * (θ n + x n / 2)
    have he : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
    have hl := sq_nonneg (Real.sin t)
    change _ ≤ x n/4 + Real.sin t^2 + 1/100 ∧ x n/4 + Real.sin t^2 + 1/100 ≤ _
    constructor <;> nlinarith [ih.1, ih.2]
