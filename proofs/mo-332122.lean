import OMAStatements.S_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨fun x y => ?_, fun x y hx hx1 hy hy1 => ?_, ?_⟩
  · show (max (x + 1 - (y + 1) - 1) 0) ^ 2 = (max (x - y - 1) 0) ^ 2
    rw [show x + 1 - (y + 1) - 1 = x - y - 1 by ring]
  · show (max (x - y - 1) 0) ^ 2 = 0
    rw [max_eq_right (by linarith)]
    norm_num
  · show (max ((2:ℝ) - 0 - 1) 0) ^ 2 = 1
    norm_num
