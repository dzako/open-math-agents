import OMAStatements.S_mo_57501

open OMA.S_mo_57501 Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q,h₁,_,h₃⟩
  simp only [one_mul] at h₃
  have hf := congrArg (fun u : Quaternion ℚ => u.re) h₁
  have ht := congrArg (fun u : Quaternion ℚ => u.re) h₃
  change (qj * qj * q).re = (qj * qi * (qj * qi)).re at hf
  change q.re = (qi * qi).re at ht
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at hf ht
  norm_num [qi, qj] at hf ht
  linarith
