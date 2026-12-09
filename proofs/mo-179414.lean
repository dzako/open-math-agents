import OMAStatements.S_mo_179414
import Mathlib

-- Problem: $S^{3}$-valued harmonic analysis
-- Upstream: formal-conjectures statements/mo-179414.lean:0 (declaration OMA.S_mo_179414.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  set Q := OMA.S_mo_179414.q b c d with hQ
  have e0 : Q.re = 0 := rfl
  have e1 : Q.imI = b := rfl
  have e2 : Q.imJ = c := rfl
  have e3 : Q.imK = d := rfl
  have hφ : ∀ z : ℂ, OMA.S_mo_179414.φ b c d z = ((z.re : ℝ) : Quaternion ℝ) + z.im • Q := fun z => rfl
  have hq : Q * Q = -1 := by
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, e0, e1, e2, e3, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one] <;> first | ring1 | linear_combination (-1 : ℝ) * h
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro z w
    rw [hφ, hφ, hφ]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, e0, e1, e2, e3, Complex.mul_re, Complex.mul_im] <;>
      first | ring1 | linear_combination (z.im * w.im) * h | linear_combination (-(z.im * w.im)) * h
  · rw [hφ]
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, e0, e1, e2, e3]
  · intro z hz
    have hn : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]
      norm_num
    rw [hφ, Quaternion.normSq_def']
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, e0, e1, e2, e3]
    linear_combination (z.im ^ 2) * h + hn
