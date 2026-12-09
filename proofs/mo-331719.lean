import OMAStatements.S_mo_331719

open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  dsimp only
  have hfst : HasFDerivAt (@Prod.fst ℂ ℂ) (fst ℂ ℂ ℂ) (0 : ℂ × ℂ) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (@Prod.snd ℂ ℂ) (snd ℂ ℂ ℂ) (0 : ℂ × ℂ) := hasFDerivAt_snd
  have hsq : HasFDerivAt (𝕜 := ℂ) (fun z : ℂ × ℂ => z.1 ^ 2) 0 (0 : ℂ × ℂ) := by
    refine (hfst.pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp [smul_apply, Algebra.smul_def]
  have hi : (fst ℂ ℂ ℂ).prod (snd ℂ ℂ ℂ) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hF := (hfst.prodMk (hsnd.add hsq)).fderiv
  have hφ := (hfst.prodMk (hsnd.sub hsq)).fderiv
  rw [add_zero, hi] at hF
  rw [sub_zero, hi] at hφ
  refine ⟨by fun_prop, by fun_prop, by simp, by simp, hF, hφ, ?_⟩
  intro z
  constructor <;> apply Prod.ext <;> dsimp only <;> ring
