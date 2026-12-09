import OMAStatements.S_arxiv_1907_04714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hab' : ∀ y, a (b y) = y := fun y => by
    simpa using congrArg (fun f => f y) hab
  have hiso : ∀ y, ‖b y‖ = ‖y‖ := by
    intro y
    apply le_antisymm
    · calc ‖b y‖ ≤ ‖b‖ * ‖y‖ := b.le_opNorm y
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
    · calc ‖y‖ = ‖a (b y)‖ := by rw [hab']
        _ ≤ ‖a‖ * ‖b y‖ := a.le_opNorm _
        _ ≤ 1 * ‖b y‖ := by gcongr
        _ = ‖b y‖ := one_mul _
  have hbb : (ContinuousLinearMap.adjoint b).comp b = ContinuousLinearMap.id ℂ F :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self b).mp hiso
  refine ⟨hbb, ?_⟩
  have hbb' : ∀ y, (ContinuousLinearMap.adjoint b) (b y) = y := fun y => by
    simpa using congrArg (fun f => f y) hbb
  have hker : ∀ z, ContinuousLinearMap.adjoint b z = 0 → a z = 0 := by
    intro z hz
    have horth : ∀ y, inner ℂ (b y) z = 0 := fun y => by
      rw [← ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_right]
    by_contra hne
    have hzne : z ≠ 0 := by
      rintro rfl
      simp at hne
    have hA : 0 < ‖a z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have hZ : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hzne) 2
    set A := ‖a z‖ ^ 2 with hAdef
    set Z := ‖z‖ ^ 2 with hZdef
    set t : ℝ := A / Z with htdef
    have ht : 0 < t := div_pos hA hZ
    have h1 : ‖a (b (a z) + (t : ℂ) • z)‖ ≤ ‖b (a z) + (t : ℂ) • z‖ := by
      calc ‖a (b (a z) + (t : ℂ) • z)‖ ≤ ‖a‖ * ‖b (a z) + (t : ℂ) • z‖ := a.le_opNorm _
        _ ≤ 1 * ‖b (a z) + (t : ℂ) • z‖ := by gcongr
        _ = _ := one_mul _
    have key := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have lhs : ‖a (b (a z) + (t : ℂ) • z)‖ ^ 2 = (1 + t) ^ 2 * A := by
      rw [map_add, hab', map_smul]
      rw [show a z + (t : ℂ) • a z = ((1 + t : ℝ) : ℂ) • a z by
        push_cast
        rw [add_smul, one_smul]]
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have rhs : ‖b (a z) + (t : ℂ) • z‖ ^ 2 = A + t ^ 2 * Z := by
      rw [@norm_add_sq ℂ, inner_smul_right, horth, mul_zero, map_zero, mul_zero, add_zero,
        hiso, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [lhs, rhs] at key
    have htZ : t * Z = A := by
      rw [htdef]
      field_simp
    nlinarith [mul_pos ht hA, mul_pos (mul_pos ht ht) hA]
  ext x
  have hz : ContinuousLinearMap.adjoint b (x - b (ContinuousLinearMap.adjoint b x)) = 0 := by
    rw [map_sub, hbb', sub_self]
  have := hker _ hz
  rw [map_sub, hab', sub_eq_zero] at this
  exact this
