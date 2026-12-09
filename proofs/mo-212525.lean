import OMAStatements.S_mo_212525
import Mathlib

noncomputable section
open OMA.S_mo_212525

private def rl (ι : Type) : (ι → ℂ) ≃ₗ[ℝ] (ι × Bool → ℝ) where
  toFun := realify
  invFun := unpack
  left_inv z := by ext i <;> rfl
  right_inv Y := by funext ⟨i,k⟩; cases k <;> rfl
  map_add' x y := by funext ⟨i,k⟩; cases k <;> rfl
  map_smul' a x := by funext ⟨i,k⟩; cases k <;> simp [realify, Complex.real_smul]

private theorem norm_split (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem d_eq {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    rSq (rl ι x) (rl ι y) = cSq x y := by
  unfold rSq cSq
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_split, Fintype.sum_bool]
  simp [rl, realify, add_comm]

private theorem res_eq (N L : ℕ) (e : Fin L → Fin N → ℂ) (b : Fin L → ℂ)
    (X : Fin N × Fin L → ℂ) : realError e b (realify X) = dataError e b X := by
  simp [realError, dataError, realify, norm_split, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Complex.im_sum, sub_eq_add_neg]

-- Part 1 via Fintype.sum_eq_zero_iff_of_nonneg; part 4 by quantifying over rl W using rl.surjective.forall and res_eq.
theorem OMA.solution : type_of% @OMA.S_mo_212525.main := by
  refine ⟨fun ι _ f x z => ?_, fun h => absurd (h (Set.mem_univ fun _ => 0)) (by norm_num [cSq]), fun ι _ => ?_, fun N L e b δ X => ?_⟩
  · simp only [isMinOn_iff, Set.mem_univ, true_implies, add_le_add_iff_left]
    refine ⟨fun h => funext fun i => ?_, by rintro rfl w; simp [cSq]; positivity⟩
    have := h x
    simp [cSq] at this
    have := (Fintype.sum_eq_zero_iff_of_nonneg (f := fun i => ‖x i - z i‖ ^ 2) fun i => by positivity).1 (by linarith [(by positivity : (0:ℝ) ≤ ∑ i, ‖x i - z i‖ ^ 2)])
    exact (by simpa [sub_eq_zero] using congrFun this i : x i = z i).symm
  · let R := rl ι
    refine ⟨R, fun _ => rfl, d_eq, fun f => ⟨⟨fun h => ?_, fun h => h.comp_linearMap R.symm.toLinearMap⟩, fun S γ x z => ?_⟩, by intros; simp⟩
    · simpa [Function.comp_def] using h.comp_linearMap R.toLinearMap
    · simp only [isMinOn_iff, Set.forall_mem_image, LinearEquiv.symm_apply_apply]
      simp only [R, d_eq]
  · rw [res_eq, isMinOn_iff, isMinOn_iff, (rl (Fin N × Fin L)).surjective.forall]
    simp [rl, res_eq, show ∀ a : Fin N × Fin L → ℂ, unpack (realify a) = a from fun _ => rfl]
end
