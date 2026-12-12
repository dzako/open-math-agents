import OMAReductions.R_mo_244490_R1

open OMA.S_mo_244490 Matrix Finset

private theorem linmul (R S : Rotation) (x : Cell) :
    (R*S).val *ᵥ x = R.val *ᵥ (S.val *ᵥ x) :=
  (Matrix.mulVec_mulVec x R.val S.val).symm

private theorem linone (x : Cell) : (1 : Rotation).val *ᵥ x = x :=
  Matrix.one_mulVec x

private theorem lin_inj (R : Rotation) (t : Cell) :
    Function.Injective (fun x : Cell => R.val *ᵥ x + t) := by
  intro x y he
  have eq : R.val *ᵥ x = R.val *ᵥ y := add_right_cancel he
  have h := congrArg (fun z => (R⁻¹).val *ᵥ z) eq
  rwa [← linmul, ← linmul, inv_mul_cancel, linone, linone] at h

private theorem distance_sum :
    ∀ x ∈ pieces 7, ∀ y ∈ pieces 7,
      (∑ z ∈ pieces 7, (x-z) ⬝ᵥ (x-z)) =
        (∑ z ∈ pieces 7, (y-z) ⬝ᵥ (y-z)) → x = y := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_244490_R1.H2 := by
  intro R t he
  let f (x : Cell) := R.val *ᵥ x + t
  have orth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℤ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
  have dist (x y : Cell) : (f x-f y) ⬝ᵥ (f x-f y) = (x-y) ⬝ᵥ (x-y) := by
    unfold f
    rw [add_sub_add_right_eq_sub, ← mulVec_sub, dotProduct_mulVec,
        ← mulVec_transpose, mulVec_mulVec, orth, one_mulVec]
  have fixed (x : Cell) (hx : x ∈ pieces 7) : f x = x := by
    have mem : f x ∈ pieces 7 := he ▸ (show f x ∈ move R t (pieces 7) from mem_image_of_mem f hx)
    apply distance_sum _ mem _ hx
    conv_lhs => arg 1; rw [← he]
    unfold move
    rw [sum_image (lin_inj R t).injOn]
    apply sum_congr rfl
    intro z _
    exact dist x z
  have at0 := fixed ![0,0,0] (by decide)
  have at1 := fixed ![1,0,0] (by decide)
  have at2 := fixed ![1,1,0] (by decide)
  have at3 := fixed ![0,0,1] (by decide)
  apply Subtype.ext
  ext i j
  have h0 := congrFun at0 i
  have h1 := congrFun at1 i
  have h2 := congrFun at2 i
  have h3 := congrFun at3 i
  change R.val i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j
  fin_cases i <;> fin_cases j <;> norm_num [f,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ, Matrix.one_apply] at h0 h1 h2 h3 ⊢ <;> linarith! only [h0,h1,h2,h3]
