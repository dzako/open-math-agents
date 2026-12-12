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

private theorem rowShift (a b c : ℤ) (h : a*a+b*b+c*c = 1) :
    ∃ t : ℤ, ∀ x y z : ℤ, 0 ≤ x → x < 4 → 0 ≤ y → y < 4 → 0 ≤ z → z < 4 →
      0 ≤ a*x+b*y+c*z+t ∧ a*x+b*y+c*z+t < 4 := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b,sq_nonneg c]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a,sq_nonneg c]
  have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
  use if a+b+c < 0 then 3 else 0
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  obtain ⟨_,_⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at h <;> norm_num <;> intros <;> omega

theorem OMA.solution : OMA.R_mo_244490_R1.H1 := by
  intro R
  have orth := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℤ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
  have row (i : Fin 3) : R.val i 0 * R.val i 0 + R.val i 1 * R.val i 1 +
      R.val i 2 * R.val i 2 = 1 := by
    have e := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A i i) orth
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, add_assoc] using e
  choose t ht using fun i => rowShift _ _ _ (row i)
  refine ⟨t, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    let x : Cell := fun i => (v i : ℤ)
    let w : Cell := R.val *ᵥ x + t
    have limits (j : Fin 3) : 0 ≤ x j ∧ x j < 4 := by
      dsimp [x]
      omega
    have hw (i : Fin 3) : 0 ≤ w i ∧ w i < 4 := by
      simpa [w,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc] using
        ht i (x 0) (x 1) (x 2) (limits 0).1 (limits 0).2
          (limits 1).1 (limits 1).2 (limits 2).1 (limits 2).2
    refine mem_image.mpr ⟨(fun i => (⟨(w i).toNat,by have := hw i; omega⟩ : Fin 4)),
      mem_univ _, ?_⟩
    funext i
    exact Int.toNat_of_nonneg (hw i).1
  · unfold move
    rw [card_image_of_injective _ (lin_inj R t)]
