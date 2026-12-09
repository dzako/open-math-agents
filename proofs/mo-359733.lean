import OMAStatements.S_mo_359733
import Mathlib

namespace P359733

open OMA.S_mo_359733 MonoidAlgebra

@[simp] lemma m11 : (T.one * T.one : T) = T.one := rfl
@[simp] lemma m1x : (T.one * T.x : T) = T.x := rfl
@[simp] lemma m1y : (T.one * T.y : T) = T.y := rfl
@[simp] lemma mx1 : (T.x * T.one : T) = T.x := rfl
@[simp] lemma my1 : (T.y * T.one : T) = T.y := rfl
@[simp] lemma mxx : (T.x * T.x : T) = T.x := rfl
@[simp] lemma mxy : (T.x * T.y : T) = T.x := rfl
@[simp] lemma myx : (T.y * T.x : T) = T.y := rfl
@[simp] lemma myy : (T.y * T.y : T) = T.y := rfl

lemma decomp {K : Type} [Field K] (z : MonoidAlgebra K T) :
    z = single T.one (z.coeff T.one) + single T.x (z.coeff T.x) + single T.y (z.coeff T.y) := by
  apply MonoidAlgebra.coeff_injective
  ext t
  cases t <;> simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma part2 {K : Type} [Field K] (a : MonoidAlgebra K T) :
    (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
  have hx : MonoidAlgebra.of K T T.x = single T.x 1 := rfl
  have hy : MonoidAlgebra.of K T T.y = single T.y 1 := rfl
  rw [hx, hy, decomp a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, single_mul_single, m11, m1x, m1y, mx1, my1,
    mxx, mxy, myx, myy, one_mul, mul_one]
  abel

lemma part3 {K : Type} [Field K] :
    MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 := by
  intro h
  have := congrArg (fun w : MonoidAlgebra K T => w.coeff T.x) h
  simp [MonoidAlgebra.of, MonoidAlgebra.coeff_single, Finsupp.single_apply] at this

lemma part1 {K : Type} [Field K] : Subalgebra.center K (MonoidAlgebra K T) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z hz
  rw [Subalgebra.mem_center_iff] at hz
  have h1 := hz (single T.x 1)
  have h2 := hz (single T.y 1)
  rw [decomp z] at h1 h2
  simp only [mul_add, add_mul, single_mul_single, m11, m1x, m1y, mx1, my1,
    mxx, mxy, myx, myy, one_mul, mul_one] at h1 h2
  have e1 := congrArg (fun w : MonoidAlgebra K T => w.coeff T.y) h1
  have e2 := congrArg (fun w : MonoidAlgebra K T => w.coeff T.x) h2
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply] at e1 e2
  rw [Algebra.mem_bot]
  refine ⟨z.coeff T.one, ?_⟩
  conv_rhs => rw [decomp z]
  rw [← e1, ← e2]
  simp [MonoidAlgebra.single_zero]
  rfl

end P359733

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  refine ⟨P359733.part1, P359733.part2, P359733.part3, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h (MonoidAlgebra.of K OMA.S_mo_359733.T OMA.S_mo_359733.T.x -
    MonoidAlgebra.of K OMA.S_mo_359733.T OMA.S_mo_359733.T.y)
  rw [P359733.part2 b] at hb
  exact P359733.part3 hb
