import OMAReductions.R_mo_478556_R1_H2_R1
import Mathlib

/-!
In either exceptional class all four cubes are the same signed unit
modulo nine. The two pair sums are therefore equal and nonzero
modulo three. Their negative product is then a nonsquare.
-/

namespace CubeResidues

private def digit (z : ℤ) := (z^3+1)%9 - 1

private lemma digit_facts (z : ℤ) : digit z ≤ 1 ∧ z%3 = digit z%3 := by
  have hh : z^3 ≡ (z%9)^3 [ZMOD 9] :=
    Int.ModEq.pow 3 (show z ≡ z%9 [ZMOD 9] by simp [Int.ModEq])
  have he : (z^3+1)%9 = ((z%9)^3+1)%9 := hh.add_right 1
  unfold digit
  rw [he]
  have hb : 0 ≤ z%9 := by omega
  have hu : z%9 ≤ 8 := by omega
  set r := z%9 with hr
  interval_cases r <;> norm_num <;> omega

end CubeResidues

open CubeResidues

theorem OMA.solution : OMA.R_mo_478556_R1_H2_R1.H1 := by
  intro a b c d h
  have hd (z : ℤ) : -1 ≤ digit z ∧ digit z ≤ 1 ∧ z%3 = digit z%3 ∧
      (z^3+1)%9 = digit z+1 :=
    ⟨by unfold digit; omega,(digit_facts z).1,(digit_facts z).2,by unfold digit; omega⟩
  have ha := hd a
  have hb := hd b
  have hc := hd c
  have hd' := hd d
  have hm : (a+b)%3 = (c+d)%3 ∧ (a+b)%3 ≠ 0 := by omega
  have hm' : (a : ZMod 3)+b = (c : ZMod 3)+d := by
    rw [← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff]
    exact hm.1
  have hn : (a : ZMod 3)+b ≠ 0 := by
    rw [← Int.cast_add, ← Int.cast_zero (R := ZMod 3), Ne, ZMod.intCast_eq_intCast_iff]
    exact hm.2
  rintro ⟨r, hr⟩
  have he := congrArg (Int.cast : ℤ → ZMod 3) hr
  push_cast at he
  rw [← hm'] at he
  exact (show ∀ x y : ZMod 3, x ≠ 0 → -(x)*x ≠ y*y by decide) _ _ hn he
