import OMAStatements.S_mo_35387
import Mathlib
theorem hq2aux_35387_star (N : ℕ) [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def, Complex.conj_conj]

theorem OMA.solution : type_of% @OMA.S_mo_35387.main := by
  intro N _ ι signal a b k
  simp only [ZMod.dft_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [star_sum, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun lag => ?_)
  simp only [Equiv.coe_addLeft, star_mul', hq2aux_35387_star]
  have he : ZMod.stdAddChar (-(lag * k)) =
      ZMod.stdAddChar (-((t + lag) * k)) * ZMod.stdAddChar (t * k) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [he]
  ring
