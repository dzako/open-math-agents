import OMAStatements.S_arxiv_2610_35319
import Mathlib

namespace OMA.P_arxiv_2610_35319

theorem solution_main : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hsyl
  have h := hv.add (hS.clm_apply hu)
  have hpt : (Sdot + (S t).comp A - D.comp (S t)) (u t) = (-C) (u t) := by
    rw [hsyl]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply] at hpt
  have key : Sdot (u t) = D (S t (u t)) - C (u t) - S t (A (u t)) := by
    rw [← sub_eq_zero] at hpt ⊢
    rw [← hpt]
    abel
  refine h.congr_deriv ?_
  rw [key, map_add, map_add]
  abel

end OMA.P_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main :=
  OMA.P_arxiv_2610_35319.solution_main
