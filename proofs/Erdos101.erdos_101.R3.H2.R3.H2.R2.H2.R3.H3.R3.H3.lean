import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R3_H3_R3.H3 := by
  intro F
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  have h1 : s - Finsupp.single (0 : Fin 2) 1 ≤ s := tsub_le_self
  have h2 := Finsupp.degree_mono h1
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at h2
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact h2
