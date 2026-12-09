import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R3.H2 := by
  intro F
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  have h : ∀ j, ((s - Finsupp.single (1 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) j) ≤ s j := fun j => by
    simp
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun j _ => h j
