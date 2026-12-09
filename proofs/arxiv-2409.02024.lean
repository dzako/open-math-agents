import OMAStatements.S_arxiv_2409_02024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := by
  intro R _ n x
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  have hmonic : (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))
  have hdeg : (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).natDegree = n + 1 := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hroot : ∀ j, (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).eval (x j) = 0 := by
    intro j
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).coeff n = -∑ j, x j := by
    have h := Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1))) x
      (by simp)
    simpa using h
  have has := hmonic.as_sum
  rw [hdeg] at has
  have hpow : ∀ j, x j ^ (n + 1) = ∑ k : Fin (n + 1),
      (-((∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).coeff (k : ℕ))) * x j ^ (k : ℕ) := by
    intro j
    have h1 : (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).coeff i)
          * Polynomial.X ^ i).eval (x j) = 0 := by
      rw [← has]
      exact hroot j
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h1
    have e := Fin.sum_univ_eq_sum_range
      (fun k => (-((∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).coeff k)) * x j ^ k)
      (n + 1)
    refine Eq.trans ?_ e.symm
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h1
  have key : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      M = (Matrix.of fun i j : Fin (n + 1) => x j ^ (i : ℕ)).updateRow (Fin.last n)
        (∑ k : Fin (n + 1),
          (-((∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (x j))).coeff (k : ℕ)))
            • (Matrix.of fun i j : Fin (n + 1) => x j ^ (i : ℕ)) k) →
      M.det = (∑ j, x j) * (Matrix.of fun i j : Fin (n + 1) => x j ^ (i : ℕ)).det := by
    intro M hM
    rw [hM, Matrix.det_updateRow_sum, Fin.val_last, hcoeff, neg_neg, smul_eq_mul]
  refine key _ ?_
  ext i j
  rw [Matrix.updateRow_apply]
  by_cases hi : i = Fin.last n
  · rw [if_pos hi]
    simp only [Matrix.of_apply, if_pos hi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hpow j
  · rw [if_neg hi]
    simp only [Matrix.of_apply, if_neg hi]
