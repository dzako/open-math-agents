import OMAStatements.S_arxiv_1906_02623
import Mathlib

namespace OMA.Aux190602623

theorem pascal1 (i j : ℕ) :
    ((i + 1 + (j + 1)).choose (i + 1) : ℤ)
      = ((i + j + 1).choose i : ℤ) + ((i + 1 + j).choose (i + 1) : ℤ) := by
  have key : (i + 1 + (j + 1)).choose (i + 1)
      = (i + j + 1).choose i + (i + 1 + j).choose (i + 1) := by
    rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, Nat.choose_succ_succ',
      show i + 1 + j = i + j + 1 by ring]
  exact_mod_cast key

theorem det_binom : ∀ n : ℕ, (OMA.S_arxiv_1906_02623.binomMatrix n).det = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let A1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
      Fin.cases (1:ℤ) (fun j' : Fin n => (((i:ℕ) + (j':ℕ) + 1).choose (i:ℕ) : ℤ)) j
    let A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
      Fin.cases (A1 0 j)
        (fun i' : Fin n => Fin.cases (0:ℤ)
          (fun j' : Fin n => OMA.S_arxiv_1906_02623.binomMatrix n i' j') j) i
    have h1 : (OMA.S_arxiv_1906_02623.binomMatrix (n + 1)).det = A1.det := by
      refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) ?_ ?_
      · intro i
        simp [OMA.S_arxiv_1906_02623.binomMatrix, A1]
      · intro i j
        simp only [OMA.S_arxiv_1906_02623.binomMatrix, A1, Matrix.of_apply, Fin.cases_succ,
          Fin.val_succ, Fin.coe_castSucc, one_mul]
        exact pascal1 (i:ℕ) (j:ℕ)
    have h2 : A1.det = A2.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) ?_ ?_
      · intro j
        simp [A2]
      · intro i j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [A1, A2]
        · simp only [OMA.S_arxiv_1906_02623.binomMatrix, A1, A2, Matrix.of_apply, Fin.cases_succ,
            Fin.val_succ, Fin.coe_castSucc, one_mul]
          have hp := pascal1 (i:ℕ) (j':ℕ)
          have e : (i:ℕ) + 1 + (j':ℕ) + 1 = (i:ℕ) + 1 + ((j':ℕ) + 1) := by ring
          rw [e]
          linarith
    have h3 : A2.det = (OMA.S_arxiv_1906_02623.binomMatrix n).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∀ i' : Fin n, A2 i'.succ 0 = 0 := by
        intro i'
        simp [A2]
      have h00 : A2 0 0 = 1 := by simp [A1, A2]
      have hsub : A2.submatrix (Fin.succAbove 0) Fin.succ
          = OMA.S_arxiv_1906_02623.binomMatrix n := by
        ext i' j'
        simp [A2]
      simp only [hz, h00, hsub, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Fin.val_zero, pow_zero, one_mul]
    rw [h1, h2, h3, ih]

end OMA.Aux190602623

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  exact OMA.Aux190602623.det_binom n
