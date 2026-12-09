import OMAStatements.S_arxiv_2611_09301
import Mathlib

namespace OMA.P_arxiv_2611_09301

open OMA.S_arxiv_2611_09301

lemma sub_succ_succ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).submatrix Fin.succ Fin.succ =
      energyBlock V N α E (k + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ]
  have h1 : (k + 2 - 1 - (i.val + 1)) = (k + 1 - 1 - i.val) := by omega
  rw [h1]
  by_cases h : i.val = j.val
  · simp [h]
  · have h' : ¬ (i.val + 1 = j.val + 1) := by omega
    rw [if_neg h', if_neg h]
    by_cases g : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have g' : i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1 := by omega
      rw [if_pos g, if_pos g']
    · have g' : ¬ (i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1) := by omega
      rw [if_neg g, if_neg g']

lemma sub_two (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
        Fin.succ Fin.succ =
      energyBlock V N α E k := by
  ext i j
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ]
  have hs : ((1 : Fin (k + 2)).succAbove j.succ).val = j.val + 2 := by
    rw [Fin.succAbove_of_le_castSucc]
    · simp
    · rw [Fin.le_iff_val_le_val]; simp
  rw [hs]
  have h1 : (k + 2 - 1 - (i.val + 1 + 1)) = (k - 1 - i.val) := by omega
  rw [h1]
  by_cases h : i.val = j.val
  · simp [h]
  · have h' : ¬ (i.val + 1 + 1 = j.val + 2) := by omega
    rw [if_neg h', if_neg h]
    by_cases g : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have g' : i.val + 1 + 1 + 1 = j.val + 2 ∨ j.val + 2 + 1 = i.val + 1 + 1 := by omega
      rw [if_pos g, if_pos g']
    · have g' : ¬ (i.val + 1 + 1 + 1 = j.val + 2 ∨ j.val + 2 + 1 = i.val + 1 + 1) := by omega
      rw [if_neg g, if_neg g']

lemma entry_far (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) {n : ℕ} (i j : Fin n)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : energyBlock V N α E n i j = 0 := by
  simp only [energyBlock]
  rw [if_neg (by omega), if_neg (by omega)]

lemma expand_row {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)
    (h : ∀ j : Fin k, M 0 j.succ.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det
      - M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun j _ => by rw [h j]; ring)]
  simp only [Fin.val_zero, Fin.succAbove_zero, pow_zero, one_mul, add_zero,
    Fin.succ_zero_eq_one]
  rw [Fin.val_one]
  ring

lemma expand_col {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (h : ∀ i : Fin k, B i.succ 0 = 0) :
    B.det = B 0 0 * (B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun i _ => by rw [h i]; ring)]
  simp

lemma recur (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).det =
      (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
        (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  have hB : ∀ i : Fin k,
      ((energyBlock V N α E (k + 2)).submatrix Fin.succ (Fin.succAbove 1)) i.succ 0 = 0 := by
    intro i
    rw [Matrix.submatrix_apply, Fin.succAbove_ne_zero_zero (by simp)]
    exact entry_far V N α E _ _ (Or.inr (by simp))
  rw [expand_row _ (fun j => entry_far V N α E _ _ (Or.inl (by simp))),
    expand_col _ hB, sub_succ_succ, sub_two]
  rw [Matrix.submatrix_apply, Fin.succAbove_ne_zero_zero (by simp)]
  simp only [energyBlock, Fin.val_succ, Fin.val_zero, Fin.val_one]
  norm_num
  ring_nf

theorem solution_main : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨Matrix.det_isEmpty, fun _ => ?_, fun k _ => recur V N α E k⟩
  rw [Matrix.det_unique]
  simp [energyBlock]

end OMA.P_arxiv_2611_09301

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main :=
  OMA.P_arxiv_2611_09301.solution_main
