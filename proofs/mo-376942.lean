import OMAStatements.S_mo_376942
import Mathlib

namespace OMA.S_mo_376942

section Proof

private lemma minor_zero (y : ℕ → ℝ) (m : ℕ) : minor y m 0 = 1 := by
  simp [minor]

private lemma minor_one (y : ℕ → ℝ) (m : ℕ) : minor y m 1 = 1 := by
  simp [minor, T]

private lemma minor_succ_succ (y : ℕ → ℝ) (m k : ℕ) :
    minor y m (k + 2) = minor y m (k + 1) - y (m + k) * minor y m k := by
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    (T y).submatrix (fun i : Fin (k + 2) => m + (i : ℕ)) (fun i : Fin (k + 2) => m + (i : ℕ))
  change M.det = minor y m (k + 1) - y (m + k) * minor y m k
  rw [Matrix.det_succ_row M (Fin.last (k + 1))]
  let j0 : Fin (k + 2) := Fin.last (k + 1)
  let j1 : Fin (k + 2) := (Fin.last k).castSucc
  have hjne : j0 ≠ j1 := by
    intro h
    have := congrArg Fin.val h
    simp [j0, j1] at this
  let f : Fin (k + 2) → ℝ := fun j =>
    (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j : ℕ)) * M (Fin.last (k + 1)) j *
      (M.submatrix (Fin.last (k + 1)).succAbove j.succAbove).det
  have hsum : (∑ j : Fin (k + 2), f j) = f j0 + f j1 := by
    rw [← Finset.sum_pair hjne]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hne0 : j ≠ j0 := fun h => hj (by simp [h])
    have hne1 : j ≠ j1 := fun h => hj (by simp [h])
    have hlt : (j : ℕ) < k := by
      have h1 : (j : ℕ) ≠ k + 1 := fun h => hne0 (Fin.ext h)
      have h2 : (j : ℕ) ≠ k := fun h => hne1 (Fin.ext h)
      omega
    have hM0 : M (Fin.last (k + 1)) j = 0 := by
      simp only [M, Matrix.submatrix_apply, T]
      simp only [Fin.val_last]
      split_ifs <;> first | rfl | omega
    simp only [f, hM0, mul_zero, zero_mul]
  change (∑ j : Fin (k + 2), f j) = _
  rw [hsum]
  dsimp only [f]
  have hterm0 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j0 : ℕ)) * M (Fin.last (k + 1)) j0 *
      (M.submatrix (Fin.last (k + 1)).succAbove j0.succAbove).det = minor y m (k + 1) := by
    have hsign : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j0 : ℕ)) = 1 := by
      simp only [j0, Fin.val_last, ← two_mul, pow_mul]
      norm_num
    have hval : M (Fin.last (k + 1)) j0 = 1 := by
      simp [M, j0, T]
    have hsub : M.submatrix (Fin.last (k + 1)).succAbove j0.succAbove =
        (T y).submatrix (fun i : Fin (k + 1) => m + (i : ℕ))
          (fun i : Fin (k + 1) => m + (i : ℕ)) := by
      ext i j
      simp [M, j0, Fin.succAbove_last]
    rw [hsign, hval, hsub, one_mul, one_mul]
    rfl
  have hterm1 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j1 : ℕ)) * M (Fin.last (k + 1)) j1 *
      (M.submatrix (Fin.last (k + 1)).succAbove j1.succAbove).det =
      -(y (m + k) * minor y m k) := by
    have hsign : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j1 : ℕ)) = -1 := by
      have heq : (Fin.last (k + 1) : ℕ) + (j1 : ℕ) = 2 * k + 1 := by
        simp [j1]; omega
      rw [heq, pow_succ, pow_mul]
      norm_num
    have hval : M (Fin.last (k + 1)) j1 = 1 := by
      simp only [M, j1, Matrix.submatrix_apply, Fin.val_last, Fin.val_castSucc, T]
      split_ifs <;> first | rfl | omega
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      M.submatrix (Fin.last (k + 1)).succAbove j1.succAbove
    have hj1last : j1.succAbove (Fin.last k) = Fin.last (k + 1) := by
      ext
      simp only [j1, Fin.succAbove, Fin.val_last]
      split_ifs with h
      · exact absurd h (lt_irrefl _)
      · simp
    have hNdet : N.det = y (m + k) * minor y m k := by
      rw [Matrix.det_succ_column N (Fin.last k)]
      rw [Finset.sum_eq_single (Fin.last k)]
      · have hs2 : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
          simp only [Fin.val_last, ← two_mul, pow_mul]
          norm_num
        have hNval : N (Fin.last k) (Fin.last k) = y (m + k) := by
          simp only [N, Matrix.submatrix_apply, Fin.succAbove_last, hj1last, M,
            Fin.val_castSucc, Fin.val_last, T]
          split_ifs <;> first | rfl | omega
        have hNsub : N.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
            (T y).submatrix (fun i : Fin k => m + (i : ℕ)) (fun i : Fin k => m + (i : ℕ)) := by
          ext i j
          have hj1j : (j1.succAbove j.castSucc : ℕ) = (j : ℕ) := by
            simp only [j1, Fin.succAbove]
            split_ifs with h
            · simp
            · exfalso
              apply h
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]
              exact j.isLt
          simp only [N, M, Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, hj1j]
        rw [hs2, hNval, hNsub, one_mul]
        rfl
      · intro i _ hine
        have hilt : (i : ℕ) < k := by
          have hne : (i : ℕ) ≠ k := fun h => hine (Fin.ext h)
          omega
        have hNi0 : N i (Fin.last k) = 0 := by
          simp only [N, M, Matrix.submatrix_apply, Fin.succAbove_last, hj1last, T]
          rw [Fin.val_castSucc, Fin.val_last]
          split_ifs <;> first | rfl | omega
        rw [hNi0, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsign, hval, hNdet]
    ring
  rw [hterm0, hterm1]
  ring

private theorem solution_aux :
    ∀ y : ℕ → ℝ, (∀ i, 1 ≤ i → 0 < y i) →
      ((∀ n, 1 ≤ n → 0 < minor y 1 n) ↔
        ∀ m n, 1 ≤ m → m ≤ n → 0 < minor y m (n - m + 1)) := by
  intro y hy
  constructor
  · intro hlead
    have hD1 : ∀ k : ℕ, 0 < minor y 1 k := by
      intro k
      cases k with
      | zero => rw [minor_zero]; norm_num
      | succ k' => exact hlead (k' + 1) (Nat.succ_pos _)
    let r : ℕ → ℝ := fun k => minor y 1 (k + 1) / minor y 1 k
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k => div_pos (hD1 (k + 1)) (hD1 k)
    have hr_rec : ∀ k : ℕ, r (k + 1) = 1 - y (k + 1) / r k := by
      intro k
      have h0 : minor y 1 k ≠ 0 := ne_of_gt (hD1 k)
      have h1 : minor y 1 (k + 1) ≠ 0 := ne_of_gt (hD1 (k + 1))
      have hrec := minor_succ_succ y 1 k
      rw [add_comm 1 k] at hrec
      simp only [r]
      rw [hrec]
      field_simp
    have hr_le : ∀ k : ℕ, r k ≤ 1 := by
      intro k
      cases k with
      | zero =>
        change minor y 1 1 / minor y 1 0 ≤ 1
        rw [minor_one, minor_zero]
        norm_num
      | succ k' =>
        rw [hr_rec k']
        have hpos : 0 < y (k' + 1) / r k' := div_pos (hy (k' + 1) (Nat.succ_pos _)) (hr_pos k')
        linarith
    have hind : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ,
        0 < minor y m k ∧ r (m - 1 + k) ≤ minor y m (k + 1) / minor y m k := by
      intro m hm k
      induction k with
      | zero =>
        refine ⟨by rw [minor_zero]; norm_num, ?_⟩
        rw [minor_one, minor_zero, div_one]
        exact hr_le (m - 1 + 0)
      | succ k ih =>
        obtain ⟨hDk, hrat⟩ := ih
        have hDk1_pos : 0 < minor y m (k + 1) := by
          have hrp : 0 < r (m - 1 + k) := hr_pos _
          have hpos : 0 < minor y m (k + 1) / minor y m k := lt_of_lt_of_le hrp hrat
          exact (div_pos_iff_of_pos_right hDk).mp hpos
        refine ⟨hDk1_pos, ?_⟩
        have hidx : m - 1 + (k + 1) = (m - 1 + k) + 1 := by omega
        have hidx2 : (m - 1 + k) + 1 = m + k := by omega
        rw [hidx, hr_rec (m - 1 + k), hidx2]
        have hrec := minor_succ_succ y m k
        have hDk1_ne : minor y m (k + 1) ≠ 0 := ne_of_gt hDk1_pos
        have hDk_ne : minor y m k ≠ 0 := ne_of_gt hDk
        have hdiv_eq : minor y m (k + 2) / minor y m (k + 1) =
            1 - y (m + k) / (minor y m (k + 1) / minor y m k) := by
          rw [hrec]
          field_simp
        rw [hdiv_eq]
        have hypos : 0 < y (m + k) := hy (m + k) (by omega)
        have hdiv_le : y (m + k) / (minor y m (k + 1) / minor y m k) ≤
            y (m + k) / r (m - 1 + k) :=
          div_le_div_of_nonneg_left (le_of_lt hypos) (hr_pos _) hrat
        linarith
    intro m n hm hmn
    exact (hind m hm (n - m + 1)).1
  · intro hall n hn
    have h := hall 1 n le_rfl hn
    simpa [Nat.sub_add_cancel hn] using h

end Proof

end OMA.S_mo_376942

theorem OMA.solution : type_of% @OMA.S_mo_376942.main := OMA.S_mo_376942.solution_aux
