import OMAStatements.S_arxiv_2111_11903
import Mathlib

open PowerSeries

theorem OMA.ar2111.rec (k m : ℕ) :
    coeff (m + 1) (catalanSeries ^ (k + 1)) =
      coeff (m + 1) (catalanSeries ^ k) + coeff m (catalanSeries ^ (k + 2)) := by
  have h : catalanSeries ^ (k + 1) = catalanSeries ^ (k + 2) * X + catalanSeries ^ k := by
    calc catalanSeries ^ (k + 1) = catalanSeries ^ k * catalanSeries := pow_succ _ _
      _ = catalanSeries ^ k * (catalanSeries ^ 2 * X + 1) := by
          rw [catalanSeries_sq_mul_X_add_one]
      _ = _ := by ring
  rw [h, map_add, coeff_succ_mul_X, add_comm]

theorem OMA.ar2111.alg (N K M c A B : ℤ) (hN : N = 2 * M + K) (hpos : 0 < N)
    (h1 : N * c = K * A + (K + 2) * B) (h2 : A * M = B * (M + K + 1)) :
    (N + 1) * c = (K + 1) * (A + B) := by
  -- here `A`, `B` play the roles of `C(N, M)` and `C(N, M - 1)`, with `K` one less than before
  have : N * ((N + 1) * c - (K + 1) * (A + B)) = 0 := by
    rw [hN] at h1 ⊢
    linear_combination (2 * M + K + 1) * h1 - 2 * h2
  rcases mul_eq_zero.mp this with h | h
  · omega
  · linarith

theorem OMA.ar2111.key : ∀ m k : ℕ,
    (2 * m + k) * coeff m (catalanSeries ^ k) = k * (2 * m + k).choose m := by
  intro m
  induction m with
  | zero =>
    intro k
    simp [coeff_zero_eq_constantCoeff, map_pow, catalanSeries_constantCoeff]
  | succ m ih =>
    intro k
    induction k with
    | zero => simp [coeff_one]
    | succ k ihk =>
      rw [OMA.ar2111.rec]
      have e1 := ihk
      have e2 := ih (k + 2)
      set N := 2 * m + k + 2 with hN
      have hN1 : 2 * (m + 1) + k = N := by omega
      have hN2 : 2 * m + (k + 2) = N := by omega
      have hN3 : 2 * (m + 1) + (k + 1) = N + 1 := by omega
      rw [hN1] at e1
      rw [hN2] at e2
      rw [hN3, Nat.choose_succ_succ]
      have hR := Nat.choose_succ_right_eq N m
      have hNm : N - m = m + k + 2 := by omega
      rw [hNm] at hR
      -- combine e1, e2 into an equation for the sum
      set c1 := coeff (m + 1) (catalanSeries ^ k)
      set c2 := coeff m (catalanSeries ^ (k + 2))
      set A := N.choose (m + 1)
      set B := N.choose m
      have h1 : N * (c1 + c2) = k * A + (k + 2) * B := by rw [mul_add, e1, e2]
      have hR' : A * (m + 1) = B * (m + 1 + k + 1) := by rw [hR]; ring
      have hNc : (N : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) + (k : ℤ) := by rw [hN]; push_cast; ring
      have hNp : (0 : ℤ) < N := by have : 0 < N := by omega
                                   exact_mod_cast this
      have := OMA.ar2111.alg N k ((m + 1 : ℕ) : ℤ) ((c1 + c2 : ℕ) : ℤ) A B hNc hNp
        (by exact_mod_cast h1) (by exact_mod_cast hR')
      push_cast at this
      have h3 : ((N + 1) * (c1 + c2) : ℤ) = ((k + 1) * (B + A) : ℤ) := by rw [this]; ring
      exact_mod_cast h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := by
  intro n l hl
  have := OMA.ar2111.key (n - l) (2 * l)
  have e : 2 * (n - l) + 2 * l = 2 * n := by omega
  rw [e] at this
  exact this
