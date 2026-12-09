import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1
import Mathlib

-- Step mse-1595838.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-1595838.R1.H2.R1.H2.R1

/-!
Bridge. For `n < m ≤ 2 n` with `n ∤ m`, put `k = m - n`. Then `1 ≤ k`, and `k < n` because
`m = 2 n` would make `n` divide `m`. So `m = n + k` is covered by the hypothesis.
-/

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1
  intro h n m hn hnm hm hdiv
  have hlt : m < 2 * n := by
    rcases Nat.lt_or_ge m (2 * n) with h1 | h1
    · exact h1
    · exfalso; apply hdiv; exact ⟨2, by omega⟩
  have := h n (m - n) hn (by omega) (by omega)
  rwa [show n + (m - n) = m by omega] at this
