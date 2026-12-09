import OMAReductions.R_oeis_a060064_R2
import Mathlib

/-!
Step H1 of reduction oeis-a060064.R2: the greedy sequence is pointwise minimal. By induction,
`a k ≤ b k` gives `a k + k ≤ b (k+1)`, and `b (k+1)` starts a run of `k+1` composites, so it lies
in the set whose infimum defines `a (k+1)`.
-/

theorem OMA.solution : OMA.R_oeis_a060064_R2.H1 := by
  intro b n hn h1 hstep hcomp
  have key : ∀ k, 0 < k → k ≤ n → OMA.S_oeis_a060064.a k ≤ b k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [OMA.S_oeis_a060064.a]
        exact h1
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have ih' := ih (by omega) (by omega)
        have hb := hstep (m + 1) (by omega) (by omega)
        simp only [OMA.S_oeis_a060064.a]
        apply Nat.sInf_le
        exact ⟨by omega, fun i hi => hcomp (m + 2) (by omega) hk i hi⟩
  exact key n hn le_rfl
