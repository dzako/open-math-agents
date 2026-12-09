import OMAStatements.S_mo_339826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G ⟨c⟩
  set O : V → V → Prop := fun u v => G.Adj u v ∧ c v = c u + 1
  refine ⟨O, ⟨fun _ _ h => h.1, fun u v huv => ?_⟩, ?_⟩
  · have hne : c u ≠ c v := c.valid huv
    have hvu : G.Adj v u := huv.symm
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      have ha : c u = c u + 1 + 1 := by rw [← h1]; exact h2
      revert ha
      generalize c u = a
      fin_cases a <;> decide
    · intro hnot
      refine ⟨huv, ?_⟩
      have hne2 : c u ≠ c v + 1 := fun h => hnot ⟨hvu, h⟩
      revert hne hne2
      generalize c u = a
      generalize c v = b
      fin_cases a <;> fin_cases b <;> decide
  · rintro ⟨p, x, _, hadj_end, hbad⟩
    have hcol : ∀ k ≤ p, c (x (2 * k)) = c (x 0) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hklt : k < p := by omega
        obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hbad k hklt
        have heq : c (x (2 * k + 2)) = c (x (2 * k)) := by
          have h12 : c (x (2 * k + 2)) + 1 = c (x (2 * k)) + 1 := by
            rw [← h2, h1]
          exact add_right_cancel h12
        have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep, heq, ih (by omega)]
    exact c.valid hadj_end (hcol p (le_refl p))
