import OMAStatements.S_arxiv_2510_11015
import Mathlib

open OMA.S_arxiv_2510_11015

private theorem dom {n : ℕ} (event : ℕ → Event n) (initial : ℕ) (j : Fin n) :
    ∀ k, queueLength event none initial k ≤ queueLength event (some j) initial k := by
  intro k
  induction k with
  | zero => simp [queueLength]
  | succ k ih =>
    have e1 : ∀ o : Option (Fin n), queueLength event o initial (k + 1) =
        match event k with
        | .arrival => queueLength event o initial k + 1
        | .completion i => queueLength event o initial k - (if o = some i then 0 else 1) :=
      fun o => rfl
    rw [e1, e1]
    rcases event k with _ | i
    · simp only
      omega
    · simp only
      by_cases h : j = i
      · subst h; simp; omega
      · have : (some j = some i) = False := by simp [h]
        simp [h]
        omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  exact dom event initial j _
