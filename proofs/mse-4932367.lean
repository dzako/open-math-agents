import OMAStatements.S_mse_4932367
import Mathlib

open OMA.S_mse_4932367 in
theorem OMA.key {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  rcases c with ⟨tape, head, state⟩
  cases state with
  | none => rfl
  | some q =>
    rcases hM : M q (tape head) with ⟨color, right, s⟩
    have hq : (Fin.castSucc q).val < n := q.isLt
    simp only [step, lift, extend, Option.map_some, Fin.val_castSucc, q.isLt, dif_pos, Fin.eta, hM]

open OMA.S_mse_4932367 in
theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  have h1 : run (extend M) (lift c) t = lift (run M c t) := by
    induction t with
    | zero => rfl
    | succ k ih => simp only [run, ih, OMA.key]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp [lift]
