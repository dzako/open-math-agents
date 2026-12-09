import OMAStatements.S_mo_273643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  classical
  let U := rows.biUnion (fun i => (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true))
  refine ⟨Finset.univ \ U, ?_, ?_⟩
  · have hU : U.card ≤ rows.card * d := by
      calc U.card ≤ ∑ i ∈ rows, ((Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ rows, d := Finset.sum_le_sum (fun i _ => hA i)
        _ = rows.card * d := by simp
    rw [Finset.card_univ_diff, Fintype.card_fin]
    omega
  · intro i hi j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hj
    simpa using hj i hi
