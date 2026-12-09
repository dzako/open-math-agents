import OMAStatements.S_oeis_a275122

open OMA.S_oeis_a275122

namespace OMA.P_oeis_a275122

theorem len3 : (oddCells (2 ^ 2 - 1)).length = 25 := by
  decide

theorem not_pow (d : ℕ) : 7 ^ d ≠ 25 := by
  rcases d with _ | _ | d
  · decide
  · decide
  · intro h
    rw [Nat.pow_succ, Nat.pow_succ] at h
    have hp : 0 < 7 ^ d := Nat.pow_pos (by decide)
    omega

end OMA.P_oeis_a275122

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275122.main) := by
  intro h
  obtain ⟨d, e, _, _, _, _, _⟩ := h 2
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin, OMA.P_oeis_a275122.len3] at hc
  exact OMA.P_oeis_a275122.not_pow d hc.symm
