import OMAStatements.S_oeis_a347840
import Mathlib

namespace OMA.Aux347840

theorem aux : ∀ k n : ℕ, 1 ≤ n → OMA.S_oeis_a347840.aAux k n < 2 * n := by
  intro k
  induction k with
  | zero => intro n hn; simp only [OMA.S_oeis_a347840.aAux]; omega
  | succ k ih =>
    intro n hn
    simp only [OMA.S_oeis_a347840.aAux]
    split_ifs with h
    · have h1 : 1 ≤ (n + 1) / 4 := by omega
      have := ih ((n + 1) / 4) h1
      omega
    · omega

end OMA.Aux347840

theorem OMA.solution : type_of% @OMA.S_oeis_a347840.main := by
  intro n hn
  exact OMA.Aux347840.aux n n hn
