import OMAStatements.S_arxiv_1801_07200
import Mathlib

namespace OMA.P_arxiv_1801_07200

open OMA.S_arxiv_1801_07200

theorem wall_iff (e : ℕ) (ci cj hi hj : ℤ) :
    (∃ m : ℤ, hi - hj = ci - cj + m * e) ↔
      ((ci - hi : ℤ) : ZMod e) = ((cj - hj : ℤ) : ZMod e) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩

theorem solution_main : type_of% @OMA.S_arxiv_1801_07200.main := by
  intro n l e _ _ _ charge _ tableau k _ i j _
  exact wall_iff e (charge i) (charge j) (height tableau k i) (height tableau k j)

end OMA.P_arxiv_1801_07200

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200.main :=
  OMA.P_arxiv_1801_07200.solution_main
