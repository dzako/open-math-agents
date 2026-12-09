import OMAStatements.S_mo_299754
import Mathlib

open OMA.S_mo_299754 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299754.main) := by
  intro h
  let Y : S3 → ℂ := fun l => (l.val.1.re : ℂ)
  let j : S3 := ⟨(0,1), by simp⟩
  obtain ⟨f,hf,law⟩ := h 1 Y ⟨X 0, isHomogeneous_X _ 0, Finset.sum_eq_zero fun i _ => by
      by_cases hi : i = 0 <;> simp [pderiv_X, hi, eq_comm], fun l => by simp [coords, Y]⟩
    fun hh => by simpa [Y] using congrFun hh ⟨(1,0), by simp⟩
  exact hf (by ext z; simpa [act, j, Y] using law j (z.2,-z.1))
