import OMAStatements.S_mo_446985
import Mathlib

open OMA.S_mo_446985

namespace OMA.X_mo_446985

private lemma run_add (ord c : List ℕ) (s t : ℕ) :
    run ord c (s + t) = (run ord c s).bind (fun d => run ord d t) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero]
    cases h : run ord c s <;> simp [run, h]
  | succ t ih =>
    rw [Nat.add_succ, run, ih]
    cases h : run ord c s <;> simp [run, h]

private lemma cycle {ord c : List ℕ} {p : ℕ} (hp : 0 < p)
    (hr : run ord c p = some c) : IsPMM ord c := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : p ≤ t
    · rw [← Nat.add_sub_of_le ht, run_add, hr]
      exact ih (t - p) (by omega)
    · cases he : run ord c t with
      | some c' => simp
      | none =>
        have hadd : t + (p - t) = p := by omega
        rw [← hadd, run_add, he] at hr
        simp at hr

end OMA.X_mo_446985

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨[1, 2], [1, 1], by decide, by decide, OMA.X_mo_446985.cycle (p := 2) (by decide) (by decide)⟩
  · exact ⟨[3, 1, 2, 4], [2, 1, 1, 1], by decide, by decide,
      OMA.X_mo_446985.cycle (p := 6) (by decide) (by decide)⟩
  · exact ⟨[5, 3, 1, 4, 6, 2], [0, 2, 1, 1, 4, 2], by decide, by decide,
      OMA.X_mo_446985.cycle (p := 12) (by decide) (by decide)⟩
  · exact ⟨[1, 6, 8, 7, 3, 4, 5, 2], [1, 1, 8, 3, 3, 1, 1, 0], by decide, by decide,
      OMA.X_mo_446985.cycle (p := 30) (by decide) (by decide)⟩
