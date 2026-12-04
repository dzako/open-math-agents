import OMAStatements.S_mo_392310
import Mathlib

/-!
# A feasible system `A y ≥ b` with nonnegative `A` has infinitely many integer solutions

If `x` is a solution then so is `x + (k, ..., k)` for every natural `k`, because the entries of
`A` are nonnegative; these points are pairwise different since there is at least one coordinate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392310.main := by
  intro m n hn A b x hx
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => fun j => x j + (k : ℤ)) ?_ ?_
  · intro k1 k2 h
    have h0 := congrFun h ⟨0, hn⟩
    simpa using h0
  · intro k i
    show b i ≤ ∑ j, (A i j : ℤ) * (x j + (k : ℤ))
    have h1 : ∑ j, (A i j : ℤ) * (x j + (k : ℤ)) =
        ∑ j, (A i j : ℤ) * x j + ∑ j, (A i j : ℤ) * (k : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : 0 ≤ ∑ j, (A i j : ℤ) * (k : ℤ) := Finset.sum_nonneg (fun j _ => by positivity)
    linarith [hx i]
