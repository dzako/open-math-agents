import OMAStatements.S_mo_456216
import Mathlib

/-!
All terms of `iterateDist f f` are `edist y y = 0`. Symmetry comes from `edist_comm` termwise.
For the triangle inequality, each term `edist (f^[n] x) (h^[n] x)` is bounded by
`edist (f^[n] x) (g^[n] x) + edist (g^[n] x) (h^[n] x)`, and each summand by its supremum.
If `iterateDist f g = 0` then the `n = 1` terms vanish, so `f x = g x` for every `x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have h1 : ∀ k : X → X, OMA.S_mo_456216.iterateDist k k = 0 := fun k => by
    simp [OMA.S_mo_456216.iterateDist]
  refine ⟨h1 f, ?_, ?_, ⟨fun hfg => ?_, fun hfg => ?_⟩⟩
  · simp only [OMA.S_mo_456216.iterateDist, edist_comm]
  · refine iSup₂_le fun x n => ?_
    exact (edist_triangle _ ((g^[n]) x) _).trans (add_le_add
      (le_iSup₂ (f := fun x (n : ℕ) => edist ((f^[n]) x) ((g^[n]) x)) x n)
      (le_iSup₂ (f := fun x (n : ℕ) => edist ((g^[n]) x) ((h^[n]) x)) x n))
  · funext x
    have hle : edist ((f^[1]) x) ((g^[1]) x) ≤ OMA.S_mo_456216.iterateDist f g :=
      le_iSup₂ (f := fun x (n : ℕ) => edist ((f^[n]) x) ((g^[n]) x)) x 1
    rw [hfg, nonpos_iff_eq_zero, edist_eq_zero] at hle
    exact hle
  · rw [hfg]
    exact h1 g
