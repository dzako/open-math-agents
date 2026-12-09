import OMAStatements.S_arxiv_2609_28498
import Mathlib

namespace OMA.P_arxiv_2609_28498

open OMA.S_arxiv_2609_28498

theorem solution_main : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  set q : Coord := ![r, s, ρ, a] with hq
  have h1 : HasDerivAt x t (q 1) := by simpa [hq] using hx
  have h3 : HasDerivAt y u (q 3) := by simpa [hq] using hy
  have hA := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 q).smul
    (h1.hasFDerivAt.comp q (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 q))
  have hB := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 q).smul
    (h3.hasFDerivAt.comp q (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 q))
  have hF := hA.sub hB
  have hfun : (fun p : Coord => p 0 • x (p 1) - p 2 • y (p 3)) =
      ((fun p : Coord => p 0) • (x ∘ fun p : Coord => p 1)) -
        ((fun p : Coord => p 2) • (y ∘ fun p : Coord => p 3)) := by
    funext p; simp
  unfold jacobian
  rw [hfun, hF.fderiv]
  have hdet : (Matrix.of (fun i j => ![x s, r • t, -(y a), -(ρ • u)] j i)).det =
      r * ρ * (Matrix.of ![x s, t, y a, u]).det := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have key : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
      M = Matrix.of (fun i j => ![x s, r • t, -(y a), -(ρ • u)] j i) →
      |M.det| = r * ρ * |(Matrix.of ![x s, t, y a, u]).det| := by
    intro M hM
    rw [hM, hdet, abs_mul, abs_of_pos (mul_pos hr hρ)]
  apply key
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hq]

end OMA.P_arxiv_2609_28498

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main :=
  OMA.P_arxiv_2609_28498.solution_main
