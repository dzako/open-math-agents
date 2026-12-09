import OMAStatements.S_arxiv_2503_04255
import Mathlib

open MeasureTheory

namespace OMA.P_arxiv_2503_04255

open MeasureTheory OMA.S_arxiv_2503_04255

theorem solution_main : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [starPair, separable, Matrix.hadamard_apply]
  have h : (fun z : ℝ × ℝ => (f i z.1 * g i z.2) * (r j z.1 * u j z.2)) =
      fun z : ℝ × ℝ => (f i z.1 * r j z.1) * (g i z.2 * u j z.2) := by
    funext z; ring
  rw [h]
  exact integral_prod_mul (μ := volume) (ν := volume)
    (fun x => f i x * r j x) (fun y => g i y * u j y)

end OMA.P_arxiv_2503_04255

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main :=
  OMA.P_arxiv_2503_04255.solution_main
