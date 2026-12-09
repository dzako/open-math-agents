import OMAStatements.S_mo_275039
import Mathlib

/-! Disproof: the definition of `IsSymplectomorphism` only asks for `InvOn g f A B`, smoothness
and a symplectic derivative; it does not ask `f` to map `A` onto `B`. So `f = g = id` with
`B = univ` (open and star convex) is a symplectomorphism in this sense for every `A`. -/

open OMA.S_mo_275039 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, _, _, _, A, _, _, _, h⟩
  apply h Set.univ 0 id id isOpen_univ (starConvex_univ 0)
  refine ⟨contDiffOn_id, contDiffOn_id, ⟨fun x _ => rfl, fun y _ => rfl⟩, ?_⟩
  intro x _
  rw [fderiv_id]
  have : (ContinuousLinearMap.id ℝ (E n)).toLinearMap = LinearMap.id := rfl
  rw [this, LinearMap.toMatrix'_id]
  exact (symplecticGroup n ℝ).one_mem
