import OMAStatements.S_mo_251971
import Mathlib

/-!
The statement is false for n = 0: the empty table is Latin, its determinant is the determinant
of the empty matrix, which is 1, the empty product of irreducible factors, so the Frobenius
pattern holds with r = 0. But Fin 0 carries no group structure, since a group has an element 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  obtain ⟨_, G, _⟩ := h 0 (fun i => i.elim0) ⟨fun i => i.elim0, fun j => j.elim0⟩
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      Matrix.det_isEmpty.trans (Fin.prod_univ_zero _).symm⟩
  let _ : Group (Fin 0) := G
  exact (1 : Fin 0).elim0
