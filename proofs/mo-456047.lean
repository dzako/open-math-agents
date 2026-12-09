import OMAStatements.S_mo_456047
import Mathlib

namespace OMA.P456047

open CategoryTheory CategoryTheory.Limits OMA.S_mo_456047

universe u

theorem no_obj (X : LindelofHausdorff.{u} 0) : False := by
  obtain ⟨s, hs, _⟩ := X.property.1 (ι := PUnit.{u + 1}) (fun _ => Set.univ)
    (fun _ => isOpen_univ) (by intro x _; exact Set.mem_iUnion.2 ⟨PUnit.unit, trivial⟩)
  exact absurd hs (not_lt.2 zero_le)

end OMA.P456047

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456047.main) := by
  intro h
  have h1 := (h 0).1
  exact OMA.P456047.no_obj (⊤_ (OMA.S_mo_456047.LindelofHausdorff 0)ᵒᵖ).unop
