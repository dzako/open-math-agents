import OMAStatements.S_mo_78405

namespace OMA.S_mo_78405

/-- The outside arcs of a one-crossing curl pair ports 0 with 1 and 2 with 3. -/
private def curl : Diagram where
  n := 1
  outside := Equiv.prodCongr (Equiv.refl (Fin 1))
    ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3))
  incoming d := d.2 == 0 || d.2 == 3
  overInfo _ := false
  resolution _ := none

private def crossing : Fin curl.n := ⟨0, by decide⟩

private theorem planarCurl : curl.planarKnot := by
  unfold Diagram.planarKnot Diagram.oriented Diagram.knot
  decide +kernel

/-- The oriented smoothing pairs the same ports as the outside arcs. -/
private theorem orientedSmoothing : (curl.smooth crossing true).oriented := by
  unfold Diagram.oriented
  decide +kernel

private theorem smoothingSplits : ¬ (curl.smooth crossing true).knot := by
  unfold Diagram.knot
  decide +kernel

end OMA.S_mo_78405

open OMA.S_mo_78405 in
theorem OMA.solution : type_of% @OMA.S_mo_78405.main := by
  rintro ⟨C, category, diagram, knots, covers, arrows⟩
  obtain ⟨X, hx⟩ := covers curl planarCurl
  have witness : ∃ c : Fin (diagram X).n, (diagram X).resolution c = none ∧
      ((diagram X).smooth c true).oriented ∧ ¬ ((diagram X).smooth c true).knot := by
    rw [hx]
    exact ⟨crossing, rfl, orientedSmoothing, smoothingSplits⟩
  obtain ⟨c, unresolved, oriented, splits⟩ := witness
  obtain ⟨Y, hy, _⟩ := arrows X c true unresolved oriented
  exact splits (hy ▸ knots Y)
