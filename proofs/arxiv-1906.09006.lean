import OMAStatements.S_arxiv_1906_09006

open OMA.S_arxiv_1906_09006

/-- The operad with only the unit operation (arity one). -/
def trivOperad : Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp := fun {k} {j} c d => by
    obtain ⟨hk⟩ := c
    subst hk
    refine ⟨?_⟩
    simpa [Fin.sum_univ_one] using (d 0).down
  relabel := fun {m} {n} e c => by
    obtain ⟨hm⟩ := c
    subst hm
    refine ⟨?_⟩
    have h := Fintype.card_congr e
    simpa using h.symm
  relabel_refl := fun _ => Subsingleton.elim _ _
  relabel_trans := fun _ _ _ => Subsingleton.elim _ _
  comp_relabel := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  unit_comp := fun _ => Subsingleton.elim _ _
  comp_unit := fun _ => Subsingleton.elim _ _
  assoc := fun _ _ _ => Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  let e : EndOp trivOperad 2 :=
    { app := fun A x => x 0
      naturality := fun _ _ _ _ => rfl }
  obtain ⟨c, _⟩ := (h trivOperad 2).2 e
  have := c.down
  omega
