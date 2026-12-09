import OMAStatements.S_mo_225408
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · rintro hd S hS ⟨g, hg⟩
    have hsub : Set.range f ⊆ (S : Set B) := by
      rintro _ ⟨a, rfl⟩
      rw [← hg]; exact (g a).2
    have hcl : closure (Set.range f) ⊆ (S : Set B) := closure_minimal hsub hS
    rw [hd.closure_eq] at hcl
    exact eq_top_iff.mpr (fun x _ => hcl (Set.mem_univ x))
  · intro h
    set S := (f : A →ₐ[R] B).range.topologicalClosure with hSdef
    have hmem : ∀ a, f a ∈ S := fun a =>
      Subalgebra.le_topologicalClosure _ ((f : A →ₐ[R] B).mem_range_self a)
    have hS := h S (Subalgebra.isClosed_topologicalClosure _)
      ⟨f.codRestrict S hmem, by ext a; rfl⟩
    rw [DenseRange, dense_iff_closure_eq]
    have := congrArg (fun T : Subalgebra R B => (T : Set B)) hS
    simpa [hSdef] using this
