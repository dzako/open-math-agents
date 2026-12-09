import OMAStatements.S_mo_301744
import Mathlib

/-!
For a fixed code `x` the set of codes `y` with both tests `(x, y)` and `(y, x)` positive is open,
being an intersection of preimages of the open point `true` under continuous maps. By
reflexivity and antisymmetry this set is the singleton of `x`. Hence the set of codes is a
discrete subspace of the real line, and a discrete second countable space is countable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hcont hrefl hanti
  have hsing : ∀ x : codes, IsOpen ({x} : Set codes) := by
    intro x
    have hc1 : Continuous fun y : codes => leTest (x, y) :=
      hcont.comp (Continuous.prodMk_right x)
    have hc2 : Continuous fun y : codes => leTest (y, x) :=
      hcont.comp (Continuous.prodMk_left x)
    have h1 : IsOpen {y : codes | leTest (x, y) = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage hc1
    have h2 : IsOpen {y : codes | leTest (y, x) = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage hc2
    have heq : ({x} : Set codes) =
        {y | leTest (x, y) = true} ∩ {y | leTest (y, x) = true} := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact ⟨hrefl x, hrefl x⟩
      · rintro ⟨hy1, hy2⟩
        exact (hanti x y hy1 hy2).symm
    rw [heq]
    exact h1.inter h2
  have hdisc : DiscreteTopology codes := discreteTopology_iff_isOpen_singleton.2 hsing
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
