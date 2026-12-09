import OMAStatements.S_mo_201773
import Mathlib

/-!
(→) The irreducible connected component C lies in an irreducible component Z, which is
preconnected and contains x, so C = Z; a component W meeting Z gives a preconnected
union W ∪ Z inside C = Z, and maximality of W forces W = Z.
(←) The complement of Z is the finite union of the other (closed) components, so Z is
clopen; hence C ⊆ Z, and Z ⊆ C since Z is preconnected. So C = Z is irreducible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  have pc : ∀ Z ∈ irreducibleComponents X, IsPreconnected Z := fun Z hZ =>
    hZ.1.isPreirreducible.isPreconnected
  constructor
  · intro hC
    obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hC
    have hxZ : x ∈ Z := hCZ mem_connectedComponent
    refine ⟨Z, hZ, hxZ, fun W hW hWZ => Set.disjoint_left.mpr (fun y hyW hyZ => ?_)⟩
    have hU := IsPreconnected.union y hyW hyZ (pc W hW) (pc Z hZ)
    have hsub : W ∪ Z ⊆ connectedComponent x :=
      hU.subset_connectedComponent (Set.mem_union_right W hxZ)
    have hWZ' : W ⊆ Z := fun w hw => hCZ (hsub (Set.mem_union_left Z hw))
    exact hWZ (le_antisymm hWZ' (hW.2 hZ.1 hWZ'))
  · rintro ⟨Z, hZ, hxZ, hdis⟩
    have hZC : Z ⊆ connectedComponent x := (pc Z hZ).subset_connectedComponent hxZ
    have hcl : IsClosed (⋃ W ∈ irreducibleComponents X \ {Z}, W) :=
      Set.Finite.isClosed_biUnion (s := irreducibleComponents X \ {Z}) (f := fun W => W)
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff
        (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)
    have heq : (⋃ W ∈ irreducibleComponents X \ {Z}, W) = Zᶜ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff,
        exists_prop]
      constructor
      · rintro ⟨W, ⟨hW, hWZ⟩, hyW⟩ hyZ
        exact Set.disjoint_left.mp (hdis W hW hWZ) hyW hyZ
      · intro hyZ
        refine ⟨irreducibleComponent y,
          ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
        rintro rfl
        exact hyZ mem_irreducibleComponent
    have hop : IsOpen Z := by
      rw [← isClosed_compl_iff, ← heq]
      exact hcl
    have hCZ := IsClopen.connectedComponent_subset
      ⟨isClosed_of_mem_irreducibleComponents Z hZ, hop⟩ hxZ
    rw [Set.Subset.antisymm hCZ hZC]
    exact hZ.1
