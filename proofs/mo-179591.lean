import OMAStatements.S_mo_179591
import Mathlib

/-!
A set with compact closure is totally bounded, and a totally bounded set has, for every entourage,
a finite net made of its own points. Applied to the entourage `dist < r` this is the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro E M _ _ _ _ _ _ _ p ε _ hK r hr
  have htb : TotallyBounded (OMA.S_mo_179591.neighborhood (E := E) p ε) :=
    hK.totallyBounded.subset subset_closure
  obtain ⟨t, hts, htf, hcov⟩ := htb.exists_subset (Metric.dist_mem_uniformity hr)
  exact ⟨t, htf, hts, hcov⟩
