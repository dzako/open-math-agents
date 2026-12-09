import OMAStatements.S_mo_215792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hfr x hx t ht
  have hSc : IsClosed {s : ℝ | φ s x ∈ N} := hN.preimage (hcont x)
  have key : Set.Icc 0 t ⊆ {s : ℝ | φ s x ∈ N} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hSc.inter isClosed_Icc)
    · show φ 0 x ∈ N
      rw [h0]; exact hInit hx
    · intro s ⟨hsS, hs⟩
      have hs0 : (0:ℝ) ≤ s := hs.1
      have hmem : φ s x ∈ N := hsS
      by_cases hint : φ s x ∈ interior N
      · have hop : IsOpen ((fun r => φ r x) ⁻¹' interior N) := isOpen_interior.preimage (hcont x)
        have : (fun r => φ r x) ⁻¹' interior N ∈ nhds s := hop.mem_nhds hint
        have hsub : (fun r => φ r x) ⁻¹' interior N ⊆ {s : ℝ | φ s x ∈ N} :=
          fun r hr => interior_subset (s := N) hr
        exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset this hsub)
      · have hfront : φ s x ∈ frontier N := by
          rw [frontier, hN.closure_eq]; exact ⟨hmem, hint⟩
        obtain ⟨δ, hδ, hδs⟩ := hfr x hx s hs0 hfront
        have hIoo : Set.Ioo s (s + δ) ∈ nhdsWithin s (Set.Ioi s) := by
          first
          | exact Ioo_mem_nhdsGT (by linarith)
          | exact Ioo_mem_nhdsWithin_Ioi' (by linarith)
        apply Filter.mem_of_superset hIoo
        intro r hr
        show φ r x ∈ N
        have h1 : r = (r - s) + s := by ring
        rw [h1, hadd]
        exact hδs (r - s) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact key ⟨ht, le_refl t⟩
