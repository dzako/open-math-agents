import OMAStatements.S_mo_470992
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  refine ⟨![true, true, false], id, CompleteLatticeHom.setPreimage ![true, false, false],
    ?_, Function.surjective_id, ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  · rw [CompleteLatticeHom.coe_setPreimage]
    apply Set.preimage_injective.mpr
    intro b
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨k, hk, hkj⟩
    have h1 := hkj {false}
    have e1 : (CompleteLatticeHom.setPreimage ![true, false, false]) ({false} : Set Bool) =
        ({1} : Set (Fin 3)) ∪ {2} := by
      rw [CompleteLatticeHom.setPreimage_apply]
      ext x
      fin_cases x <;> simp
    have e2 : ((![true, true, false] : Fin 3 → Bool) ∘ id) ⁻¹' ({false} : Set Bool) = {2} := by
      ext x
      fin_cases x <;> simp
    rw [e1, e2] at h1
    have hu : k ({1} ∪ {2}) = k {1} ∪ k {2} := map_sup k {1} {2}
    rw [hu] at h1
    have hb : k ∅ = ∅ := map_bot k
    have n1 : k {1} ≠ ∅ := fun h => by
      have := hk (h.trans hb.symm)
      simp at this
    have n2 : k {2} ≠ ∅ := fun h => by
      have := hk (h.trans hb.symm)
      simp at this
    have s1 : k {1} ⊆ {2} := by
      intro z hz
      have h5 : z ∈ k {1} ∪ k {2} := Or.inl hz
      rwa [h1] at h5
    have s2 : k {2} ⊆ {2} := by
      intro z hz
      have h5 : z ∈ k {1} ∪ k {2} := Or.inr hz
      rwa [h1] at h5
    have k1 := (Set.subset_singleton_iff_eq.mp s1).resolve_left n1
    have k2 := (Set.subset_singleton_iff_eq.mp s2).resolve_left n2
    have h3 := hk (k1.trans k2.symm)
    have h4 := congrArg (fun s : Set (Fin 3) => (1 : Fin 3) ∈ s) h3
    simp at h4
