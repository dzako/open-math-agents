import OMAStatements.S_mo_342800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  rintro ⟨M, t, hsc, ι, h⟩
  classical
  letI : TopologicalSpace M := t
  haveI := hsc
  choose F hF using h
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis M
  let Φ : Set ℝ → Set B := fun S =>
    {s : B | (s : Set M) ⊆ F (fun x => decide (x ∈ S)) ⁻¹' {true}}
  have hopen : ∀ S : Set ℝ, IsOpen (F (fun x => decide (x ∈ S)) ⁻¹' {true}) := by
    intro S
    exact (hF _).1.isOpen_preimage {true} (@isOpen_discrete Bool ⊥ ⟨rfl⟩ _)
  have hinj : Function.Injective Φ := by
    intro S1 S2 hS
    have hU : F (fun x => decide (x ∈ S1)) ⁻¹' {true} = F (fun x => decide (x ∈ S2)) ⁻¹' {true} := by
      rw [hB.open_eq_sUnion' (hopen S1), hB.open_eq_sUnion' (hopen S2)]
      congr 1
      ext s
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hs, hsub⟩
        have : (⟨s, hs⟩ : B) ∈ Φ S1 := hsub
        rw [hS] at this
        exact ⟨hs, this⟩
      · rintro ⟨hs, hsub⟩
        have : (⟨s, hs⟩ : B) ∈ Φ S2 := hsub
        rw [← hS] at this
        exact ⟨hs, this⟩
    have hFeq : F (fun x => decide (x ∈ S1)) = F (fun x => decide (x ∈ S2)) := by
      funext y
      have := congrArg (fun U => y ∈ U) hU
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_iff_iff] at this
      cases h1 : F (fun x => decide (x ∈ S1)) y <;> cases h2 : F (fun x => decide (x ∈ S2)) y <;>
        simp_all
    ext x
    have e1 := congrFun (hF (fun x => decide (x ∈ S1))).2 x
    have e2 := congrFun (hF (fun x => decide (x ∈ S2))).2 x
    simp only [Function.comp] at e1 e2
    rw [hFeq] at e1
    rw [e1] at e2
    simpa using e2
  have h1 := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set, Cardinal.mk_set] at h1
  have h2 : Cardinal.mk B ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_le_aleph0_iff]; exact hBc.to_subtype
  have h3 : (2 : Cardinal) ^ Cardinal.mk B ≤ 2 ^ Cardinal.aleph0 :=
    Cardinal.power_le_power_left two_ne_zero h2
  rw [Cardinal.two_power_aleph0, ← Cardinal.mk_real] at h3
  have := Cardinal.cantor (Cardinal.mk ℝ)
  exact absurd (h1.trans h3) (not_le.2 this)
