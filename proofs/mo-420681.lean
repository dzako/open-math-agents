import OMAStatements.S_mo_420681
import Mathlib
open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hsm hdisj hU
  have hs : ∀ b : ℝ, ∃! i, b ∈ s i := by
    intro b
    have hb : b ∈ ⋃ i, s i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hb
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) hj hi
  let φ := Set.sigmaEquiv s hs
  have hmeas : ∀ S : Set (Σ i, s i), MeasurableSet S ↔ ∀ a, MeasurableSet ((Sigma.mk (β := fun i => (s i : Type)) a) ⁻¹' S) := by
    intro S
    exact MeasurableSpace.measurableSet_iInf
  have hφ : ∀ (a : ℕ) (x : s a), φ ⟨a, x⟩ = x.val := fun a x => rfl
  refine ⟨⟨φ, ?_, ?_⟩, ?_⟩
  · intro U hU
    rw [hmeas]
    intro a
    exact measurable_subtype_coe hU
  · intro S hS
    have hS' := (hmeas S).1 hS
    have eq : φ.symm ⁻¹' S = ⋃ a, Subtype.val '' ((Sigma.mk (β := fun i => (s i : Type)) a) ⁻¹' S) := by
      ext b
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · intro h
        refine ⟨(φ.symm b).1, (φ.symm b).2, h, ?_⟩
        have := φ.apply_symm_apply b
        rw [← this]
        rfl
      · rintro ⟨a, x, hx, rfl⟩
        have : φ.symm x.val = ⟨a, x⟩ := by
          rw [← hφ a x]
          exact φ.symm_apply_apply ⟨a, x⟩
        rw [this]
        exact hx
    rw [eq]
    exact MeasurableSet.iUnion (fun a => (hsm a).subtype_image (hS' a))
  · exact continuous_sigma (fun i => continuous_subtype_val)
