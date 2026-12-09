import OMAStatements.S_mo_433204
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_433204.main := by
  classical
  refine fun X P _ => ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := h x
    have H (m : Fin n → ℕ) : e (∑ i, m i • e.symm (Pi.single i 1)) = m := by
      ext j
      simp [map_sum, Pi.single_apply]
    exact ⟨n, _, fun a => ⟨e a, e.injective (H _), fun m hm => (H m).symm.trans (congrArg e hm)⟩⟩
  obtain ⟨k, b, hb⟩ := h x
  exact ⟨k, ⟨(AddEquiv.ofBijective (F := (Fin k → ℕ) →+ P x) ⟨⟨fun m => ∑ i, m i • b i, by simp⟩, fun m n => by simp [add_nsmul, Finset.sum_add_distrib]⟩ ⟨fun m n hmn => (hb _).unique hmn rfl, fun a => (hb a).exists⟩).symm⟩⟩
