import OMAStatements.S_mo_350082
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target tours l
  have hcand : ∀ (k : ℕ) (l : List (Fin n)), l.length = k →
      l ∈ OMA.S_mo_350082.candidates n k := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [List.length_eq_zero_iff.mp hl]
      simp [OMA.S_mo_350082.candidates]
    | succ k ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a t =>
        simp only [OMA.S_mo_350082.candidates, List.mem_flatMap, List.mem_map]
        exact ⟨t, ih t (by simpa using hl), a, List.mem_finRange a, rfl⟩
  simp only [tours, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨l.length, ?_, hcand _ l rfl⟩, h⟩
    have hnd : (s :: l).Nodup := by
      unfold OMA.S_mo_350082.IsTour at h; exact h.2.1
    have := hnd.length_le_card
    simp at this
    omega
