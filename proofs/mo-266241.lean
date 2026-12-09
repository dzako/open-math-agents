import OMAStatements.S_mo_266241
import Mathlib

namespace OMA.P_j5_266241

open OMA.S_mo_266241

theorem key {V : Type} [DecidableEq V] (skip : Bool) :
    ∀ (gs : List (Finset (Finset V))) (s p : Finset V × ℕ),
      p ∈ reachable skip gs s ↔ ∃ cs, valid skip gs cs ∧ applyChoices s cs = p := by
  intro gs
  induction gs with
  | nil =>
    intro s p
    constructor
    · intro h
      refine ⟨[], trivial, ?_⟩
      simp only [reachable, Finset.mem_singleton] at h
      rw [h]
      rfl
    · rintro ⟨cs, hv, rfl⟩
      cases cs with
      | nil => simp [reachable, applyChoices]
      | cons b bs => exact hv.elim
  | cons A rest ih =>
    intro s p
    have take_iff : p ∈ A.biUnion (fun B => reachable skip rest (s.1 ∪ B, s.2 + 1)) ↔
        ∃ B ∈ A, ∃ cs, valid skip rest cs ∧ applyChoices (s.1 ∪ B, s.2 + 1) cs = p := by
      simp only [Finset.mem_biUnion, ih]
    have rhs : (∃ cs, valid skip (A :: rest) cs ∧ applyChoices s cs = p) ↔
        ((∃ B ∈ A, ∃ cs, valid skip rest cs ∧ applyChoices (s.1 ∪ B, s.2 + 1) cs = p) ∨
          (skip = true ∧ ∃ cs, valid skip rest cs ∧ applyChoices s cs = p)) := by
      constructor
      · rintro ⟨cs, hv, hp⟩
        cases cs with
        | nil => exact hv.elim
        | cons b bs =>
          obtain ⟨hb, hv'⟩ := hv
          cases b with
          | none => exact Or.inr ⟨hb, bs, hv', hp⟩
          | some B => exact Or.inl ⟨B, hb, bs, hv', hp⟩
      · rintro (⟨B, hB, cs, hv, hp⟩ | ⟨hs, cs, hv, hp⟩)
        · exact ⟨some B :: cs, ⟨hB, hv⟩, hp⟩
        · exact ⟨none :: cs, ⟨hs, hv⟩, hp⟩
    rw [rhs, ← take_iff, ← ih s p]
    cases skip <;> simp [reachable, Finset.mem_union]

end OMA.P_j5_266241

open OMA.S_mo_266241 in
theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _
  dsimp only
  refine ⟨fun n => ?_, fun n => ?_⟩
  · constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hp, hU⟩ := Finset.mem_filter.mp hp
      obtain ⟨cs, hv, hc⟩ := (OMA.P_j5_266241.key true groups (∅, 0) p).mp hp
      exact ⟨cs, hv, hc.trans (Prod.ext hU rfl)⟩
    · rintro ⟨cs, hv, hc⟩
      exact Finset.mem_image.mpr ⟨(U, n), Finset.mem_filter.mpr
        ⟨(OMA.P_j5_266241.key true groups (∅, 0) _).mpr ⟨cs, hv, hc⟩, rfl⟩, rfl⟩
  · constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨cs, hv, hc⟩ := (OMA.P_j5_266241.key false groups (∅, 0) p).mp hp
      exact ⟨cs, hv, by rw [hc]⟩
    · rintro ⟨cs, hv, hc⟩
      exact Finset.mem_image.mpr ⟨_, (OMA.P_j5_266241.key false groups (∅, 0) _).mpr ⟨cs, hv, rfl⟩, hc⟩
