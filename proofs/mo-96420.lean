import OMAStatements.S_mo_96420
import Mathlib

theorem Y96420pos (a : ENNReal) (ha : OMA.S_mo_96420.PositiveInValueQuantale a) : 0 < a := by
  obtain ⟨b, hb, hba⟩ := ha (Set.Ioi 0) (by
    rw [sInf_eq_bot]
    intro c hc
    obtain ⟨d, hd0, hdc⟩ := exists_between hc
    exact ⟨d, hd0, hdc⟩)
  exact lt_of_lt_of_le hb hba

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ENNReal, inferInstance, inferInstance, rfl, zero_ne_one, ?_, ?_, ?_⟩
  · intro S hS
    rcases S.eq_empty_or_nonempty with h | ⟨b, hb⟩
    · subst h; simp at hS
    · exact ⟨b, hb, le_top⟩
  · intro a b ha hb S hS
    have h0 : 0 < a ⊓ b := lt_min (Y96420pos a ha) (Y96420pos b hb)
    have : sInf S < a ⊓ b := by
      change sInf S = 0 at hS
      rw [hS]; exact h0
    rw [sInf_lt_iff] at this
    obtain ⟨c, hc, hlt⟩ := this
    exact ⟨c, hc, hlt.le⟩
  · intro a S
    refine ⟨?_, ENNReal.mul_sSup⟩
    rw [add_comm, ENNReal.sInf_add]
    simp only [add_comm]
