import OMAStatements.S_mo_491065

open OMA.S_mo_491065

namespace OMA.X_mo_491065

def threshold (Γ : Finset Value) : Value :=
  if Γ = ∅ then 0 else if Γ = {2} then 1 else if Γ = {3} then 2 else Γ.inf id

theorem threshold_mem : ∀ (Γ : Finset Value) a, a ∈ Γ → threshold Γ ≤ a := by decide

theorem threshold_insert : ∀ (Γ : Finset Value) a, min (threshold Γ) a ≤ threshold (insert a Γ) := by decide

end OMA.X_mo_491065

open OMA.X_mo_491065

theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  let E : Consequence := fun Γ a => threshold Γ ≤ a
  refine ⟨E, ?_, ⟨{2},3,1,by decide,by decide⟩, ⟨3,2,1,by decide,by decide,by decide⟩⟩
  unfold Rules
  dsimp [E]
  refine ⟨threshold_mem, fun Γ => Fin.le_last _, ?_, fun Γ a b => le_min_iff, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ a h
    exact h.trans (Fin.zero_le _)
  · intro Γ a b h
    exact h.trans (le_max_left _ _)
  · intro Γ a b h
    exact h.trans (le_max_right _ _)
  · intro Γ a b c h ha hb
    rcases le_total a b with hab|hba
    · rw [max_eq_right hab] at h
      have ht := threshold_insert Γ b
      rw [min_eq_left h] at ht
      exact ht.trans hb
    · rw [max_eq_left hba] at h
      have ht := threshold_insert Γ a
      rw [min_eq_left h] at ht
      exact ht.trans ha
  · intro Γ a b h
    unfold implication
    split_ifs with hab
    · exact Fin.le_last _
    have ht := (threshold_insert Γ a).trans h
    exact (min_le_iff.mp ht).resolve_right hab
  · intro Γ a b h₁ h₂
    unfold implication at h₂
    split_ifs at h₂ with hab
    · exact h₁.trans hab
    · exact h₂
