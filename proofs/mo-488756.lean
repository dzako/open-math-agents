import OMAStatements.S_mo_488756
import Mathlib

open OMA.S_mo_488756 in
theorem OMA.solution : type_of% @OMA.S_mo_488756.main := by
  intro α β _ _ w _ s a hs h
  suffices ∀ t, Fragmented w t → ∀ s ⊆ t, Fragmented w s from hs (this _ h s (Finset.subset_insert a s))
  intro t ht
  induction ht with
  | empty => intro s hs; exact Finset.subset_empty.1 hs ▸ .empty
  | @delete t v hc _ ih =>
    intro s hs
    by_cases hv : v ∈ s
    · have := Finset.erase_subset_erase v hs
      exact .delete ⟨hv, fun x hx a ha b hb => hc.2 x (this hx) a (this ha) b (this hb)⟩ (ih _ this)
    · exact ih s (Finset.subset_erase.2 ⟨hs, hv⟩)
