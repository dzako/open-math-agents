import OMAStatements.S_mo_335201
import Mathlib

/-!
For all `x, y`, the identity, the bracket compatibility of `s`, and the section identities give
`ba (s x) y = ba (s x) y + ba (s x) y`, hence `ba (s x) y = 0`. Since `a = s (d₀ a)`, every
bracket `ba a b` vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h0 h1 hs hb a b
  have key : ∀ x y, ba (s x) y = 0 := by
    intro x y
    have h : ba (s x) y = ba (s x) y + ba (s x) y :=
      calc ba (s x) y = s (bb x (d₀ y)) + s (bb x (d₁ y)) := hb x y
        _ = ba (s x) (s (d₀ y)) + ba (s x) (s (d₁ y)) := by rw [hs, hs]
        _ = ba (s x) y + ba (s x) y := by rw [h0, h1]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [← h0 a]
  exact key _ _
