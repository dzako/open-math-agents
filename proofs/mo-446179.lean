import OMAStatements.S_mo_446179
import Mathlib

/-!
Specialising the derivation identity at `(a,b,c,d) = (1,0,0,1)` gives `q = 0` and `p = 0`;
conversely with `p = q = 0` both components are ring identities. The center statement
follows by specialising at `(c,d) = (0,1)` and `(1,0)`. The last identity is `ring`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨⟨fun h => ?_, fun ⟨hp, hq⟩ a b c d => ?_⟩,
    fun a b => ⟨fun h => ?_, fun ⟨ha, hb⟩ c d => ?_⟩, fun a b => ?_⟩
  · have h1 := h 1 0 0 1
    rw [Prod.mk.injEq] at h1
    exact ⟨by linear_combination -h1.2, by linear_combination h1.1⟩
  · subst hp hq
    rw [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · exact ⟨by linear_combination h 0 1, by linear_combination -(h 1 0)⟩
  · subst ha hb
    ring
  · rw [Prod.mk.injEq]
    exact ⟨rfl, by ring⟩
