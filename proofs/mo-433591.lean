import OMAStatements.S_mo_433591
import Mathlib

/-!
The first two parts are the cast lemmas `ZMod.natCast_self` and `Nat.cast_succ`. For the third,
the map from Fin N to ZMod N is injective (equal casts force equal residues of numbers below N),
and both types have N elements, so it is bijective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  refine ⟨(ZMod.natCast_self (n + 3)).symm, fun i => Nat.cast_succ i, ?_⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro i j h
    have h2 := (ZMod.natCast_eq_natCast_iff' i.val j.val (n + 3)).1 h
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2
  · rw [ZMod.card, Fintype.card_fin]
