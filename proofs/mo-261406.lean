import OMAStatements.S_mo_261406
import Mathlib

/-!
Coordinate 2 of root k is k, so root is injective; pair (root k) (root k) = 2 by evaluation.
The reflection identities are polynomial identities in the coordinates once the vector
entries are evaluated; for the involution, pair (reflect x) r = - pair x r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨fun k l h => ?_, fun k => ?_, fun k x y => ?_, fun k x => ?_⟩
  · have h2 := congrFun h 2
    simpa [OMA.S_mo_261406.root] using h2
  · simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.root]
  · simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root]
    ring
  · have hp : OMA.S_mo_261406.pair (OMA.S_mo_261406.reflect k x) (OMA.S_mo_261406.root k) =
        - OMA.S_mo_261406.pair x (OMA.S_mo_261406.root k) := by
      simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root]
      ring
    funext i
    show OMA.S_mo_261406.reflect k x i - OMA.S_mo_261406.pair (OMA.S_mo_261406.reflect k x)
      (OMA.S_mo_261406.root k) * OMA.S_mo_261406.root k i = x i
    rw [hp]
    show x i - OMA.S_mo_261406.pair x (OMA.S_mo_261406.root k) * OMA.S_mo_261406.root k i -
      -OMA.S_mo_261406.pair x (OMA.S_mo_261406.root k) * OMA.S_mo_261406.root k i = x i
    ring
