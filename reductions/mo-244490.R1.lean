import OMAStatements.S_mo_244490

/-!
Normalize the J4 piece (index seven) by undoing its rotation.
Its rigid stabilizer is trivial. Only its translation is left free,
so the remaining exact cover count uses eighteen initial placements.
-/

namespace OMA.R_mo_244490_R1

open OMA.S_mo_244490

/-- An integral rotation can always be translated to preserve the box. -/
def H1 : Prop :=
  ∀ R : Rotation, ∃ t : Cell, move R t box = box

/-- A motion stabilizing the J4 piece has identity linear part. -/
def H2 : Prop :=
  ∀ (R : Rotation) (t : Cell), move R t (pieces 7) = pieces 7 → R = 1

/-- Normalization at any piece having trivial rotational stabilizer
gives a transversal for whole-box rotations. -/
def H3 : Prop :=
  ∀ i : Fin 13,
    (∀ R : Rotation, ∃ t : Cell, move R t box = box) →
    (∀ (R : Rotation) (t : Cell), move R t (pieces i) = pieces i → R = 1) →
    Nonempty (Quot SameUpToRotation ≃
      {a : Assembly // ∃ t : Cell, a.val i = move 1 t (pieces i)})

/-- The finite count with the orientation of J4 prescribed. -/
def H4 : Prop :=
  Nat.card {a : Assembly // ∃ t : Cell, a.val 7 = move 1 t (pieces 7)} = 15580

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_244490.main := by
  intro boxRot rigid normal count
  obtain ⟨e⟩ := normal 7 boxRot rigid
  exact (Nat.card_congr e).trans count

end OMA.R_mo_244490_R1
