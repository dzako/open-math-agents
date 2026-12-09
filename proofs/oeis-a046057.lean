import OMAStatements.S_oeis_a046057

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

open OMA.S_oeis_a046057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046057.main) := by
  intro h
  obtain ⟨m, _, hm⟩ := h 2 (by decide)
  have : Subsingleton (Quot (IsoRel m)) := by
    constructor
    intro a b
    refine Quot.inductionOn a ?_
    intro G
    refine Quot.inductionOn b ?_
    intro H
    apply Quot.sound
    -- Both multiplication instances in the relation are Fin.instMul.
    exact ⟨MulEquiv.refl (Fin m)⟩
  have hle : gnu m ≤ 1 := by
    have hcard := Nat.card_le_card_of_injective (fun _ : Quot (IsoRel m) => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    simpa only [gnu, Nat.card_unique] using hcard
  rw [hm] at hle
  exact (by decide : ¬ 2 ≤ 1) hle
