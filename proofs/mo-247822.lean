import OMAStatements.S_mo_247822
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    rw [not_subsingleton_iff_nontrivial] at hS
    have hlt : ∀ n, Cardinal.mk (X (n+1)) < Cardinal.mk (X n) := by
      intro n
      obtain ⟨e⟩ := hX n
      rw [Cardinal.mk_congr e, ← Cardinal.power_def]
      calc Cardinal.mk (X (n+1)) < 2 ^ Cardinal.mk (X (n+1)) := Cardinal.cantor _
        _ ≤ _ := Cardinal.power_le_power_right (Cardinal.two_le_iff.mpr (exists_pair_ne S))
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Cardinal.lt_wf.has_min (Set.range fun n => Cardinal.mk (X n)) ⟨_, 0, rfl⟩
    exact hk _ ⟨k+1, rfl⟩ (hlt k)
  · intro hS
    rcases isEmpty_or_nonempty S with hE | hne
    · refine ⟨fun n => ULift (Fin ((n+1) % 2)), fun n => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · refine ⟨?_⟩
        have h' : (n + 1 + 1) % 2 = 0 := by omega
        have h1 : (n+1) % 2 = 1 := by omega
        simp only [h1, h']
        exact { toFun := fun _ x => (x.down.elim0), invFun := fun _ => ⟨0⟩,
                left_inv := fun x => by ext; simp, right_inv := fun f => funext fun x => x.down.elim0 }
      · refine ⟨?_⟩
        have h' : (n + 1 + 1) % 2 = 1 := by omega
        have h1 : (n+1) % 2 = 0 := by omega
        simp only [h1, h']
        exact { toFun := fun x => x.down.elim0, invFun := fun f => (hE.false (f ⟨0⟩)).elim,
                left_inv := fun x => x.down.elim0, right_inv := fun f => (hE.false (f ⟨0⟩)).elim }
    · obtain ⟨s⟩ := hne
      refine ⟨fun _ => PUnit, fun n => ⟨?_⟩⟩
      haveI : Unique S := uniqueOfSubsingleton s
      exact { toFun := fun _ _ => s, invFun := fun _ => PUnit.unit,
              left_inv := fun _ => rfl, right_inv := fun f => funext fun _ => Subsingleton.elim _ _ }
