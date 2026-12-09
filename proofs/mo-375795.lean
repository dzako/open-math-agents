import OMAStatements.S_mo_375795
import Mathlib

theorem OMA.h1 (x y z : Bool) :
    2 ≤ x.toNat + y.toNat + z.toNat ↔
      ((x || y) = true ∧ (x || z) = true ∧ (y || z) = true) := by
  cases x <;> cases y <;> cases z <;> decide

theorem OMA.h2 (x y z : Bool) :
    x.toNat + y.toNat + z.toNat ≤ 1 ↔
      ((!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) := by
  cases x <;> cases y <;> cases z <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  refine exists_congr (fun b => ?_)
  unfold OMA.S_mo_375795.feasible OMA.S_mo_375795.cnf OMA.S_mo_375795.blackCount
  constructor
  · rintro ⟨hm, hw⟩
    exact ⟨fun t ht => (OMA.h1 _ _ _).mp (hm t ht), fun t ht => (OMA.h2 _ _ _).mp (hw t ht)⟩
  · rintro ⟨hm, hw⟩
    exact ⟨fun t ht => (OMA.h1 _ _ _).mpr (hm t ht), fun t ht => (OMA.h2 _ _ _).mpr (hw t ht)⟩
