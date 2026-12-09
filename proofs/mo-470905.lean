import OMAStatements.S_mo_470905
open OMA.S_mo_470905
-- The coordinatewise even lattice (index 2^r by index_pi) lies in plus + minus, since x = (x/2 + s(x/2)) + (x/2 - s(x/2));
-- so the index of plus + minus divides 2^r.
theorem OMA.solution : type_of% @OMA.S_mo_470905.main := by
  intro r s hs
  have hd := AddSubgroup.index_dvd_of_le (H := .pi .univ fun _ => .zmultiples 2) (K := plus s ⊔ minus s) fun x hx => AddSubgroup.mem_sup.2 ⟨_, show s (x / 2 + s (x / 2)) = _ by simp [hs, add_comm], _, show s (x / 2 - s (x / 2)) = _ by simp [hs], by ext i; have := hx i; simp [Int.mem_zmultiples_iff] at this ⊢; omega⟩
  simp at hd
  exact ⟨AddSubgroup.disjoint_def.2 fun hp hm => by ext i; have := congrFun (hp.symm.trans hm) i; simp at *; omega, Nat.pos_of_dvd_of_pos hd (by positivity), Nat.le_of_dvd (by positivity) hd⟩
