import OMAStatements.S_mo_487232
import Mathlib

-- Problem: Is the graph of a $W^{1,2}$-function path-connected?
-- Upstream: formal-conjectures statements/mo-487232.lean:0 (declaration OMA.S_mo_487232.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} = Set.range (fun x => (x, u x)) := by
    ext ⟨x, y⟩
    constructor
    · intro hp
      exact ⟨x, by simp only [Set.mem_setOf_eq] at hp; rw [hp]⟩
    · rintro ⟨a, ha⟩
      simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rfl
  rw [h]
  exact isPathConnected_range (continuous_id.prodMk hu)

