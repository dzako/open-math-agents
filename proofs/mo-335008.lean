import OMAStatements.S_mo_335008
import Mathlib

/-!
# Proof for MathOverflow 335008: Homotopy colimits of long sequences

Proves `OMA.S_mo_335008.main` by exhibiting `D : Diagram` on `Fin 2 ×ₗ ℕ` with
`stage i = {false}` for `(ofLex i).1 = 0` and `{false, true}` for `(ofLex i).1 = 1`.
The successor map is the identity on every stage, yet `Quot (Transition D)`
retains the constant `Bool`-valued invariant `x ↦ x.2.val`, separating the new
point `true` at `toLex (1, 0)` from the range of `componentAtFirst D`.
-/

namespace OMA.P_mo_335008

open OMA.S_mo_335008

def counterDiagram : Diagram where
  stage i := if (ofLex i).1 = 0 then {false} else {false, true}
  pointed i := by
    split_ifs <;> simp
  inclusion := by
    intro i j hij x hx
    dsimp only at hx ⊢
    by_cases hi : (ofLex i).1 = 0
    · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hx
      subst hx
      split_ifs <;> simp
    · have hi1 : (ofLex i).1 = 1 := by omega
      have hij1 : (ofLex i).1 ≤ (ofLex j).1 := by
        rcases lt_or_eq_of_le hij with hlt | heq
        · exact (Prod.Lex.lt_iff.mp hlt).elim (fun h => le_of_lt h) (fun h => le_of_eq h.1)
        · exact le_of_eq (congrArg (fun z => (ofLex z).1) heq)
      have hj : (ofLex j).1 ≠ 0 := by omega
      simpa only [hi, hj, ↓reduceIte] using hx
  factorsAtSuccessor _ _ hx := hx

end OMA.P_mo_335008

/-- Exhibits a diagram on `ω + ω` whose initial inclusion is not surjective on π₀(hocolim). -/
theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨OMA.P_mo_335008.counterDiagram, fun hsurj => ?_⟩
  let D := OMA.P_mo_335008.counterDiagram
  let inv : Quot (OMA.S_mo_335008.Transition D) → Bool :=
    Quot.lift (fun v => v.2.val) (fun _ _ h => h.2)
  let target : OMA.S_mo_335008.Vertex D :=
    ⟨toLex ((1 : Fin 2), 0), ⟨true, by simp [D, OMA.P_mo_335008.counterDiagram]⟩⟩
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ target)
  have hfalse : inv (OMA.S_mo_335008.componentAtFirst D x) = false := by
    change (x : Bool) = false
    simpa [D, OMA.P_mo_335008.counterDiagram, OMA.S_mo_335008.first] using x.2
  have htrue : inv (Quot.mk _ target) = true := rfl
  rw [hx, htrue] at hfalse
  exact Bool.noConfusion hfalse
