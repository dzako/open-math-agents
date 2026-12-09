import OMAStatements.S_mo_71789
import Mathlib

/-!
Let A be ℤ and B be ℤ with the group structure transported along x ↦ x + 1 (its zero is -1).
They are isomorphic but different objects. The constant functor ℕ ⥤ AddCommGrpCat with value A has
a colimit cocone with apex B (extend the constant colimit cocone by the iso A ≅ B). Its object net is
constant equal to A, and in a T1 space a constant net converging to B forces A = B. Comparing the
zeros of A and B gives 0 = -1.
-/

open CategoryTheory CategoryTheory.Limits Filter in
theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T _ hT
  have ψ := @AddEquiv.toAddCommGrpIso
    (@AddCommGrpCat.of ℤ (Equiv.addCommGroup ⟨fun x => x + 1, fun x => x - 1,
      fun x => add_sub_cancel_right x 1, fun x => sub_add_cancel x 1⟩)) (AddCommGrpCat.of ℤ)
    (@AddEquiv.mk ℤ ℤ (Equiv.add ⟨fun x => x + 1, fun x => x - 1,
      fun x => add_sub_cancel_right x 1, fun x => sub_add_cancel x 1⟩) Int.instAdd
      ⟨fun x => x + 1, fun x => x - 1,
        fun x => add_sub_cancel_right x 1, fun x => sub_add_cancel x 1⟩
      (fun x y => sub_add_cancel (x + 1 + (y + 1)) 1))
  have hcol := IsColimit.ofIsoColimit (isColimitConstCocone ℕ (AddCommGrpCat.of ℤ))
    (Cocone.extendIso (constCocone ℕ (AddCommGrpCat.of ℤ)) ψ.symm)
  have ht := hT _ _ hcol
  have hAB : AddCommGrpCat.of ℤ = @AddCommGrpCat.of ℤ (Equiv.addCommGroup ⟨fun x => x + 1,
      fun x => x - 1, fun x => add_sub_cancel_right x 1, fun x => sub_add_cancel x 1⟩) :=
    tendsto_const_nhds_iff.1 ht
  have hP : ∀ G : AddCommGrpCat.{0}, G = AddCommGrpCat.of ℤ →
      ∃ hc : G.carrier = ℤ, cast hc (0 : G) = 0 := by
    rintro G rfl
    exact ⟨rfl, by decide +kernel⟩
  obtain ⟨hc, hz⟩ := hP _ hAB.symm
  have h2 := (cast_eq hc _).symm.trans hz
  revert h2
  decide +kernel
