import OMAStatements.S_mo_451001
import Mathlib

/-!
Add one dummy coordinate `none`: the hyperplane `X none = 0` is homeomorphic to the original space
through `x ↦ (0, x)`, the extended field is `0` on the new coordinate and the renamed field on the
old ones, so solutions correspond exactly and closures are carried over by the homeomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451001.main := by
  intro n F
  let e : (Fin n → ℝ) ≃ₜ
      {x : Option (Fin n) → ℝ // MvPolynomial.eval x (MvPolynomial.X none) = 0} :=
    { toFun := fun x => ⟨fun o => o.elim 0 x, by simp⟩
      invFun := fun y i => y.val (some i)
      left_inv := fun x => rfl
      right_inv := fun y => by
        apply Subtype.ext
        funext o
        cases o with
        | none =>
          have h := y.property
          rw [MvPolynomial.eval_X] at h
          exact h.symm
        | some i => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun o => ?_) _
        cases o with
        | none => exact continuous_const
        | some i => exact continuous_apply i
      continuous_invFun :=
        continuous_pi fun i => (continuous_apply (some i)).comp continuous_subtype_val }
  refine ⟨fun o => o.elim 0 (fun i => MvPolynomial.rename some (F i)), MvPolynomial.X none, e,
    MvPolynomial.X_ne_zero _, fun J γ => ⟨?_, ?_⟩⟩
  · have key : ∀ t i, MvPolynomial.eval (e (γ t)).val (MvPolynomial.rename some (F i)) =
        MvPolynomial.eval (γ t) (F i) := by
      intro t i
      rw [MvPolynomial.eval_rename]
      rfl
    constructor
    · intro h t ht o
      cases o with
      | none =>
        show HasDerivWithinAt (fun _ => (0 : ℝ)) (MvPolynomial.eval _ 0) J t
        rw [map_zero]
        exact hasDerivWithinAt_const _ _ _
      | some i =>
        have := h t ht i
        rw [← key t i] at this
        exact this
    · intro h t ht i
      have := h t ht (some i)
      rw [← key t i]
      exact this
  · rw [e.image_closure, Set.image_image]
