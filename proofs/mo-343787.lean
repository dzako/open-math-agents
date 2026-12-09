import OMAStatements.S_mo_343787
import Mathlib

open CategoryTheory
open scoped DirectSum

open OMA.S_mo_343787 in
theorem OMA.solution : type_of% @OMA.S_mo_343787.main := by
  classical
  intro A _ F _ C _ φ
  constructor
  · intro hφ
    have hker : relationSubgroup F ≤ (DirectSum.toAddMonoid φ).ker := by
      unfold relationSubgroup
      rw [AddSubgroup.closure_le]
      rintro g ⟨a, b, t, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, DirectSum.toAddMonoid_of,
        DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, hφ a b t, sub_self]
    refine ⟨QuotientAddGroup.lift (relationSubgroup F) (DirectSum.toAddMonoid φ) hker, ?_, ?_⟩
    · intro a t
      show QuotientAddGroup.lift _ _ hker
        (QuotientAddGroup.mk (DirectSum.of (Fiber F) a t)) = φ a t
      rw [QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of]
    · intro L' hL'
      apply QuotientAddGroup.addMonoidHom_ext
      apply DirectSum.addHom_ext
      intro a t
      show L' (QuotientAddGroup.mk (DirectSum.of (Fiber F) a t))
        = QuotientAddGroup.lift _ _ hker (QuotientAddGroup.mk (DirectSum.of (Fiber F) a t))
      rw [QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of]
      exact hL' a t
  · rintro ⟨L, hL, -⟩ a b t
    have hmem : DirectSum.of (Fiber F) (a + b) t -
        (DirectSum.of (Fiber F) a (split F a b t).1 + DirectSum.of (Fiber F) b (split F a b t).2)
        ∈ relationSubgroup F := by
      unfold relationSubgroup
      exact AddSubgroup.subset_closure ⟨a, b, t, rfl⟩
    have h1 : inclusion F (a + b) t
        = inclusion F a (split F a b t).1 + inclusion F b (split F a b t).2 := by
      have h2 := (QuotientAddGroup.eq_zero_iff _).mpr hmem
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_zero] at h2
      exact h2
    rw [← hL (a + b) t, h1, map_add, hL, hL]
