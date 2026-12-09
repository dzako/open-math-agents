import OMAStatements.S_mo_248550
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_248550

universe w v u

theorem skel_surj (C : Type u) [Category.{v} C] :
    Function.Surjective (toSkeleton : C → Skeleton C) := fun s =>
  ⟨(fromSkeleton C).obj s, toSkeleton_fromSkeleton_obj s⟩

theorem part1 (C : Type u) [Category.{v} C] :
    Small.{w} (Skeleton C) ↔
      (∃ (ι : Type w) (X : ι → C), ∀ Y : C, ∃ i, Nonempty (X i ≅ Y)) := by
  constructor
  · intro _
    refine ⟨Shrink.{w} (Skeleton C), fun i => (fromSkeleton C).obj ((equivShrink _).symm i),
      fun Y => ⟨equivShrink _ (toSkeleton Y), ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨fromSkeletonToSkeletonIso Y⟩
  · rintro ⟨ι, X, hX⟩
    refine small_of_surjective (f := fun i => toSkeleton (X i)) fun s => ?_
    obtain ⟨i, ⟨e⟩⟩ := hX ((fromSkeleton C).obj s)
    refine ⟨i, ?_⟩
    rw [← toSkeleton_fromSkeleton_obj s]
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩

theorem part2 (C : Type u) [Category.{v} C] :
    Small.{w} C ↔ Small.{w} (Skeleton C) ∧ ∀ Y : C, Small.{w} {X : C // Nonempty (X ≅ Y)} := by
  constructor
  · intro _
    exact ⟨small_of_surjective (skel_surj C), fun Y => inferInstance⟩
  · rintro ⟨h1, h2⟩
    refine small_of_surjective
      (f := fun p : (Σ s : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj s)}) =>
        p.2.1) fun Y => ?_
    exact ⟨⟨toSkeleton Y, ⟨Y, ⟨(fromSkeletonToSkeletonIso Y).symm⟩⟩⟩, rfl⟩

theorem part3 : LocallySmall.{w} Ordinal.{w} ∧ HasPullbacks Ordinal.{w} ∧
    ¬ Small.{w} (Skeleton Ordinal.{w}) := by
  refine ⟨⟨fun _ _ => inferInstance⟩, ⟨fun F => ?_⟩, ?_⟩
  · exact (Preorder.hasLimit_iff_hasGLB F).2
      ⟨sInf (Set.range F.obj), isGLB_csInf (Set.range_nonempty _) (OrderBot.bddBelow _)⟩
  · intro h
    apply not_small_ordinal.{w, w}
    refine small_of_surjective (f := fun s : Skeleton Ordinal.{w} => (fromSkeleton _).obj s)
      fun o => ⟨toSkeleton o, ?_⟩
    exact le_antisymm (fromSkeletonToSkeletonIso o).hom.le (fromSkeletonToSkeletonIso o).inv.le

end OMA.P_mo_248550

open OMA.P_mo_248550 in
theorem OMA.solution : type_of% @OMA.S_mo_248550.main := by
  exact ⟨fun C _ _ => part1 C, fun C _ => part2 C, part3⟩
