import OMAStatements.S_wp_bost_conjecture
import Mathlib

namespace OMA.AuxBost

open OMA.S_wp_bost_conjecture Topology Metric Set

universe u

/-- Two points carrying the indiscrete topology. -/
def TwoPt : Type u := ULift.{u} Bool

instance instTopTwoPt : TopologicalSpace TwoPt.{u} := ⊤

instance instFiniteTwoPt : Finite TwoPt.{u} := inferInstanceAs (Finite (ULift.{u} Bool))

instance instActTwoPt : MulAction PUnit.{u+1} TwoPt.{u} where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma contractible_of_top {Y : Type*} [t : TopologicalSpace Y] (ht : t = ⊤) (y : Y) :
    ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨y, ⟨{ toFun := fun p => if (p.1 : ℝ) = 0 then p.2 else y
                continuous_toFun := by rw [continuous_iff_coinduced_le, ht]; exact le_top
                map_zero_left := fun x => by simp
                map_one_left := fun x => by simp }⟩⟩

noncomputable def cw : CWComplex (univ : Set TwoPt.{u}) :=
  CWComplex.mkFinite (univ : Set TwoPt.{u})
    (cell := fun n => match n with
      | 0 => TwoPt.{u}
      | _ + 1 => PEmpty)
    (map := fun n i => match n, i with
      | 0, i => PartialEquiv.single ![] i)
    (eventually_isEmpty_cell := by
      rw [Filter.eventually_atTop]
      exact ⟨1, fun n hn => by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        exact inferInstanceAs (IsEmpty PEmpty)⟩)
    (finite_cell := fun n => match n with
      | 0 => instFiniteTwoPt
      | _ + 1 => inferInstanceAs (Finite PEmpty))
    (source_eq := fun n i => match n, i with
      | 0, i => by simp [ball, Matrix.empty_eq, eq_univ_iff_forall])
    (continuousOn := fun n i => match n, i with
      | 0, _ => continuousOn_const)
    (continuousOn_symm := fun n i => match n, i with
      | 0, _ => continuousOn_const)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ _ ⟨m, j⟩ _ ne
      match n, i, m, j with
      | 0, i, 0, j =>
        have hij : i ≠ j := fun h => ne (by subst h; rfl)
        simp only [Function.onFun]
        rw [Set.disjoint_iff]
        rintro x ⟨⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩
        exact hij (by simpa using hb.symm))
    (mapsTo_iff_image_subset := fun n i => match n, i with
      | 0, _ => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton])
    (union' := by
      apply eq_univ_of_forall
      intro x
      simp only [mem_iUnion]
      exact ⟨0, x, ![], by simp, rfl⟩)

/-- Free abelian groups on the underlying set: functorial, with no homotopy invariance. -/
noncomputable def freeTheory : EquivariantHomologyTheory PUnit.{u+1} where
  groups X _ _ _ := X →₀ ℤ
  addGroup X _ _ _ := inferInstance
  map X Y _ _ _ _ f _ _ := Finsupp.mapDomain f
  map_id X _ _ n := funext fun v => Finsupp.mapDomain_id
  map_comp X Y Z _ _ _ _ _ _ f g _ _ n := funext fun v => Finsupp.mapDomain_comp

noncomputable def ctx : BostContext PUnit.{u+1} where
  H := freeTheory
  KTopL1 _ := ℤ
  addGroupK _ := inferInstance
  pointIdent _ := (Finsupp.equivFunOnFinite).trans (Equiv.funUnique PUnit ℤ)

lemma model : IsModelForFiniteSubgroups PUnit.{u+1} TwoPt.{u} := by
  refine ⟨⟨@CWComplex.instRelCWComplex TwoPt.{u} _ univ cw, ?_, ?_⟩, ?_, ?_⟩
  · intro g; exact continuous_top
  · intro g n i; exact ⟨i, by
      show (fun x : TwoPt.{u} => x) '' _ = _
      rw [image_id']⟩
  · intro x; exact Subtype.finite
  · intro H _
    exact contractible_of_top (by
      show TopologicalSpace.induced _ ⊤ = ⊤
      exact induced_top) ⟨ULift.up true, fun _ _ => rfl⟩

theorem not_main : ¬ (∀ (G : Type u) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
        (ctx : BostContext G)
        (X : Type u) [TopologicalSpace X] [MulAction G X]
        (hX : IsModelForFiniteSubgroups G X) (n : ℕ),
      IsIso (BostAssemblyMap G ctx X n)) := by
  intro h
  have hb := h PUnit.{u+1} ctx TwoPt.{u} model 0
  have hinj := hb.1
  have e : BostAssemblyMap PUnit.{u+1} ctx TwoPt.{u} 0 (Finsupp.single (ULift.up false) 1)
      = BostAssemblyMap PUnit.{u+1} ctx TwoPt.{u} 0 (Finsupp.single (ULift.up true) 1) := by
    have key : ∀ a : TwoPt.{u}, Finsupp.mapDomain (fun _ : TwoPt.{u} => PUnit.unit.{u+1})
        (Finsupp.single a (1 : ℤ)) = Finsupp.single PUnit.unit 1 := fun a => Finsupp.mapDomain_single
    exact congrArg (fun v => (ctx.{u}).pointIdent 0 v) ((key _).trans (key _).symm)
  have h1 : (Finsupp.single (ULift.up false : TwoPt.{u}) (1 : ℤ)) = Finsupp.single (ULift.up true) 1 :=
    hinj e
  have h3 := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) h1
  exact absurd (congrArg ULift.down h3) (by decide)

end OMA.AuxBost

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_bost_conjecture.main) :=
  fun h => OMA.AuxBost.not_main h
