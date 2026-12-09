import OMAStatements.S_mo_91928
import Mathlib

namespace OMA.P_mo_91928

open OMA.S_mo_91928

universe u

private lemma semialg_to_definable2 {R : Type u} [Field R] [LinearOrder R]
    (f : R → R) {s : Set (R × R)} (hs : Semialgebraic s) :
    Definable f 2 {y : Fin 2 → R | (y 0, y 1) ∈ s} := by
  induction hs with
  | zero p =>
    have heq : {y : Fin 2 → R | (y 0, y 1) ∈ {z : R × R | MvPolynomial.eval ![z.1, z.2] p = 0}} =
        {y : Fin 2 → R | MvPolynomial.eval y p = 0} := by
      ext y
      have hvec : ![y 0, y 1] = y := by
        ext i
        fin_cases i <;> rfl
      simp [hvec]
    rw [heq]
    exact Definable.zero p
  | pos p =>
    have heq : {y : Fin 2 → R | (y 0, y 1) ∈ {z : R × R | 0 < MvPolynomial.eval ![z.1, z.2] p}} =
        {y : Fin 2 → R | 0 < MvPolynomial.eval y p} := by
      ext y
      have hvec : ![y 0, y 1] = y := by
        ext i
        fin_cases i <;> rfl
      simp [hvec]
    rw [heq]
    exact Definable.pos p
  | compl _ ih =>
    exact Definable.compl ih
  | inter _ _ ih1 ih2 =>
    exact Definable.inter ih1 ih2

private lemma semialg_to_definable1 {R : Type u} [Field R] [LinearOrder R]
    (f : R → R) {s : Set (R × R)} (hs : Semialgebraic s) :
    Definable f 1 {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
  have h2 : Definable f 2 ({y : Fin 2 → R | (y 0, y 1) ∈ s} ∩ {y : Fin 2 → R | y 1 = f (y 0)}) :=
    Definable.inter (semialg_to_definable2 f hs) (Definable.graph 1 0)
  have h1 := Definable.proj h2
  have heq : {x : Fin 1 → R | ∃ y : R, Fin.snoc (α := fun _ => R) x y ∈
        ({y : Fin 2 → R | (y 0, y 1) ∈ s} ∩ {y : Fin 2 → R | y 1 = f (y 0)})} =
      {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, hys, hyf⟩
      have hs0 : (Fin.snoc (α := fun _ => R) x y) 0 = x 0 := by simp [Fin.snoc]
      have hs1 : (Fin.snoc (α := fun _ => R) x y) 1 = y := by simp [Fin.snoc]
      rw [hs0, hs1] at hys hyf
      rw [hyf] at hys
      exact hys
    · intro hx
      refine ⟨f (x 0), ?_, ?_⟩
      · have hs0 : (Fin.snoc (α := fun _ => R) x (f (x 0))) 0 = x 0 := by simp [Fin.snoc]
        have hs1 : (Fin.snoc (α := fun _ => R) x (f (x 0))) 1 = f (x 0) := by simp [Fin.snoc]
        rw [hs0, hs1]
        exact hx
      · have hs0 : (Fin.snoc (α := fun _ => R) x (f (x 0))) 0 = x 0 := by simp [Fin.snoc]
        have hs1 : (Fin.snoc (α := fun _ => R) x (f (x 0))) 1 = f (x 0) := by simp [Fin.snoc]
        rw [hs0, hs1]
  rw [← heq]
  exact h1

private lemma ordConnected_dichotomy {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {I : Set R} (hI : I.OrdConnected) :
    (∃ ε : R, 0 < ε ∧ Set.Ioo 0 ε ⊆ I) ∨
      (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∉ I) := by
  by_cases hex : ∃ a ∈ I, 0 < a
  · rcases hex with ⟨a, haI, ha0⟩
    by_cases hsub : Set.Ioo 0 a ⊆ I
    · exact Or.inl ⟨a, ha0, hsub⟩
    · right
      rw [Set.not_subset] at hsub
      rcases hsub with ⟨t, ⟨ht0, hta⟩, htI⟩
      refine ⟨t, ht0, fun u hu0 hut huI => ?_⟩
      exact htI (hI.out huI haI ⟨hut.le, hta.le⟩)
  · right
    push Not at hex
    refine ⟨1, zero_lt_one, fun t ht0 _ htI => ?_⟩
    exact absurd ht0 (not_lt.mpr (hex t htI))

private lemma finset_ordConnected_dichotomy {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (T : Finset (Set R)) (hT : ∀ I ∈ T, I.OrdConnected) :
    (∃ ε : R, 0 < ε ∧ Set.Ioo 0 ε ⊆ ⋃ I ∈ T, I) ∨
      (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∉ ⋃ I ∈ T, I) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    right
    refine ⟨1, zero_lt_one, fun t _ _ ht => ?_⟩
    simp at ht
  | insert I S hIS ih =>
    have hI : I.OrdConnected := hT I (Finset.mem_insert_self I S)
    have hS : ∀ J ∈ S, J.OrdConnected := fun J hJ => hT J (Finset.mem_insert_of_mem hJ)
    rcases ordConnected_dichotomy hI with ⟨ε₁, hε₁, hsub₁⟩ | ⟨ε₁, hε₁, hdisj₁⟩
    · left
      refine ⟨ε₁, hε₁, fun t ht => ?_⟩
      exact Set.mem_biUnion (Finset.mem_insert_self I S) (hsub₁ ht)
    · rcases ih hS with ⟨ε₂, hε₂, hsub₂⟩ | ⟨ε₂, hε₂, hdisj₂⟩
      · left
        refine ⟨ε₂, hε₂, fun t ht => ?_⟩
        rcases Set.mem_iUnion₂.mp (hsub₂ ht) with ⟨J, hJS, htJ⟩
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hJS) htJ
      · right
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht0 htm htU => ?_⟩
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at htU
        rcases htU with ⟨J, rfl | hJS, htJ⟩
        · exact hdisj₁ t ht0 (lt_of_lt_of_le htm (min_le_left _ _)) htJ
        · exact hdisj₂ t ht0 (lt_of_lt_of_le htm (min_le_right _ _))
            (Set.mem_biUnion hJS htJ)

end OMA.P_mo_91928

open OMA.S_mo_91928 OMA.P_mo_91928 in
theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f homin s hs
  have hdef : Definable f 1 {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} :=
    semialg_to_definable1 f hs
  rcases homin _ hdef with ⟨T, hT, heq⟩
  have hiff : ∀ t : R, (t, f t) ∈ s ↔ t ∈ ⋃ I ∈ T, I := by
    intro t
    have hx : (fun _ : Fin 1 => t) ∈ {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} ↔
        (fun _ : Fin 1 => t) ∈ {x : Fin 1 → R | x 0 ∈ ⋃ I ∈ T, I} := by
      rw [heq]
    simpa using hx
  rcases finset_ordConnected_dichotomy T hT with ⟨ε, hε, hsub⟩ | ⟨ε, hε, hdisj⟩
  · left
    refine ⟨ε, hε, fun t ht0 htε => ?_⟩
    exact (hiff t).mpr (hsub ⟨ht0, htε⟩)
  · right
    refine ⟨ε, hε, fun t ht0 htε => ?_⟩
    rw [Set.mem_compl_iff, hiff t]
    exact hdisj t ht0 htε
