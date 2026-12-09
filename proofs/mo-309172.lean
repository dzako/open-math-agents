import OMAStatements.S_mo_309172
import Mathlib

open OMA.S_mo_309172

namespace OMA.H_mo_309172

theorem nocross_tr {V E : Type} (R : Inc V E) (B : Set V) (C : Set E) :
    NoCross (tr R) C B ↔ NoCross R B C := by
  unfold NoCross tr
  constructor
  · intro h v hv e he
    exact h e he v hv
  · intro h e he v hv
    exact h v hv e he

theorem c1 (V E : Type) (R : Inc V E) : tr (tr R) = R := rfl

theorem c2 (V E W F : Type) (R : Inc V E) (Q : Inc W F) :
    tr (prod R Q) = prod (tr R) (tr Q) := by
  funext e v
  cases e <;> cases v <;> rfl

theorem c3 (V E : Type) (R : Inc V E) (A B : Set V) (C D : Set E) :
    cut (tr R) D C B A = (cut R A B C D).map (fun p => (tr p.2, tr p.1)) := by
  by_cases h : NoCross R B C
  · have h' : NoCross (tr R) C B := (nocross_tr R B C).2 h
    simp only [cut, h, h', if_true, Option.map_some]
    rfl
  · have h' : ¬ NoCross (tr R) C B := fun hh => h ((nocross_tr R B C).1 hh)
    simp only [cut, h, h', if_false, Option.map_none]

theorem c4 (V E : Type) (R : Inc V E) (A : Set V) (C : Set E) :
    NoCross R Aᶜ C ↔ C ⊆ inside R A := by
  unfold NoCross inside
  constructor
  · intro h e he v hv
    by_contra hA
    exact h v hA e he hv
  · intro h v hv e he hR
    exact hv (h he v hR)

theorem c5 (V E : Type) (R : Inc V E) (A : Set V) :
    let C := inside R A
    cut R A Aᶜ C Cᶜ = some (part R A C, part R Aᶜ Cᶜ) ∧
    Cᶜ = neighbors (tr R) Aᶜ ∧
    (∀ D : Set E, NoCross (tr R) Dᶜ Aᶜ ↔ neighbors (tr R) Aᶜ ⊆ D) ∧
    cut (tr R) Cᶜ C Aᶜ A = some (tr (part R Aᶜ Cᶜ), tr (part R A C)) := by
  intro C
  have hC : NoCross R Aᶜ C := (c4 V E R A C).2 subset_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cut, hC, if_true]
  · ext e
    simp only [C, Set.mem_compl_iff, inside, neighbors, tr, Set.mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨v, hR, hv⟩
      exact ⟨v, hv, hR⟩
    · rintro ⟨v, hv, hR⟩
      exact ⟨v, hR, hv⟩
  · intro D
    unfold NoCross neighbors tr
    constructor
    · rintro h e ⟨v, hv, hR⟩
      by_contra hD
      exact h e hD v hv hR
    · intro h e he v hv hR
      exact he (h ⟨v, hv, hR⟩)
  · have h' : NoCross (tr R) C Aᶜ := (nocross_tr R Aᶜ C).2 hC
    simp only [cut, h', if_true]
    rfl

end OMA.H_mo_309172

theorem OMA.solution : type_of% @OMA.S_mo_309172.main :=
  ⟨OMA.H_mo_309172.c1, OMA.H_mo_309172.c2, OMA.H_mo_309172.c3, OMA.H_mo_309172.c4,
    OMA.H_mo_309172.c5⟩
