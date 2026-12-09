import OMAStatements.S_mo_334247
import Mathlib

namespace OMA.S_mo_334247

open MvPolynomial

private lemma isLead_X {k : Type} [Field k] (i : Fin 2) :
    IsLead (X i : MvPolynomial (Fin 2) k) (X i) (wdeg (Finsupp.single i 1)) := by
  refine ⟨X_ne_zero i, ?_, ?_⟩
  · intro s hs
    rw [support_X, Finset.mem_singleton] at hs
    rw [hs]
  · simp

private lemma isLead_X1_sub_X0 {k : Type} [Field k] :
    IsLead ((X 1 - X 0) : MvPolynomial (Fin 2) k) (-X 0) 1 := by
  classical
  have hneg : (-X 0 : MvPolynomial (Fin 2) k) = monomial (Finsupp.single 0 1) (-1) := by
    rw [X, map_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : (X 0 : MvPolynomial (Fin 2) k) = 0 := neg_eq_zero.mp h
    exact X_ne_zero 0 h0
  · intro s hs
    rw [hneg, support_monomial, if_neg (neg_ne_zero.mpr one_ne_zero), Finset.mem_singleton] at hs
    rw [hs, wdeg]
    simp
  · intro s hs
    have hsub : (X 1 - X 0 : MvPolynomial (Fin 2) k) - (-X 0) = X 1 := by ring
    rw [hsub, support_X, Finset.mem_singleton] at hs
    rw [hs, wdeg]
    simp

private lemma isLead_X0_add_one {k : Type} [Field k] :
    IsLead ((X 0 + 1) : MvPolynomial (Fin 2) k) (X 0) 1 := by
  classical
  refine ⟨X_ne_zero 0, ?_, ?_⟩
  · intro s hs
    rw [support_X, Finset.mem_singleton] at hs
    rw [hs, wdeg]
    simp
  · intro s hs
    have hsub : (X 0 + 1 : MvPolynomial (Fin 2) k) - X 0 = 1 := by ring
    rw [hsub] at hs
    have h1 : (1 : MvPolynomial (Fin 2) k) = monomial 0 1 := by simp [monomial_zero']
    rw [h1, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hs
    rw [hs, wdeg]
    simp

private lemma keller_examples :
    ∀ (k : Type) [Field k] [CharZero k],
      (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
          IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧ IsLead p Lp dp ∧ IsLead q Lq dq ∧
            IsMonomial Lp ∧ IsMonomial Lq ∧ Lp + Lq = 0) ∧
        (∃ (p q Lp Lq : MvPolynomial (Fin 2) k) (dp dq : ℤ),
          IsKeller p q ∧ (p, q) ≠ (X 0, X 1) ∧ IsLead p Lp dp ∧ IsLead q Lq dq ∧
            IsMonomial Lp ∧ IsMonomial Lq ∧ dp + dq = 0) := by
  intro k _ _
  have hw0 : wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by simp [wdeg]
  have hw1 : wdeg (Finsupp.single (1 : Fin 2) 1) = -1 := by simp [wdeg]
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, ?_, isLead_X1_sub_X0, ?_, ?_, by ring⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp [map_sub]
    · intro h
      have hq : (X 1 - X 0 : MvPolynomial (Fin 2) k) = X 1 := congrArg Prod.snd h
      have h0 : (X 0 : MvPolynomial (Fin 2) k) = 0 := by linear_combination -hq
      exact X_ne_zero 0 h0
    · simpa [hw0] using isLead_X (k := k) 0
    · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
    · exact ⟨Finsupp.single 0 1, -1, neg_ne_zero.mpr one_ne_zero, by rw [X, map_neg]⟩
  · refine ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ?_, ?_, isLead_X0_add_one, ?_, ?_, ?_, by ring⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp [map_add]
    · intro h
      have hp : (X 0 + 1 : MvPolynomial (Fin 2) k) = X 0 := congrArg Prod.fst h
      have h1 : (1 : MvPolynomial (Fin 2) k) = 0 := by linear_combination hp
      exact one_ne_zero h1
    · simpa [hw1] using isLead_X (k := k) 1
    · exact ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
    · exact ⟨Finsupp.single 1 1, 1, one_ne_zero, rfl⟩

end OMA.S_mo_334247

theorem OMA.solution : type_of% @OMA.S_mo_334247.main :=
  OMA.S_mo_334247.keller_examples
