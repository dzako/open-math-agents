import OMAStatements.S_mo_460685
import Mathlib

open OMA.S_mo_460685 in
theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  rintro c hc p a ⟨hp, hun, hopt⟩
  have e0 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have e1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have e2 : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  have e3 : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have e4 : (1 : Fin 2) ≠ 0 := by decide
  have hsum : ∀ f, ∑ w ∈ hired a f, p w
      = (if a 0 = some f then p 0 else 0) + (if a 1 = some f then p 1 else 0) := by
    intro f
    unfold hired
    rw [Finset.sum_filter, Fin.sum_univ_two]
  have huniv : ∀ f, hired a f = Finset.univ ↔ (a 0 = some f ∧ a 1 = some f) := by
    intro f
    unfold hired
    rw [Finset.filter_eq_self]
    simp [Fin.forall_fin_two]
  have hempty : ∀ f, hired a f = ∅ ↔ (a 0 ≠ some f ∧ a 1 ≠ some f) := by
    intro f
    unfold hired
    rw [Finset.filter_eq_empty_iff]
    simp [Fin.forall_fin_two]
  have A1 := hopt 0 ∅
  have A2 := hopt 0 Finset.univ
  have B1 := hopt 1 ∅
  have B2 := hopt 1 {0}
  have B3 := hopt 1 {1}
  have p0 := hp 0
  have p1 := hp 1
  have u0 := hun 0
  have u1 := hun 1
  rcases h0 : a 0 with _ | f0 <;> rcases h1 : a 1 with _ | f1
  · simp [val, hsum, huniv, hempty, h0, h1, e0, e1, e2, e3, e4, Fin.sum_univ_two]
      at A1 A2 B1 B2 B3 u0 u1
    linarith
  · fin_cases f1 <;>
    · simp [val, hsum, huniv, hempty, h0, h1, e0, e1, e2, e3, e4, Fin.sum_univ_two]
        at A1 A2 B1 B2 B3 u0 u1
      linarith
  · fin_cases f0 <;>
    · simp [val, hsum, huniv, hempty, h0, h1, e0, e1, e2, e3, e4, Fin.sum_univ_two]
        at A1 A2 B1 B2 B3 u0 u1
      linarith
  · fin_cases f0 <;> fin_cases f1 <;>
    · simp [val, hsum, huniv, hempty, h0, h1, e0, e1, e2, e3, e4, Fin.sum_univ_two]
        at A1 A2 B1 B2 B3 u0 u1
      linarith
