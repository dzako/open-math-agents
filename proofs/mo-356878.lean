import OMAStatements.S_mo_356878
import Mathlib

open OMA.S_mo_356878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356878.main) := by
  intro h
  have hred : IsReducedWord 2 [0, 1, 0] := by
    apply le_antisymm
    · exact csInf_le' ⟨[0, 1, 0], rfl, rfl⟩
    · refine le_csInf ⟨3, [0, 1, 0], rfl, rfl⟩ ?_
      rintro m ⟨l, rfl, hlw⟩
      by_contra hlt
      push Not at hlt
      match l, hlt, hlw with
      | [], _, hlw =>
        exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hlw) (by decide)
      | [a], _, hlw =>
        have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hlw
        revert h0; fin_cases a <;> decide
      | [a, b], _, hlw =>
        have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hlw
        have h1 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 1) hlw
        revert h0 h1; fin_cases a <;> fin_cases b <;> decide
      | _ :: _ :: _ :: _, hlt, _ => simp at hlt; omega
  have hrhs : ∀ (j : ℕ) (hj : j < ([0, 1, 0] : List (Fin 2)).length), j < 1 →
      ([0, 1, 0] : List (Fin 2))[j] ≠ ([0, 1, 0] : List (Fin 2))[1] := by
    intro j _ hj1
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  have he : ([0, 1, 0] : List (Fin 2)).eraseIdx 1 = [0, 0] := rfl
  have h2 : IsReducedWord 2 (([0, 1, 0] : List (Fin 2)).eraseIdx 1) :=
    (h 2 [0, 1, 0] hred 1 (by decide)).mpr (Or.inl hrhs)
  rw [he] at h2
  have h0 : coxLength 2 (wordProd 2 [0, 0]) ≤ 0 :=
    csInf_le' ⟨[], rfl, Equiv.ext fun x => by fin_cases x <;> decide⟩
  have hlen : ([0, 0] : List (Fin 2)).length = 2 := rfl
  rw [IsReducedWord, hlen] at h2
  omega
