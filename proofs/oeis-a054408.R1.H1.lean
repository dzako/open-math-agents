import OMAReductions.R_oeis_a054408_R1
import Mathlib

/-!
Step oeis-a054408.R1.H1: the greedy sequence exists.

Proof. For any finite set `U` and any `s` there is an admissible next term: take a prime
`p ≥ s + max U + 1` and `m = p - s`; then `m > 0`, `m ∉ U` and `s + m = p` is prime. Build the
sequence from its state (the set of used values and the partial sum): the next term is the least
admissible `m` (`Nat.find`), and the state is updated by inserting it and adding it to the sum.
By induction the state after `n` terms is `(used a n, partialSum a n)`, so each term is the least
eligible one, which is `IsGreedy`.
-/

namespace OMA.A054408R1H1Proof

open OMA.S_oeis_a054408

/-- Some positive number outside a finite set makes a prime sum with `s`. -/
theorem exists_next (U : Finset ℕ) (s : ℕ) : ∃ m : ℕ, 0 < m ∧ m ∉ U ∧ (s + m).Prime := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (s + U.sup id + 1)
  refine ⟨p - s, by omega, ?_, ?_⟩
  · intro hm
    have h := Finset.le_sup (f := id) hm
    simp only [id] at h
    omega
  · rwa [Nat.add_sub_cancel' (by omega)]

/-- The least positive number outside `U` whose sum with `s` is prime. -/
noncomputable def next (U : Finset ℕ) (s : ℕ) : ℕ := Nat.find (exists_next U s)

/-- The used set and the partial sum after `n` terms. -/
noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | n + 1 => (insert (next (state n).1 (state n).2) (state n).1,
      (state n).2 + next (state n).1 (state n).2)

/-- The greedy sequence (the value at `0` is irrelevant). -/
noncomputable def seq : ℕ → ℕ
  | 0 => 0
  | n + 1 => next (state n).1 (state n).2

theorem state_eq (n : ℕ) : state n = (used seq n, partialSum seq n) := by
  induction n with
  | zero =>
    rw [OMA.R_oeis_a054408_R1.used_zero, OMA.R_oeis_a054408_R1.partialSum_zero]
    rfl
  | succ n ih =>
    have hs : seq (n + 1) = next (used seq n) (partialSum seq n) := by
      simp only [seq, ih]
    rw [state, OMA.R_oeis_a054408_R1.used_succ, OMA.R_oeis_a054408_R1.partialSum_succ, ih, hs]

theorem seq_succ (n : ℕ) : seq (n + 1) = next (used seq n) (partialSum seq n) := by
  simp only [seq, state_eq]

theorem isGreedy : IsGreedy seq := by
  intro n
  rw [seq_succ]
  refine ⟨?_, fun m hm => ?_⟩
  · exact Nat.find_spec (exists_next (used seq n) (partialSum seq n))
  · exact Nat.find_min' (exists_next (used seq n) (partialSum seq n)) hm

end OMA.A054408R1H1Proof

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 :=
  ⟨OMA.A054408R1H1Proof.seq, OMA.A054408R1H1Proof.isGreedy⟩
