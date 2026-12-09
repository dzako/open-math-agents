import OMAReductions.R_oeis_a089381_R1_H2_R1

-- Step oeis-a089381.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089381.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ k : ℕ, 30 < k → k ≤ 180 → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k

open OMA.S_oeis_a089381

/- The reduction of @josephabickel already includes H1_holds through 180.
   Here the common transient and exact period are certified independently.
   A power of two in the seed only adds initial halving steps. -/
private theorem cycles : ∀ i : Fin 1000, let a := P^[18] (i.val+1)
    P (P a) = a ∧ P a ≠ a := by
  decide +kernel

-- The uniform transient cannot be shortened, even for unscaled seeds.
private theorem sharpTransient : ∀ i : Fin 18, P^[i.val+2] 839 ≠ P^[i.val] 839 := by
  decide +kernel

private theorem descend (d e : ℕ) : P^[e] (d*2^e) = d := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, ← Nat.mul_assoc]
    have halve (x : ℕ) : P (x*2) = x := by simp [P]
    rw [halve,ih]

private theorem eventual (d e t : ℕ) (hd : 1 ≤ d) (hu : d ≤ 1000) (ht : e+18 ≤ t) :
    P^[t+2] (d*2^e) = P^[t] (d*2^e) ∧ P^[t+1] (d*2^e) ≠ P^[t] (d*2^e) := by
  have h := cycles ⟨d-1,by omega⟩
  dsimp only at h
  rw [show d-1+1 = d by omega] at h
  induction t, ht using Nat.le_induction with
  | base =>
    have a : P^[e+18] (d*2^e) = P^[18] d := by
      rw [Nat.add_comm e 18, Function.iterate_add_apply, descend]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', a]
    exact h
  | succ t _ ih =>
    constructor
    · rw [show t+1+2 = t+2+1 by omega, Function.iterate_succ_apply', ih.1]
      exact (Function.iterate_succ_apply' P t _).symm
    · rw [show t+1+1=t+2 by omega, ih.1]
      exact Ne.symm ih.2

theorem OMA.solution : OMA.R_oeis_a089381_R1_H2_R1.H1 := by
  intro k lo hi
  refine ⟨18,2,by decide,?_⟩
  simpa using (eventual k 0 18 (by omega) (by omega) (by omega)).1
