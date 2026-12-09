import OMAReductions.R_mo_234468_R1
import Mathlib

-- Step mo-234468.R1.H1
-- Credit: @faddat

open Polynomial

theorem OMA.solution : OMA.R_mo_234468_R1.H1 := by
  unfold OMA.R_mo_234468_R1.H1
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    have h2 : Nat.divisors 2 = {1, 2} := by decide
    unfold OMA.S_mo_234468.divisorPolynomial
    rw [h2, Finset.sum_pair (by norm_num)]
    exact ⟨X, by ring⟩
  · rintro n ⟨hn, hdvd⟩
    by_contra hlt
    have h1 : n = 1 := by omega
    subst h1
    have hd : Nat.divisors 1 = {1} := by decide
    unfold OMA.S_mo_234468.divisorPolynomial at hdvd
    rw [hd, Finset.sum_singleton] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have := congrArg (fun p : ℚ[X] => p.eval (-1)) hq
    simp at this
