import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1
import Mathlib

-- Step CasasAlvero.casas_alvero_conjecture.R1.H1.R1.H2: hypothesis H2 of reduction CasasAlvero.casas_alvero_conjecture.R1.H1.R1
-- Credit: @ryanchard
-- Simple roots: the coefficient of order 1 is the value at 0 of the derivative; by the product
-- rule only the term at the root located at 0 survives, a product of nonzero differences.

open Polynomial

lemma ca_key {K : Type} [Field K] (t : Finset K) (c : K → K) (w : K) (hw : w ∈ t)
    (hc0 : c w = 0) (hc : ∀ a ∈ t, a ≠ w → c a ≠ 0) :
    (∏ r ∈ t, (X + C (c r)) : K[X]).coeff 1 ≠ 0 := by
  classical
  have h1 : (∏ r ∈ t, (X + C (c r)) : K[X]).coeff 1 =
      (derivative (∏ r ∈ t, (X + C (c r)) : K[X])).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [h1, derivative_prod_finset, eval_finsetSum]
  rw [Finset.sum_eq_single w]
  · simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one, eval_prod,
      eval_add, eval_X, eval_C, zero_add]
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    exact hc a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  · intro b _ hbw
    simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one, eval_prod,
      eval_add, eval_X, eval_C, zero_add]
    apply Finset.prod_eq_zero (i := w)
    · exact Finset.mem_erase.mpr ⟨fun h => hbw h.symm, hw⟩
    · exact hc0
  · intro h
    exact absurd hw h

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1.H2 := by
  intro K _ _ s _ h0 hab hnd
  classical
  obtain ⟨a, ha, b, hb, _, _, hne⟩ := hab
  have hs : s = s.toFinset.val := (Multiset.toFinset_val s).symm ▸ (Multiset.dedup_eq_self.mpr hnd).symm
  refine ⟨1, ?_, ?_, ?_⟩
  · have : 1 < s.toFinset.card :=
      Finset.one_lt_card.mpr ⟨a, Multiset.mem_toFinset.mpr ha, b, Multiset.mem_toFinset.mpr hb, hne⟩
    rw [Multiset.toFinset_card_of_nodup hnd] at this
    exact this
  · rw [hs, ← Finset.prod_eq_multiset_prod]
    have := ca_key s.toFinset (fun r => -r) 0 (Multiset.mem_toFinset.mpr h0) (by simp)
      (fun r _ hr => neg_ne_zero.mpr hr)
    simpa [sub_eq_add_neg] using this
  · intro z hz _
    rw [hs, ← Finset.prod_eq_multiset_prod]
    exact ca_key s.toFinset (fun r => z - r) z (Multiset.mem_toFinset.mpr hz) (sub_self z)
      (fun r _ hr => sub_ne_zero.mpr (Ne.symm hr))
