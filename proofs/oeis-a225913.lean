import OMAStatements.S_oeis_a225913
import Mathlib.Tactic

open OMA.S_oeis_a225913


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem noearly : ∀ k : Fin 129, 1 ≤ k.val →
    (step 1033)^[k.val] 1 ≠ 1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem nocandidate : ∀ n : Fin 517, n.val ≠ 169 →
    1 < n.val → ¬ n.val.Prime → Nat.Coprime n.val 6 →
    (step (2 * n.val - 1))^[oddPart (n.val - 1)] 1 ≠ 1 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225913.main := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    have h : oddPart (517 - 1) = 129 := by decide
    rw [h]
    constructor
    · exact ⟨by decide, by decide⟩
    · intro k hk
      change 129 ≤ k
      by_contra! hlt
      exact noearly ⟨k, hlt⟩ hk.1 hk.2
  · intro n hn
    change 517 ≤ n
    by_contra! hnlt
    rcases hn with ⟨h1, hp, hc, hperiod⟩
    by_cases h169 : n = 169
    · subst n
      have hb : oddPart (169 - 1) ≤ 7 :=
        hperiod.2 (show 1 ≤ 7 ∧ (step (2 * 169 - 1))^[7] 1 = 1 from by decide)
      exact (by decide : ¬ oddPart (169 - 1) ≤ 7) hb
    · exact nocandidate ⟨n, hnlt⟩ h169 h1 hp hc hperiod.1.2
