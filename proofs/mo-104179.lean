import OMAStatements.S_mo_104179
import Mathlib

-- Problem: mo-104179
-- Upstream: https://mathoverflow.net/questions/104179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux104179

theorem aux (K : Type*) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (h : A.rank = 1) : (A * A = A ↔ A.trace = 1) := by
  unfold Matrix.rank at h
  rw [finrank_eq_one_iff'] at h
  obtain ⟨⟨w, hw⟩, hw0, hsp⟩ := h
  have hsp' : ∀ x : Fin n → K, ∃ c : K, c • w = A.mulVec x := by
    intro x
    obtain ⟨c, hc⟩ := hsp ⟨A.mulVec x, ⟨x, rfl⟩⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  choose f hf using hsp'
  have hA : ∀ i j, A i j = w i * f (Pi.single j 1) := by
    intro i j
    have := congrFun (hf (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_comm, this]
    rfl
  set v : Fin n → K := fun j => f (Pi.single j 1) with hv
  have hw0' : w ≠ 0 := by
    intro h0
    apply hw0
    exact Subtype.ext h0
  obtain ⟨i0, hi0⟩ : ∃ i, w i ≠ 0 := by
    by_contra hcon
    apply hw0'
    funext i
    by_contra hi
    exact hcon ⟨i, hi⟩
  have htr : A.trace = ∑ j, v j * w j := by
    simp only [Matrix.trace, Matrix.diag_apply, hA]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hmul : ∀ i k, (A * A) i k = (∑ j, v j * w j) * A i k := by
    intro i k
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hA i j, hA j k, hA i k]
    ring
  rw [htr]
  constructor
  · intro hAA
    -- find nonzero entry
    obtain ⟨x, hx⟩ : ∃ x, A.mulVec x ≠ 0 := by
      obtain ⟨x, hx⟩ := hw
      exact ⟨x, by
        have : A.mulVec x = w := hx
        rw [this]; exact hw0'⟩
    have hAne : ∃ i k, A i k ≠ 0 := by
      by_contra hcon
      apply hx
      have : A = 0 := by
        ext i k
        by_contra hik
        exact hcon ⟨i, k, hik⟩
      rw [this, Matrix.zero_mulVec]
    obtain ⟨i, k, hik⟩ := hAne
    have h1 := hmul i k
    rw [hAA] at h1
    have h2 : ((∑ j, v j * w j) - 1) * A i k = 0 := by
      rw [sub_mul, ← h1]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hik
  · intro hs
    ext i k
    rw [hmul, hs, one_mul]

end OMA.Aux104179

theorem OMA.solution : type_of% @OMA.S_mo_104179.main := by
  intro K _ n A h
  exact OMA.Aux104179.aux K n A h
