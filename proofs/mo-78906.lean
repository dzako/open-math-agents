import OMAStatements.S_mo_78906
import Mathlib

namespace P14mo78906
open OMA.S_mo_78906 MvPolynomial

theorem bd_none {n : ℕ} (B : Finset (Fin n)) : blockDegree B none = 1 := by
  simp [blockDegree, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

theorem bd_some {n : ℕ} (B : Finset (Fin n)) (i : Fin n) :
    blockDegree B (some i) = if i ∈ B then 1 else 0 := by
  simp [blockDegree, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

theorem td_none (a n : ℕ) : targetDegree a n none = a := by
  simp [targetDegree, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

theorem td_some (a n : ℕ) (i : Fin n) : targetDegree a n (some i) = 1 := by
  simp [targetDegree, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]

theorem sum_none {n : ℕ} (t : Finset (Finset (Fin n))) :
    (∑ B ∈ t, blockDegree B) none = t.card := by
  rw [Finsupp.finset_sum_apply]
  simp [bd_none]

theorem sum_some {n : ℕ} (t : Finset (Finset (Fin n))) (i : Fin n) :
    (∑ B ∈ t, blockDegree B) (some i) = (t.filter (fun B => i ∈ B)).card := by
  rw [Finsupp.finset_sum_apply]
  simp [bd_some, Finset.sum_boole]

theorem key {a n : ℕ} (t : Finset (Finset (Fin n))) :
    (∑ B ∈ t, blockDegree B) = targetDegree a n ↔
      (t.card = a ∧ ∀ i, (t.filter (fun B => i ∈ B)).card = 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun g => g none) h
      simpa [sum_none, td_none] using this
    · intro i
      have := congrArg (fun g => g (some i)) h
      simpa [sum_some, td_some] using this
  · rintro ⟨h1, h2⟩
    ext o
    cases o with
    | none => rw [sum_none, td_none, h1]
    | some i => rw [sum_some, td_some, h2]

end P14mo78906

open P14mo78906 OMA.S_mo_78906 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  classical
  unfold generatingPolynomial partitions
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  apply Finset.filter_congr
  intro t _
  exact key t
