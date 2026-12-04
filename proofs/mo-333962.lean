import OMAStatements.S_mo_333962
import Mathlib

open OMA.S_mo_333962

namespace am26

lemma hind (n : ℕ) (W : Finset (Fin n) → Bool) :
    (if (∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A) then (1:ℝ) else 0) =
      ∑ T : Finset (Fin n), (-1:ℝ) ^ T.card *
        ∏ A : Finset (Fin n), (if W A = true ∧ (A ∩ T).Nonempty then (0:ℝ) else 1) := by
  have h1 : (if (∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A) then (1:ℝ) else 0) =
      ∏ i : Fin n, (if (∃ A, W A = true ∧ i ∈ A) then (1:ℝ) else 0) := by
    rw [Finset.prod_boole]; simp
  have h2 : ∏ i : Fin n, (if (∃ A, W A = true ∧ i ∈ A) then (1:ℝ) else 0) =
      ∏ i : Fin n, (1 + -(if (∃ A, W A = true ∧ i ∈ A) then (0:ℝ) else 1)) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases h : ∃ A, W A = true ∧ i ∈ A <;> simp [h]
  rw [h1, h2, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_neg]
  congr 1
  have flip (p : Prop) [Decidable p] : (if p then (0:ℝ) else 1) =
      if ¬ p then 1 else 0 := by split_ifs <;> rfl
  have l : ∏ i ∈ T, (if (∃ A, W A = true ∧ i ∈ A) then (0:ℝ) else 1) =
      if ∀ i ∈ T, ¬ ∃ A, W A = true ∧ i ∈ A then 1 else 0 := by
    simp_rw [flip]
    rw [Finset.prod_boole]
    congr
  have r : ∏ A : Finset (Fin n), (if W A = true ∧ (A ∩ T).Nonempty then (0:ℝ) else 1) =
      if ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))), ¬ (W A = true ∧ (A ∩ T).Nonempty) then 1 else 0 := by
    simp_rw [flip]
    rw [Finset.prod_boole]
    congr
  rw [l, r]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro h A _ ⟨hw, i, hi⟩
    rw [Finset.mem_inter] at hi
    exact h i hi.2 ⟨A, hw, hi.1⟩
  · rintro h i hi ⟨A, hw, hiA⟩
    exact h A (Finset.mem_univ _) ⟨hw, i, Finset.mem_inter.2 ⟨hiA, hi⟩⟩

end am26

theorem OMA.solution : type_of% @OMA.S_mo_333962.main := by
  intro n p
  unfold coverProb inclExcl
  rw [Finset.sum_filter]
  have e : ∀ W : Finset (Fin n) → Bool,
      (if (∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A) then ∏ A : Finset (Fin n),
        (if W A = true then p A else 1 - p A) else 0) =
      (if (∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A) then (1:ℝ) else 0) *
        ∏ A : Finset (Fin n), (if W A = true then p A else 1 - p A) := by
    intro W; split_ifs <;> simp
  simp_rw [e, am26.hind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun A (b : Bool) =>
    (if b = true ∧ (A ∩ T).Nonempty then (0:ℝ) else 1) * (if b = true then p A else 1 - p A))]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl (fun A _ => ?_)
  by_cases h : (A ∩ T).Nonempty <;> simp [h]
