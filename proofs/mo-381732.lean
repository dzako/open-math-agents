import OMAStatements.S_mo_381732
import Mathlib

/-!
A sum of products of nonnegative numbers is nonnegative. For n ≥ 2, the first two
standard basis vectors are unit vectors in the cone with dot product zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  refine ⟨fun x y hx hy => Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i), ?_⟩
  have key : ∀ a b : Fin n, OMA.S_mo_381732.dot n (Pi.single a 1) (Pi.single b 1) =
      (Pi.single b (1:ℝ) : Fin n → ℝ) a := by
    intro a b
    unfold OMA.S_mo_381732.dot
    rw [Finset.sum_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_mul]
  have hcone : ∀ a : Fin n, OMA.S_mo_381732.cone n (Pi.single a 1) := by
    intro a i
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne zero_ne_one
  refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1, hcone _, hcone _, ?_, ?_, ?_⟩
  · rw [key, Pi.single_eq_same]
  · rw [key, Pi.single_eq_same]
  · rw [key, Pi.single_eq_of_ne hne]
