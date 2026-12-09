import OMAStatements.S_arxiv_2506_24089
import Mathlib

open OMA.S_arxiv_2506_24089 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_24089.main := by
  intro p _ A
  have key : ∀ u v : ℤ_[p], unipotent u * representative 0 * unipotent v =
      !![(p : ℤ_[p]), p * v + u; 0, 1] := by
    intro u v
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipotent, representative, Matrix.mul_apply, Fin.sum_univ_two]
  have key2 : ∀ x t : ℤ_[p], representative x * unipotent t =
      !![(p : ℤ_[p]), p * t + x; 0, 1] := by
    intro x t
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipotent, representative, Matrix.mul_apply, Fin.sum_univ_two]
  have entry : ∀ a b : ℤ_[p], !![(p : ℤ_[p]), a; 0, 1] = !![(p : ℤ_[p]), b; 0, 1] → a = b := by
    intro a b h
    have := congrFun (congrFun h 0) 1
    simpa using this
  constructor
  · rintro ⟨u, v, rfl⟩
    rw [key]
    obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range ((p : ℤ_[p]) * v + u)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    refine ⟨⟨n, hn⟩, ⟨t, ?_⟩, ?_⟩
    · rw [key2]
      have e : (p : ℤ_[p]) * v + u = p * t + (n : ℤ_[p]) := by linear_combination ht
      rw [e]
    · rintro j ⟨t', ht'⟩
      rw [key2] at ht'
      have h := entry _ _ ht'
      have h2 : ((j.val : ℕ) : ℤ_[p]) - (n : ℤ_[p]) = p * (t - t') := by
        linear_combination ht - h
      have h3 := congrArg PadicInt.toZMod h2
      simp only [map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h3
      have h4 : ((j.val : ℕ) : ZMod p) = (n : ZMod p) := sub_eq_zero.mp h3
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt hn] at h4
      exact Fin.ext h4
  · rintro ⟨i, ⟨t, ht⟩, _⟩
    exact ⟨p * t + i, 0, by rw [ht, key, key2]; simp⟩
