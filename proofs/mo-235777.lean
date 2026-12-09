import OMAStatements.S_mo_235777
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hzm
  have hz : ∀ j : ℕ, z ^ j = z ^ (j % m) := by
    intro j
    calc z ^ j = z ^ (m * (j / m) + j % m) := by rw [Nat.div_add_mod]
      _ = (z ^ m) ^ (j / m) * z ^ (j % m) := by rw [pow_add, pow_mul]
      _ = z ^ (j % m) := by rw [hzm, one_pow, one_mul]
  have hsum : ∀ (h : ℕ → ℂ),
      (∑ j ∈ Finset.range (n + 1), h j * z ^ j) =
      ∑ r ∈ Finset.range m,
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % m = r), h j) * z ^ r := by
    intro h
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1)) (t := Finset.range m)
      (g := fun j => j % m) (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))
      (fun j => h j * z ^ j)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hz j, (Finset.mem_filter.mp hj).2]
  rw [← hsum (fun j => ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ))]
  rw [Polynomial.bernoulli_def]
  simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_monomial, Rat.coe_castHom]
  refine Finset.sum_congr rfl fun k _ => by push_cast; ring
