import OMAStatements.S_mo_264814
import Mathlib

/-!
The set of pairwise sums is the image of `k ↦ 2a + d k` on `{0, …, 2n}` (each `k ≤ 2n` is `i + j`
with `i = min k n`), and this map is injective since `d > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  show ((Finset.range (n+1) ×ˢ Finset.range (n+1)).image
      (fun ij : ℕ × ℕ => (a+d*ij.1)+(a+d*ij.2))).card = 2*n+1
  have key : ((Finset.range (n+1) ×ˢ Finset.range (n+1)).image
      (fun ij => (a+d*ij.1)+(a+d*ij.2))) =
      (Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*k) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨min k n, k - min k n, ⟨by omega, by omega⟩, ?_⟩
      have e : ((min k n : ℕ) : ℤ) + ((k - min k n : ℕ) : ℤ) = k := by omega
      linear_combination d * e
  rw [key, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro x y hxy
  simp only at hxy
  have e : d * (x : ℤ) = d * y := by linarith
  exact_mod_cast mul_left_cancel₀ hd.ne' e
