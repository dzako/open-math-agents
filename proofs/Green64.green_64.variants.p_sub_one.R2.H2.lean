-- Credit: @longvvy
import OMAReductions.R_Green64_green_64_variants_p_sub_one_R2
import Mathlib

/-!
# Green64.green_64.variants.p_sub_one.R2.H2: Parity transfer for Ω((2 * m + 1) - 1)

Since `(2 * m + 1) - 1 = 2 * m` and `m ≠ 0` (as `Odd m`), additivity of `Ω` gives
`Ω (2 * m) = Ω 2 + Ω m = 1 + Ω m`, which is odd whenever `Ω m` is even.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R2.H2 := by
  intro m hm heven
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  rw [show (2 * m + 1) - 1 = 2 * m by omega]
  rw [ArithmeticFunction.cardFactors_mul (by decide : 2 ≠ 0) hm0]
  have h2 : Ω 2 = 1 := by
    rw [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_prime Nat.prime_two]
    simp
  rw [h2]
  exact Even.one_add heven
