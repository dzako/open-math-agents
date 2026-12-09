import OMAStatements.S_mo_50804
import Mathlib

/-!
Write `d = 1 + 2p`, `a = α d³ = p(2+p)³` and `b = β d = p³(2+p)`. Multiplying the expression
by `d¹²` turns it into a polynomial in `a`, `b`, `d`, which vanishes identically in `p` once
`a`, `b`, `d` are substituted. Since `d ≠ 0`, the expression itself vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp α β
  have hα : α * (1 + 2 * p) ^ 3 = p * (2 + p) ^ 3 := div_mul_cancel₀ _ (pow_ne_zero 3 hp)
  have hβ : β * (1 + 2 * p) = p ^ 3 * (2 + p) := div_mul_cancel₀ _ hp
  clear_value α β
  have h1 : ((α ^ 2 + β ^ 2 + 6 * α * β) ^ 2 - 16 * α * β * (4 * (1 + α * β) - 3 * (α + β)) ^ 2)
      * (1 + 2 * p) ^ 12 =
      ((α * (1 + 2 * p) ^ 3) ^ 2 + (β * (1 + 2 * p)) ^ 2 * (1 + 2 * p) ^ 4
          + 6 * (α * (1 + 2 * p) ^ 3) * (β * (1 + 2 * p)) * (1 + 2 * p) ^ 2) ^ 2
        - 16 * (α * (1 + 2 * p) ^ 3) * (β * (1 + 2 * p))
          * (4 * ((1 + 2 * p) ^ 4 + (α * (1 + 2 * p) ^ 3) * (β * (1 + 2 * p)))
            - 3 * ((α * (1 + 2 * p) ^ 3) * (1 + 2 * p) + (β * (1 + 2 * p)) * (1 + 2 * p) ^ 3)) ^ 2 := by
    ring
  rw [hα, hβ] at h1
  have h3 : ((α ^ 2 + β ^ 2 + 6 * α * β) ^ 2 - 16 * α * β * (4 * (1 + α * β) - 3 * (α + β)) ^ 2)
      * (1 + 2 * p) ^ 12 = 0 := by
    rw [h1]
    ring
  exact (mul_eq_zero.1 h3).resolve_right (pow_ne_zero 12 hp)
