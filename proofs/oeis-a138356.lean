import OMAStatements.S_oeis_a138356

-- Problem: A138356, the binomial formula for the moments (OEIS)
-- Upstream: formal-conjectures statements/oeis-a138356.lean (declaration OMA.S_oeis_a138356.main)
-- Credit: @yhay81
-- Finite computation: Catalan numbers and binomials rewritten through descFactorial, then
-- checked by the kernel.

namespace OMA.PA138356

open OMA.S_oeis_a138356

/-- `C(n, k)` through `descFactorial`, which the kernel evaluates quickly. -/
def chooseD (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- `Catalan(m)` from the central binomial coefficient. -/
def catD (m : ℕ) : ℕ := chooseD (2 * m) m / (m + 1)

def cD (i : ℕ) : ℤ := if i % 2 = 0 then (catD (i / 2) : ℤ) else 0

theorem choose_eq (n k : ℕ) : n.choose k = chooseD n k :=
  Nat.choose_eq_descFactorial_div_factorial n k

theorem c_eq (i : ℕ) : c i = cD i := by
  unfold c cD catD
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, choose_eq]

end OMA.PA138356

open OMA.S_oeis_a138356 OMA.PA138356 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138356.main := by
  simp only [c_eq, choose_eq]
  decide +kernel
