import Mathlib

/-!
# Increasing integer sequences commuting with a quadratic map

Source: https://mathoverflow.net/questions/449289 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

The author asks for solutions on all positive integers, their number, and the
number of free choices. The continuum is the number of infinite binary sequences.
We represent a sequence on positive integers by fixing its unused zeroth term
to zero. Faster than linear means eventual domination of each fixed multiple of n.
-/

namespace OMA.S_mo_449289

open Filter Cardinal

def f (n : ℕ) : ℕ := (n^2+n+4)/2

def IsSolution (g : ℕ → ℕ) : Prop :=
  g 0 = 0 ∧ StrictMono g ∧
  (∀ n > 0, f (g n) = g (f n) ∧ f n+1 < g n ∧ g n < f (f n)-1 ∧ g n ≠ n) ∧
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, C*n < g n

theorem main : Cardinal.mk {g : ℕ → ℕ // IsSolution g} = 𝔠 := by
  sorry

end OMA.S_mo_449289
