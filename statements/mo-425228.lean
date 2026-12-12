import Mathlib

/-!
# No Schauder basis for the semimartingale Hardy space in general

Source: Carlos_Petterson, Schauder basis of the Hardy space of semi-martingales,
MathOverflow question 425228, https://mathoverflow.net/questions/425228.

The source asks for a Schauder basis on an arbitrary filtered probability space
and asserts that the semimartingale Hardy space is separable. The one-point
probability space already supplies a counterexample. An adapted process is
then deterministic; any local martingale starting at zero is zero. Therefore
the infimum over decompositions X = M + A in the source is exactly the total
variation of X, independently of p in [1,2].

IsPath below defines this concrete one-point space: all real cadlag paths of finite
total variation on the half-line, canonically extended by zero to negative
times. The strict inequality x < 0 permits an arbitrary initial jump X(0),
and the global variation includes that jump, as required by the convention
A(0) = Delta A(0) = X(0) in the source.

The statement records the defining Schauder basis property: every path has a
unique real coefficient sequence whose partial sums converge to it in total
variation. Its negation answers the source question in general. Unit jumps
at distinct times in (0,1) have variation-distance two, so this space is not
separable and admits no such sequence. The variation in the statement is
finite for all differences and finite linear combinations of these paths.
-/

namespace OMA.S_mo_425228

open Set Filter
open scoped Topology

/-- Cadlag paths of finite total variation with the canonical zero extension. -/
def IsPath (f : ℝ → ℝ) : Prop :=
  (∀ x < 0, f x = 0) ∧ BoundedVariationOn f univ ∧
  (∀ x, ContinuousWithinAt f (Ici x) x) ∧
  ∀ x, ∃ l, Tendsto f (𝓝[Iio x] x) (𝓝 l)

/-- Convergence of partial sums in the actual total-variation norm. -/
def Expansion (b : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  Tendsto (fun n => (eVariationOn (fun t => f t -
    ∑ i ∈ Finset.range n, c i * b i t) univ).toReal) atTop (𝓝 0)

/-- Every path has a unique convergent expansion in the sequence. -/
def HasBasis : Prop := ∃ b : ℕ → ℝ → ℝ, (∀ n, IsPath (b n)) ∧
  ∀ f : ℝ → ℝ, IsPath f → ∃! c : ℕ → ℝ, Expansion b f c

/-- The unique-expansion definition of a countable Schauder basis in this Hardy space. -/
theorem main : HasBasis := by
  sorry

end OMA.S_mo_425228
