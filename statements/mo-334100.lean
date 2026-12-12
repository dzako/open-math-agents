import Mathlib

/-!
# The branch set argument for the everywhere differentiable inverse theorem

Source: https://mathoverflow.net/questions/334100 by Arrow.
This is the implication in Question 1 from Theorem 2. See also
T. Tao, The inverse function theorem for everywhere differentiable maps,
and the reference there to Černavskii.

On an open domain in real Euclidean space suppose f is differentiable
at every point with invertible derivative. The derivative estimate
isolates each point in its fiber. Take s(x) to be the sign of the
determinant there. The standard local Brouwer degree calculation gives
Balance below. On a sufficiently small sphere about x the linear
approximation gives a straight-line homotopy avoiding f(x). The degree
is therefore s(x), and remains so for all nearby target values. Their
preimages in that ball form a compact discrete set, hence are finite.
Additivity gives the sum in Balance. This application of ordinary
degree theory is external to the formal implication.

We prove openness from Balance. Then local injectivity is equivalent
to being a local homeomorphism, so the nonseparation assertion in
Theorem 2 gives the connected neighborhoods condition in main.
The conclusion is the local homeomorphism part of the inverse theorem.
Differentiability of the inverse follows by the ordinary pointwise
derivative estimate. The sign function need not be continuous.

We work in metric spaces with a Baire target. The argument does not
require a separate hypothesis about images of branch points or even
that the branch set has empty interior.
-/

namespace OMA.S_mo_334100

open Set Topology

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def regular (f : X → Y) : Set X :=
  {x | ∃ U ∈ 𝓝 x, InjOn f U}

def Balance (f : X → Y) (s : X → ℤ) : Prop :=
  (∀ x, s x = 1 ∨ s x = -1) ∧
  ∀ x, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
    ∃ W : Set Y, IsOpen W ∧ f x ∈ W ∧
      ∀ y ∈ W, ∃ S : Finset X, (∀ a, a ∈ S ↔ a ∈ V ∧ f a = y) ∧
        ∑ a ∈ S, s a = s x

theorem main : ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] [BaireSpace Y]
    (f : X → Y) (s : X → ℤ), Continuous f → Balance f s →
    (∀ x, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ regular f)) →
    IsLocalHomeomorph f := by
  sorry

end OMA.S_mo_334100
