import Mathlib

/-!
# Smoothness up to the boundary for the heat equation with incompatible initial data

Source: https://mathoverflow.net/questions/41421 (Dorian, 7 October 2010; CC BY-SA 2.5)
Credit: @dzako

The question (MathOverflow 41421) reads:
  I'm trying to understand the compatibility conditions for regularity of second order
  parabolic equations. Let's consider the equation `u_t - L u = f` with `u(0) = g` on
  `Ω × [0, T)` with `u = 0` on `Γ_T`, the parabolic boundary of `Ω × [0, T)`. We need the
  assumptions that `d^{m-1} f / d t^{m-1} (0) - L g_{m-1} ∈ H_0^1(Ω)` for the `L^2` theory to work
  to conclude smoothness up to the boundary [...]. As far as I can tell this is required so that
  we don't have the following situation: `u_t - u_xx = 0` on `[0,1] × [0,1]` with `u(0,x) = 1`
  and `u(t,0) = u(t,1) = 0`. Here we clearly can't have differentiability up to the boundary
  since `1 ≠ 0`. However after time `t = 0` it would appear to me that this problem goes away,
  ie. that the solutions are smooth up to the boundary except at `t = 0`. Is this the case?
  Can people perhaps share insightful examples?

What is stated. The answer to the yes/no question is yes, for the asker's example: the problem
has a solution that is smooth up to the boundary at every positive time. Precisely, there is a
function `u(t, x)` (time `t`, space `x`) which
* is `C^∞` in `(t, x)` on `(0, ∞) × [0, 1]`, with derivatives taken within this set, so up to
  the lateral boundary `x ∈ {0, 1}`;
* solves `u_t = u_xx` for `t > 0` and `0 < x < 1`;
* satisfies the boundary condition `u(t, 0) = u(t, 1) = 0` for `t > 0`;
* takes the initial value `1` in the sense of the `L^2` theory the question refers to:
  `∫_0^1 (u(t, x) - 1)^2 dx → 0` as `t → 0⁺` (for `t > 0`, `u(t, ·)` is continuous on
  `[0, 1]` by the first item, so these integrals are genuine Lebesgue integrals).
So the incompatibility `1 ≠ 0` only affects the corners `t = 0`, `x ∈ {0, 1}`.

Not stated here: uniqueness of this solution (classical, by the energy identity in the `L^2`
class) and the general compatibility conditions.
-/

namespace OMA.S_mo_41421

open Filter Topology
open scoped ContDiff

/-- **MathOverflow 41421.** The heat equation on `[0, 1]` with zero boundary values and initial
value `1` has a solution which is smooth up to the boundary for all positive times. -/
theorem main :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ioi 0 ×ˢ Set.Icc 0 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s => u s x) t = deriv (deriv (fun y => u t y)) x) ∧
      (∀ t : ℝ, 0 < t → u t 0 = 0 ∧ u t 1 = 0) ∧
      Tendsto (fun t => ∫ x in (0 : ℝ)..1, (u t x - 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_41421
