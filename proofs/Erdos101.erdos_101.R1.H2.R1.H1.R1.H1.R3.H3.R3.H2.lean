import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable extra geometry, combinatorics, and algebra lemmas for Wave-6B Erdos101 reductions
-/

namespace Scratch101W6B

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

-- ============================================================================
-- Group A & B (B1, B2, B3): Irreducible polynomial & four-point line lemmas
-- ============================================================================
theorem b_irred_deg2_props :
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree →
      F ≠ 0 ∧ 1 ≤ F.totalDegree := by
  intro F hFi h2
  exact ⟨hFi.ne_zero, by omega⟩

-- ============================================================================
-- Group C (B4, B5): EqvGen monotonicity for (b e / a e)
-- ============================================================================
-- ============================================================================
-- Group D (B6, B7): General tripartite (no x-distinctness assumption)
-- ============================================================================
-- ============================================================================
-- Group E (B8, B9): Anchor-block set-difference & nonemptiness lemmas
-- ============================================================================
-- ============================================================================
-- Group F (B10: #48548): Tripartite ℝ² × ℝ² × ℝ² without x-distinctness
-- ============================================================================
end Scratch101W6B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H2 := Scratch101W6B.b_irred_deg2_props
