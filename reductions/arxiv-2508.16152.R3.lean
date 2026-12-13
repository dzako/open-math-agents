import OMAStatements.S_arxiv_2508_16152
import Mathlib

/-!
Use logarithmic side length and split off the torsion exponential in the
Dirichlet energy gap above the first Landau level. Lotoreichik and Morin
(arXiv:2509.08412, Theorem 5) give the quantitative torsion deficit in H2.
A second derivative estimate on the remainder suffices on a fixed
neighbourhood of the square. Away from the square a value bound suffices.
H4 retains the operator estimates and the bounded field problem.
-/

namespace OMA.R_arxiv_2508_16152_R3

open OMA.S_arxiv_2508_16152

/-- Two interval estimates for the correction at a stationary point. -/
def H1 : Prop :=
  ∀ (F G H : ℝ → ℝ) (r K : ℝ), 0 ≤ K → G 0 = 0 →
    (∀ x ∈ Set.Icc 0 r, HasDerivAt F (G x) x ∧ HasDerivAt G (H x) x ∧ |H x| ≤ K) →
    ∀ x ∈ Set.Icc 0 r, |F x - F 0| ≤ K * x ^ 2

/-- Uniform coercivity of the torsion deficit up to any smaller scale. -/
def H2 : Prop :=
  ∀ x s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ x →
    s ^ 2 / 192 ≤ (Real.exp x ^ 2 - 1) ^ 2 / (24 * (1 + Real.exp x ^ 4))

/-- The gap factorization and two remainder bounds imply a strict minimum. -/
def H3 : Prop :=
  (∀ x s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ x →
    s ^ 2 / 192 ≤ (Real.exp x ^ 2 - 1) ^ 2 / (24 * (1 + Real.exp x ^ 4))) →
  ∀ (L M F : ℝ → ℝ) (B r : ℝ), 0 < B → 0 < r → r ≤ 1 →
    (∀ x : ℝ, 0 ≤ x → B < L x ∧ Real.log (L x - B) = F x - 2*B*M x ∧
      (Real.exp x ^ 2 - 1) ^ 2 / (24 * (1 + Real.exp x ^ 4)) ≤ M 0 - M x) →
    (∀ x ∈ Set.Icc 0 r, |F x - F 0| ≤ B / 200 * x ^ 2) →
    (∀ x : ℝ, r < x → F 0 - F x ≤ B / 200 * r ^ 2) →
    ∀ x : ℝ, 0 < x → L 0 < L x

/-- Spectral input, including a separate compact field range. -/
def H4 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    (∀ a B : ℝ, 0 < a → |B| ≤ A → lowestEigenvalue 1 B ≤ lowestEigenvalue a B) ∧
    ∀ B : ℝ, A < |B| →
      ∃ (L M F G H : ℝ → ℝ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
      (∀ a : ℝ, 0 < a → lowestEigenvalue a B = L |Real.log a|) ∧
      (∀ x : ℝ, 0 ≤ x → |B| < L x ∧ Real.log (L x - |B|) = F x - 2 * |B| * M x ∧
        (Real.exp x ^ 2 - 1) ^ 2 / (24 * (1 + Real.exp x ^ 4)) ≤ M 0 - M x) ∧
      G 0 = 0 ∧
      (∀ x ∈ Set.Icc 0 r, HasDerivAt F (G x) x ∧ HasDerivAt G (H x) x ∧ |H x| ≤ |B| / 200) ∧
      (∀ x : ℝ, r < x → F 0 - F x ≤ |B| / 200 * r ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2508_16152.main := by
  intro calculus shape compare data a B ha
  obtain ⟨A, hA, small, large⟩ := data
  rcases le_or_gt |B| A with h | h
  · exact small a B ha h
  obtain ⟨L, M, F, G, H, r, hr, hr1, spec, gap, stat, diff, far⟩ := large B h
  have pos := hA.trans h
  have close := calculus F G H r (|B| / 200) (by positivity) stat diff
  rw [spec 1 one_pos, spec a ha, Real.log_one, abs_zero]
  rcases (abs_nonneg (Real.log a)).eq_or_lt with he | hp
  · exact le_of_eq (congrArg L he)
  exact (compare shape L M F |B| r pos hr hr1 gap close far _ hp).le

end OMA.R_arxiv_2508_16152_R3
