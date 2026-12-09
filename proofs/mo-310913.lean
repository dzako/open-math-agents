import OMAStatements.S_mo_310913
import Mathlib.Tactic

/-!
# Proof of the two-point Wasserstein transport formula (`mo-310913`)

For any coupling `(a, b, c, d)` with `a + b = 1/2` and `a + c = p`, we have
`p - 1/2 = c - b`, so `|p - 1/2| = |c - b| ≤ b + c` (since `0 ≤ b, c`),
giving `D * |p - 1/2| ≤ D * (b + c)` for `D ≥ 0`. Equality is attained by
`(p, 1/2 - p, 0, 1/2)` when `p ≤ 1/2` and `(1/2, 0, p - 1/2, 1 - p)` when `1/2 < p`.
-/

namespace OMA.P_mo_310913

open OMA.S_mo_310913

private lemma solve_main : ∀ (p D : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D),
    (∀ a b c d, coupling p a b c d → D * |p - 1/2| ≤ D * (b+c)) ∧
    ∃ a b c d, coupling p a b c d ∧ D * (b+c) = D * |p - 1/2| := by
  intro p D hp hp1 hD
  constructor
  · rintro a b c d ⟨_, hb, hc, _, hab, _, hac, _⟩
    have hdiff : p - 1 / 2 = c - b := by linarith
    have habs : |p - 1 / 2| ≤ b + c := by
      rw [hdiff, abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_left habs hD
  · by_cases h : p ≤ 1 / 2
    · refine ⟨p, 1 / 2 - p, 0, 1 / 2, ?_, ?_⟩
      · refine ⟨hp, by linarith, le_rfl, by norm_num, by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonpos (by linarith)]
        ring
    · refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ?_, ?_⟩
      · refine ⟨by norm_num, le_rfl, by linarith, by linarith, by ring, by ring, by ring, by ring⟩
      · rw [abs_of_nonneg (by linarith)]
        ring

end OMA.P_mo_310913

theorem OMA.solution : type_of% @OMA.S_mo_310913.main :=
  OMA.P_mo_310913.solve_main
