import OMAStatements.S_arxiv_2207_09757
import Mathlib.Tactic

/-!
# Disproof for arXiv:2207.09757 (`lem-conv2`)

Refutes the formalized inequality for `|L (N + 1/2) i j|` peaking at `j* = (i - 1 + N) / 2`.
For every `N : ℕ` and `i > 2 * N + 1`, the inequality fails at `j = j* + 1`:
with `j* = (i - 1 + N) / 2`, we have `N ≤ j* < i` and the ratio
`|L (N + 1/2) i (j* + 1)| / |L (N + 1/2) i j*| = ((i - j*)(2i - 2j* + 2N + 1)) / ((j* + 1)(2j* + 1 - 2N))`
exceeds `1` because the numerator minus the denominator equals `(i + 1)(2i + 2N - 1 - 4j*) ≥ i + 1 > 0`
(since `2j* ≤ i - 1 + N` implies `4j* ≤ 2i + 2N - 2`).

Explicitly, at `N = 1`, `i = 4` (so `2 * 1 + 1 < 4` and `j* = (4 - 1 + 1) / 2 = 2`) and `j = 3 ≤ 4`,
we have `L (3/2) 4 2 = -594` and `L (3/2) 4 3 = -924`, giving `|-924| = 924 > 594 = |-594|`.
-/

/-- Explicit counterexample at `N = 1`, `i = 4`, `j = 3` (`j* = 2`) refuting `OMA.S_arxiv_2207_09757.main`:
`L (3/2) 4 2 = -594` while `L (3/2) 4 3 = -924`, so `|L (3/2) 4 3| > |L (3/2) 4 2|`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have hspec := h 1 4 (by omega) 3 (by omega)
  have hdiv : (4 - 1 + 1) / 2 = 2 := by omega
  rw [hdiv] at hspec
  have h2 : OMA.S_arxiv_2207_09757.L (((1 : ℕ) : ℚ) + 1 / 2) 4 2 = -594 := by
    unfold OMA.S_arxiv_2207_09757.L
    norm_num [Finset.prod_range_succ, Nat.choose]
  have h3 : OMA.S_arxiv_2207_09757.L (((1 : ℕ) : ℚ) + 1 / 2) 4 3 = -924 := by
    unfold OMA.S_arxiv_2207_09757.L
    norm_num [Finset.prod_range_succ, Nat.choose]
  rw [h2, h3] at hspec
  norm_num at hspec
