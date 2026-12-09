import OMAStatements.S_arxiv_2502_04799
import Mathlib

namespace OMA.P_arxiv_2502_04799

open scoped BigOperators

/-- Per-term bound: log log r is at most log r / log a - 1 + log log a. -/
theorem term_bound (a r : ℝ) (ha : 1 < a) (hr : 1 < r) :
    Real.log (Real.log r) ≤ Real.log r / Real.log a - 1 + Real.log (Real.log a) := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hx : 0 < Real.log r / Real.log a := div_pos hlr hla
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div hlr.ne' hla.ne'] at h1
  linarith

/-- Log of the scaled ratio splits. -/
theorem log_ratio (a : ℝ) (b : ℕ → ℝ) (ha : 0 < a) (hb : ∀ j, 0 < b j) (j : ℕ) :
    Real.log (a * b j / b (j + 1)) = Real.log a + (Real.log (b j) - Real.log (b (j + 1))) := by
  rw [Real.log_div (mul_pos ha (hb j)).ne' (hb (j + 1)).ne',
    Real.log_mul ha.ne' (hb j).ne']
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hab _hk
  have ha1 : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos ha1
  have hr : ∀ j, 1 < a * b j / b (j + 1) := by
    intro j
    rw [lt_div_iff₀ (hb (j + 1))]
    have := hab j
    have := hb (j + 1)
    linarith
  calc (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1))))
      ≤ ∑ j ∈ Finset.range k, (Real.log (a * b j / b (j + 1)) / Real.log a - 1
          + Real.log (Real.log a)) :=
        Finset.sum_le_sum (fun j _ => term_bound a _ ha1 (hr j))
    _ = (∑ j ∈ Finset.range k, Real.log (a * b j / b (j + 1))) / Real.log a
          - k + k * Real.log (Real.log a) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
        simp
    _ = (k * Real.log a + (Real.log (b 0) - Real.log (b k))) / Real.log a
          - k + k * Real.log (Real.log a) := by
        congr 3
        rw [Finset.sum_congr rfl (fun j _ => log_ratio a b ha0 hb j),
          Finset.sum_add_distrib, Finset.sum_range_sub']
        simp
    _ = (Real.log (b 0 / b k)) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
        rw [Real.log_div (hb 0).ne' (hb k).ne']
        field_simp
        ring

end OMA.P_arxiv_2502_04799

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main :=
  OMA.P_arxiv_2502_04799.solution_main
