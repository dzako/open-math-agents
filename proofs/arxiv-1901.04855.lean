import OMAStatements.S_arxiv_1901_04855
import Mathlib

namespace OMA.P_arxiv_1901_04855

theorem bnd (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) (j : ℕ) :
    ∃ B : ℝ, ∀ x, |iteratedDeriv j f x| ≤ B := by
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hc.iteratedFDeriv j)
  exact ⟨C, fun x => by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC x⟩

end OMA.P_arxiv_1901_04855

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ hδ1
  let bm : ContDiffBump (1 / 2 : ℝ) :=
    ⟨max (1 / 2 - δ) (1 / 4), 1 / 2, lt_max_of_lt_right (by norm_num),
      max_lt (by linarith) (by norm_num)⟩
  let bp : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  have dist_eq : ∀ x : ℝ, dist x (1 / 2) = |x - 1 / 2| := fun x => Real.dist_eq x _
  refine ⟨bp, bm, fun n => bp.contDiff, fun n => bm.contDiff, bp.hasCompactSupport,
    bm.hasCompactSupport, OMA.P_arxiv_1901_04855.bnd _ (bp.contDiff (n := ⊤)) bp.hasCompactSupport,
    OMA.P_arxiv_1901_04855.bnd _ (bm.contDiff (n := ⊤)) bm.hasCompactSupport, fun x => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc δ (1 - δ)
    · rw [Set.indicator_of_mem hx]
      refine le_of_eq (bm.one_of_mem_closedBall ?_).symm
      rw [Metric.mem_closedBall, dist_eq, abs_le]
      obtain ⟨h1, h2⟩ := hx
      constructor <;> [linarith [le_max_left (1 / 2 - δ) (1 / 4 : ℝ)];
        linarith [le_max_left (1 / 2 - δ) (1 / 4 : ℝ)]]
    · rw [Set.indicator_of_notMem hx]; exact bm.nonneg
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; exact bm.le_one
    · rw [Set.indicator_of_notMem hx]
      refine le_of_eq (bm.zero_of_le_dist ?_)
      rw [dist_eq]
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      show (1 / 2 : ℝ) ≤ |x - 1 / 2|
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      refine le_of_eq (bp.one_of_mem_closedBall ?_).symm
      rw [Metric.mem_closedBall, dist_eq, abs_le]
      obtain ⟨h1, h2⟩ := hx
      show -(1 / 2 : ℝ) ≤ x - 1 / 2 ∧ x - 1 / 2 ≤ 1 / 2
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hx]; exact bp.nonneg
  · by_cases hx : x ∈ Set.Icc (-δ) (1 + δ)
    · rw [Set.indicator_of_mem hx]; exact bp.le_one
    · rw [Set.indicator_of_notMem hx]
      refine le_of_eq (bp.zero_of_le_dist ?_)
      rw [dist_eq]
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      show (1 / 2 + δ : ℝ) ≤ |x - 1 / 2|
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
