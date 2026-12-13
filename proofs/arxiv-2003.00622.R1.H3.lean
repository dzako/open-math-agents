import OMAReductions.R_arxiv_2003_00622_R1
import Mathlib
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2003_00622_R1.H3 := by
  classical
  intro a b k _ low up
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [low,up (ε/2) (by positivity)] with n lo hi
  let D := crosscutSize n (a+b) (k-1)
  have dp : 0 < (D : ℝ) := by exact_mod_cast lo.1
  have lower : (1 : ℝ) ≤ (turanNumber n (2*k) a b : ℝ) / D := by
    rw [le_div_iff₀ dp,one_mul]
    exact_mod_cast lo.2
  have upper : (turanNumber n (2*k) a b : ℝ) / D ≤ 1 + ε/2 := by
    rw [div_le_iff₀ dp]
    let F := (((univ : Finset (Fin n)).powersetCard (a+b)).powerset.filter
      (fun H => ¬ containsPath H (2*k) a b))
    change ((F.sup Finset.card : ℕ) : ℝ) ≤ _
    by_cases h : F.Nonempty
    · obtain ⟨H,hH,hh⟩ := F.exists_mem_eq_sup h Finset.card
      rw [hh]
      exact hi H (mem_filter.mp hH).1 (mem_filter.mp hH).2
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      change ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lower)]
  linarith
