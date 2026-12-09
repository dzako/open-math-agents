import OMAStatements.S_mo_503425
import Mathlib

open OMA.S_mo_503425 in
theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  rintro ⟨inc, rS, rL, h1, h2, h3, h4⟩
  have hsmall : ∀ U : SmallCover, (U : Set ℝ) = centers := by
    rintro ⟨U, x, hx, rfl⟩
    show centers ∩ Metric.ball x 1 = centers
    apply Set.inter_eq_left.mpr
    intro y hy
    simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [Metric.mem_ball, Real.dist_eq]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [abs_lt]
  obtain ⟨U0, -⟩ : ∃ U0 : SmallCover, True :=
    ⟨⟨centers ∩ Metric.ball (1 / 4) 1, ⟨1 / 4, by simp [centers], rfl⟩⟩, trivial⟩
  have hfix : rS U0 = U0 := Subtype.ext ((hsmall _).trans (hsmall _).symm)
  have h5 : rL (inc U0) = inc U0 := by rw [← h4, hfix]
  have h6 : (fun x : ℝ => -x) '' (inc U0 : Set ℝ) ⊆ (inc U0 : Set ℝ) := by
    have h := h3 (inc U0)
    rwa [h5] at h
  obtain ⟨x, hx, hV⟩ := (inc U0).property
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have hm : (-1 : ℝ) ∈ (inc U0 : Set ℝ) := by
      rw [hV]
      refine ⟨by simp [augmented], ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      norm_num [abs_lt]
    have h7 : (1 : ℝ) ∈ (inc U0 : Set ℝ) := h6 ⟨-1, hm, by norm_num⟩
    rw [hV] at h7
    have h8 := h7.2
    rw [Metric.mem_ball, Real.dist_eq] at h8
    norm_num [abs_lt] at h8
  · have hm : (1 : ℝ) ∈ (inc U0 : Set ℝ) := by
      rw [hV]
      refine ⟨by simp [augmented], ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      norm_num [abs_lt]
    have h7 : (-1 : ℝ) ∈ (inc U0 : Set ℝ) := h6 ⟨1, hm, by norm_num⟩
    rw [hV] at h7
    have h8 := h7.2
    rw [Metric.mem_ball, Real.dist_eq] at h8
    norm_num [abs_lt] at h8
