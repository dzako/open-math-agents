import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1
open EuclideanGeometry
lemma c1 (c : ℝ) (S : Set ℝ²) (h : ∀ p ∈ S, p 1 = c) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 1 c, EuclideanSpace.single 0 1, fun p hp => ⟨p 0, ?_⟩⟩
  ext i
  fin_cases i
  · simp
  · simp [h p hp]
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1.H2 := by
  intro c S h
  exact c1 c S h
