import OMAStatements.S_mo_382731
import Mathlib

namespace OMA.Aux382731
open EuclideanGeometry

lemma angle_formula (P Q R : EuclideanSpace ℝ (Fin 3)) :
    ∠ P Q R = Real.arccos (((P 0 - Q 0) * (R 0 - Q 0) + (P 1 - Q 1) * (R 1 - Q 1)
      + (P 2 - Q 2) * (R 2 - Q 2)) /
      (Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2) *
       Real.sqrt ((R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2 + (R 2 - Q 2) ^ 2))) := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  simp only [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_three, vsub_eq_sub,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring_nf

noncomputable def A : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
noncomputable def B : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
noncomputable def C : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 2]
noncomputable def D : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 2]

lemma ang_BAC : ∠ B A C = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_CAD : ∠ C A D = Real.arccos (4 / 5) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_DAB : ∠ D A B = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_ABC : ∠ A B C = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_CBD : ∠ C B D = Real.arccos (4 / 5) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_DBA : ∠ D B A = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_ACB : ∠ A C B = Real.arccos (4 / 5) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_BCD : ∠ B C D = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_DCA : ∠ D C A = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_ADB : ∠ A D B = Real.arccos (4 / 5) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_BDC : ∠ B D C = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_CDA : ∠ C D A = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_BCA : ∠ B C A = Real.arccos (4 / 5) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma ang_CAB : ∠ C A B = Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹) := by
  rw [angle_formula]
  congr 1
  simp [A, B, C, D] <;> (try norm_num) <;> (try ring_nf)

lemma hBA : B ≠ A := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  simp [A, B] at h0

lemma hsum : Real.arccos (4 / 5) + 2 * Real.arccos ((Real.sqrt 2)⁻¹ * (Real.sqrt 5)⁻¹)
    = Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hBA
  rw [ang_ABC, ang_BCA, ang_CAB] at h
  linarith

lemma ai : AffineIndependent ℝ ![A, B, C, D] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ hw A,
    Finset.weightedVSubOfPoint_apply] at hs
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hs
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hs
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hs
  simp [Fin.sum_univ_four, A, B, C, D] at h0 h1 h2 hw
  intro i
  fin_cases i <;> simp <;> linarith

lemma hdist : dist A B ≠ dist A C := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, A, B, C]
  intro h
  have h2 : (Real.sqrt (1 + 1)) ^ 2 = (Real.sqrt (1 + 2 ^ 2)) ^ 2 := by rw [h]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h2
  norm_num at h2

end OMA.Aux382731

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382731.main) := by
  intro hmain
  have hs := OMA.Aux382731.hsum
  have h := hmain OMA.Aux382731.A OMA.Aux382731.B OMA.Aux382731.C OMA.Aux382731.D
    OMA.Aux382731.ai
    (by rw [OMA.Aux382731.ang_BAC, OMA.Aux382731.ang_CAD, OMA.Aux382731.ang_DAB]; linarith)
    (by rw [OMA.Aux382731.ang_ABC, OMA.Aux382731.ang_CBD, OMA.Aux382731.ang_DBA]; linarith)
    (by rw [OMA.Aux382731.ang_ACB, OMA.Aux382731.ang_BCD, OMA.Aux382731.ang_DCA]; linarith)
    (by rw [OMA.Aux382731.ang_ADB, OMA.Aux382731.ang_BDC, OMA.Aux382731.ang_CDA]; linarith)
  exact OMA.Aux382731.hdist h.1
