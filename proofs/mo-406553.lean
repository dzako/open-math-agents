import OMAStatements.S_mo_406553
import Mathlib

namespace OMA.S_mo_406553.Aux

open Matrix

noncomputable def dg (x : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp x, 0; 0, Complex.exp (-x)], by
    simp [Matrix.det_fin_two_of, ← Complex.exp_add]⟩

noncomputable def ga (p : ℂ × ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  dg (p.1 * (starRingEnd ℂ) p.2 * ((1 / 2 : ℝ) : ℂ))

noncomputable def gb (p : ℂ × ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  dg ((starRingEnd ℂ) p.1 * p.2 * ((1 / 2 : ℝ) : ℂ))

lemma dg_mul_inv (x y : ℂ) :
    ((dg x * (dg y)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp (x - y), 0; 0, Complex.exp (y - x)] := by
  have h1 : Complex.exp x * Complex.exp (-y) = Complex.exp (x - y) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : Complex.exp (-x) * Complex.exp y = Complex.exp (y - x) := by
    rw [← Complex.exp_add]; ring_nf
  have hx : ((dg x : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp x, 0; 0, Complex.exp (-x)] := rfl
  have hy : ((dg y : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp y, 0; 0, Complex.exp (-y)] := rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hx, hy]
  rw [Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
lemma dg_mem (x y : ℂ) (hx : (starRingEnd ℂ) (x - y) = -(x - y)) :
    ((dg x * (dg y)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [dg_mul_inv, Matrix.mem_specialUnitaryGroup_iff]
  have hc : (starRingEnd ℂ) (y - x) = -(y - x) := by
    have : y - x = -(x - y) := by ring
    rw [this, map_neg, hx]
  have e1 : Complex.exp (x - y) * Complex.exp (y - x) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ← Complex.exp_conj, hx, hc,
        Complex.exp_neg, e1]
    · rw [← Complex.exp_add]; simp
  · simp [Matrix.det_fin_two_of, e1]

lemma colnorm (H : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : ℂ)
    (hu : ((H * (dg x)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (starRingEnd ℂ) ((H : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * (H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (starRingEnd ℂ) ((H : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (starRingEnd ℂ) (Complex.exp x) * Complex.exp x := by
  have hU := Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 hu).1
  have hH : (H : Matrix (Fin 2) (Fin 2) ℂ) =
      ((H * (dg x)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((dg x : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
  set U := ((H * (dg x)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  set G := ((dg x : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have h2 : star (H : Matrix (Fin 2) (Fin 2) ℂ) * (H : Matrix (Fin 2) (Fin 2) ℂ) =
      star G * G := by
    rw [hH, Matrix.star_mul]
    calc star G * star U * (U * G) = star G * (star U * U) * G := by
          simp only [Matrix.mul_assoc]
      _ = star G * G := by rw [hU, Matrix.mul_one]
  have h3 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, G, dg] at h3
  simpa [mul_comm] using h3

end OMA.S_mo_406553.Aux

open OMA.S_mo_406553.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_406553.main := by
  refine ⟨ga, ga, gb, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; simp
  · intro p
    apply dg_mem
    simp [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  · intro w i j
    fin_cases i <;> fin_cases j <;> simp [ga, dg] <;> fun_prop
  · intro z i j
    fin_cases i <;> fin_cases j <;> simp [gb, dg] <;> fun_prop
  · rintro ⟨h, hd, hu⟩
    have hf : ∀ i j : Fin 2, Differentiable ℂ
        (fun z : ℂ => (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
      intro i j
      exact (hd i j).comp (by fun_prop)
    have hid : ∀ z : ℂ,
        (starRingEnd ℂ) ((h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
          (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
        (starRingEnd ℂ) ((h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
          (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        = ((Real.exp (-Complex.normSq z) : ℝ) : ℂ) := by
      intro z
      have := colnorm (h (z, -z)) (z * (starRingEnd ℂ) (-z) * ((1 / 2 : ℝ) : ℂ)) (hu (z, -z))
      rw [this, ← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      simp [Complex.ext_iff, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      constructor <;> ring
    have hb : ∀ z : ℂ, ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≤ 1 ∧
        ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ≤ 1 := by
      intro z
      have h1 := hid z
      simp only [Complex.conj_mul'] at h1
      have h2 : (‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 +
          ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 : ℝ) =
          Real.exp (-Complex.normSq z) := by
        exact_mod_cast h1
      have h3 : Real.exp (-Complex.normSq z) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := Complex.normSq_nonneg z; linarith
      have a0 := sq_nonneg ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖
      have a1 := sq_nonneg ‖(h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖
      constructor <;> nlinarith [norm_nonneg ((h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        norm_nonneg ((h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)]
    have c0 : ∀ z, (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      intro z
      apply Differentiable.apply_eq_apply_of_bounded (hf 0 0)
      · refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨1, ?_⟩
        rintro _ ⟨y, rfl⟩
        simpa using (hb y).1
    have c1 : ∀ z, (h (z, -z) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
      intro z
      apply Differentiable.apply_eq_apply_of_bounded (hf 1 0)
      · refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨1, ?_⟩
        rintro _ ⟨y, rfl⟩
        simpa using (hb y).2
    have e0 := hid 0
    have e1 := hid 1
    rw [c0 1, c1 1] at e1
    rw [c0 0, c1 0] at e0
    rw [e0] at e1
    have h := Complex.ofReal_injective e1
    rw [Real.exp_eq_exp] at h
    norm_num [Complex.normSq_apply] at h
