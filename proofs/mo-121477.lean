import OMAStatements.S_mo_121477
import Mathlib

open Matrix MeasureTheory

theorem el_key (A H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((Aᵀ * H * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem el_scale (A H : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) (x : Fin 2 → ℝ) :
    (A *ᵥ (k • x)) ⬝ᵥ (H *ᵥ (A *ᵥ (k • x))) = k * k * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))) := by
  rw [mulVec_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]; ring

theorem el_dot (x : Fin 2 → ℝ) : x ⬝ᵥ x = x 0 * x 0 + x 1 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem el_part1 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.mulVec '' OMA.S_mo_121477.ellipse 1 ⊆ OMA.S_mo_121477.ellipse H) ↔
      (1 - Aᵀ * H * A).PosSemidef := by
  have hq : ∀ x : Fin 2 → ℝ, star x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) =
      x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
    intro x
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, el_key]
  have hmem1 : ∀ x : Fin 2 → ℝ, x ∈ OMA.S_mo_121477.ellipse 1 ↔ x ⬝ᵥ x ≤ 1 := by
    intro x; simp [OMA.S_mo_121477.ellipse]
  constructor
  · intro hsub
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have hT : Aᵀ = Aᴴ := (conjTranspose_eq_transpose_of_trivial A).symm
      rw [hT]
      exact isHermitian_one.sub (isHermitian_conjTranspose_mul_mul A hH.1)
    · intro x
      rw [hq]
      have hnn : 0 ≤ x ⬝ᵥ x := by rw [el_dot]; nlinarith
      rcases hnn.lt_or_eq with hpos | hzero
      · set r := Real.sqrt (x ⬝ᵥ x) with hr
        have hr0 : 0 < r := Real.sqrt_pos.2 hpos
        have hrr : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hnn
        have hy : r⁻¹ • x ∈ OMA.S_mo_121477.ellipse 1 := by
          rw [hmem1, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            ← hrr]
          field_simp
          rfl
        have := hsub ⟨_, hy, rfl⟩
        simp only [OMA.S_mo_121477.ellipse, Set.mem_setOf_eq] at this
        rw [el_scale] at this
        have h2 : r⁻¹ * r⁻¹ * ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))) * (r * r) =
            (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by field_simp
        have h3 := mul_le_mul_of_nonneg_right this (mul_self_nonneg r)
        rw [h2, one_mul, hrr] at h3
        linarith
      · have hx : x = 0 := by
          have := hzero.symm
          rw [el_dot] at this
          ext i; fin_cases i <;> simp <;> nlinarith
        subst hx; simp
  · intro hM
    rintro _ ⟨x, hx, rfl⟩
    rw [hmem1] at hx
    have := hM.dotProduct_mulVec_nonneg x
    rw [hq] at this
    simp only [OMA.S_mo_121477.ellipse, Set.mem_setOf_eq]
    linarith

theorem el_part2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    volume (OMA.S_mo_121477.ellipse H) =
      ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (OMA.S_mo_121477.ellipse 1) := by
  set a := H 0 0 with ha_def
  set b := H 0 1 with hb_def
  set c := H 1 1 with hc_def
  have hsym : H 1 0 = b := by
    have := congrFun (congrFun hH.1 0) 1
    simpa [conjTranspose_apply] using this
  have hquad : ∀ x : Fin 2 → ℝ, x ⬝ᵥ (H *ᵥ x) = a * x 0 * x 0 + 2 * b * x 0 * x 1 + c * x 1 * x 1 := by
    intro x
    simp [dotProduct, mulVec, Fin.sum_univ_two, hsym, ← ha_def, ← hb_def, ← hc_def]
    ring
  have ha : 0 < a := by
    have := hH.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
    rw [star_trivial, hquad] at this
    simpa using this
  have hD : 0 < a * c - b * b := by
    have := hH.dotProduct_mulVec_pos (x := ![b, -a])
      (by intro h; have := congrFun h 1; simp at this; linarith)
    rw [star_trivial, hquad] at this
    simp at this
    nlinarith
  have hdet : H.det = a * c - b * b := by
    rw [det_fin_two, hsym]
  set sa := Real.sqrt a with hsa
  have hsa0 : 0 < sa := Real.sqrt_pos.2 ha
  have hsa2 : sa * sa = a := Real.mul_self_sqrt ha.le
  set sd := Real.sqrt ((a * c - b * b) / a) with hsd
  have hsd2 : sd * sd = (a * c - b * b) / a := Real.mul_self_sqrt (div_pos hD ha).le
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![sa, b / sa; 0, sd] with hB
  have hBq : ∀ x : Fin 2 → ℝ, x ⬝ᵥ (H *ᵥ x) = (B *ᵥ x) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (B *ᵥ x)) := by
    intro x
    rw [hquad, one_mulVec, el_dot]
    have h0 : (B *ᵥ x) 0 = sa * x 0 + b / sa * x 1 := by
      simp [hB, mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (B *ᵥ x) 1 = sd * x 1 := by
      simp [hB, mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    have e1 : sa * (b / sa) = b := by field_simp
    have e2 : (b / sa) * (b / sa) + sd * sd = c := by
      rw [hsd2, div_mul_div_comm, hsa2]; field_simp; ring
    first
    | linear_combination (-(x 0 * x 0)) * hsa2 + (-(2 * x 0 * x 1)) * e1 + (-(x 1 * x 1)) * e2
    | linear_combination (x 0 * x 0) * hsa2 + (2 * x 0 * x 1) * e1 + (x 1 * x 1) * e2
  have hset : OMA.S_mo_121477.ellipse H = (Matrix.toLin' B) ⁻¹' OMA.S_mo_121477.ellipse 1 := by
    ext x
    simp only [OMA.S_mo_121477.ellipse, Set.mem_setOf_eq, Set.mem_preimage, Matrix.toLin'_apply]
    rw [hBq]
  have hdetB : LinearMap.det (Matrix.toLin' B) = Real.sqrt (a * c - b * b) := by
    rw [LinearMap.det_toLin', hB, det_fin_two_of, mul_zero, sub_zero, hsa, hsd,
      ← Real.sqrt_mul ha.le]
    congr 1
    field_simp
  rw [hset, MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [hdetB]; exact
    (Real.sqrt_pos.2 hD).ne'), hdetB, hdet, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hD))]

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  exact ⟨fun A => el_part1 H hH A, el_part2 H hH⟩
