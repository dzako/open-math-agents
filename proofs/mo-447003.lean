import OMAStatements.S_mo_447003
import Mathlib

open Matrix in
theorem Ysym {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (x y : Fin d → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have hT : M.transpose = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

open Matrix in
theorem Ypos {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosDef) (x : Fin d → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (M *ᵥ x) := by
  have := hM.dotProduct_mulVec_pos hx
  simpa using this

open Matrix in
theorem Yprop {d : ℕ} (hd : 0 < d) (A G : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hG : G.PosDef)
    (h : ∀ x y : Fin d → ℝ, x ⬝ᵥ (A *ᵥ y) = 0 ↔ x ⬝ᵥ (G *ᵥ y) = 0) :
    ∃ l : ℝ, 0 < l ∧ G = l • A := by
  set a : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y => x ⬝ᵥ (A *ᵥ y) with ha
  set g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y => x ⬝ᵥ (G *ᵥ y) with hg
  have s1 : ∀ x y, a x x * g x y = a x y * g x x := by
    intro x y
    have hz : a x (a x x • y - a x y • x) = 0 := by
      simp only [ha, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      ring
    have := (h _ _).1 hz
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at this
    simp only [ha, hg]
    linarith
  set μ : (Fin d → ℝ) → ℝ := fun x => g x x / a x x with hμ
  have s2 : ∀ x, x ≠ 0 → ∀ y, g x y = μ x * a x y := by
    intro x hx y
    have hp : 0 < a x x := Ypos A hA x hx
    have := s1 x y
    simp only [hμ]
    rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
    linear_combination this
  have asym : ∀ x y, a x y = a y x := fun x y => Ysym A hA.isHermitian x y
  have gsym : ∀ x y, g x y = g y x := fun x y => Ysym G hG.isHermitian x y
  have s3 : ∀ x y, x ≠ 0 → y ≠ 0 → a x y ≠ 0 → μ x = μ y := by
    intro x y hx hy hxy
    have e1 := s2 x hx y
    have e2 := s2 y hy x
    rw [gsym, e2, asym] at e1
    exact (mul_right_cancel₀ hxy e1).symm
  have s4 : ∀ x y, x ≠ 0 → y ≠ 0 → μ x = μ y := by
    intro x y hx hy
    by_cases hxy : a x y = 0
    · have hax : a x (x + y) = a x x := by
        simp only [ha, Matrix.mulVec_add, dotProduct_add] at hxy ⊢; rw [hxy, add_zero]
      have hay : a y (x + y) = a y y := by
        have : a y x = 0 := by rw [← asym]; exact hxy
        simp only [ha, Matrix.mulVec_add, dotProduct_add] at this ⊢; rw [this, zero_add]
      have hpx := Ypos A hA x hx
      have hpy := Ypos A hA y hy
      have hw : x + y ≠ 0 := by
        intro hw; rw [hw] at hax; simp [ha] at hax; linarith
      have e1 := s3 x (x + y) hx hw (by rw [hax]; exact hpx.ne')
      have e2 := s3 y (x + y) hy hw (by rw [hay]; exact hpy.ne')
      rw [e1, e2]
    · exact s3 x y hx hy hxy
  let e : Fin d → ℝ := fun _ => 1
  have he : e ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hd⟩; simp [e] at this
  refine ⟨μ e, div_pos (Ypos G hG e he) (Ypos A hA e he), ?_⟩
  have key : ∀ x y, g x y = μ e * a x y := by
    intro x y
    by_cases hx : x = 0
    · simp [ha, hg, hx]
    · rw [s2 x hx y, s4 x e hx he]
  apply Matrix.toBilin'.injective
  apply LinearMap.ext₂
  intro x y
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  exact key x y

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_447003.main := by
  intro d hd orth ⟨A, hA, hAo⟩ v hv
  have hdet := hA.det_pos
  have hq : 0 < v ^ 2 / A.det := by positivity
  set c : ℝ := (v ^ 2 / A.det) ^ ((1:ℝ) / d) with hcdef
  have hcpos : 0 < c := Real.rpow_pos_of_pos hq _
  have hc : c ^ d = v ^ 2 / A.det := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have : (1:ℝ) / d * d = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨c • A, ⟨hA.smul hcpos, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, hc]; field_simp
  · intro x y
    rw [hAo, Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left hcpos.ne'⟩
  · rintro G ⟨hG, hGd, hGo⟩
    obtain ⟨l, hl, rfl⟩ := Yprop hd A G hA hG (fun x y => by
      have := (hAo x y).symm.trans (hGo x y)
      rwa [Matrix.toBilin'_apply', Matrix.toBilin'_apply'] at this)
    rw [Matrix.det_smul, Fintype.card_fin] at hGd
    have : l ^ d = c ^ d := by
      rw [hc]; field_simp; linarith
    rw [(pow_left_inj₀ hl.le hcpos.le hd.ne').1 this]
