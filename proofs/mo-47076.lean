import OMAStatements.S_mo_47076
import Mathlib

open scoped Matrix.Norms.L2Operator

namespace L47076
open Matrix Complex

noncomputable def ma : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 2 * I, 0; -2 * I, 0, I; 0, -I, 0]
noncomputable def mb : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 2 * I, 0; -2 * I, 0, -1 - I; 0, -1 + I, 0]
noncomputable def E0 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((58/13 : ℝ) : ℂ), 0, ⟨-15/26, -59/26⟩; 0, ((469/52 : ℝ) : ℂ), 0;
     ⟨-15/26, 59/26⟩, 0, ((297/52 : ℝ) : ℂ)]

lemma sa : IsSelfAdjoint ma := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ma]

lemma sb : IsSelfAdjoint mb := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mb] <;> ring

lemma cosh_log2 : Real.cosh (Real.log 2) = 5/4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

lemma sinh_log2 : Real.sinh (Real.log 2) = 3/4 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

lemma expr_E0 : OMA.S_mo_47076.expression ma mb (Real.log 2) ⟨-12/13, -5/13⟩ = E0 := by
  rw [OMA.S_mo_47076.expression, cosh_log2, sinh_log2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ma, mb, E0, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num


lemma entry_le (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : ‖M i i‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single i 1)
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp

lemma norm_le_of (M : Matrix (Fin 3) (Fin 3) ℂ) (l : ℝ) (hl : 0 ≤ l)
    (h : ∀ x : Fin 3 → ℂ, ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ l ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖M‖ ≤ l := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hl (fun x => ?_)
  have h1 := h (WithLp.ofLp x)
  have h2 : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M x‖ ^ 2 ≤ (l * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simpa using h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h2

lemma E0_bound : ‖E0‖ ≤ 14641/1600 := by
  apply norm_le_of _ _ (by norm_num)
  intro x
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, E0, Complex.sq_norm, Complex.normSq_apply]
  simp [Matrix.cons_val', Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg ((x 0).re - (x 2).re), sq_nonneg ((x 0).re + (x 2).re),
    sq_nonneg ((x 0).im - (x 2).im), sq_nonneg ((x 0).im + (x 2).im),
    sq_nonneg ((x 0).re - (x 2).im), sq_nonneg ((x 0).re + (x 2).im),
    sq_nonneg ((x 0).im - (x 2).re), sq_nonneg ((x 0).im + (x 2).re),
    sq_nonneg (x 1).re, sq_nonneg (x 1).im]


lemma E11 (t : ℝ) (w : ℂ) : (OMA.S_mo_47076.expression ma mb t w) 1 1 =
    (Real.cosh t : ℂ) * 11 + (Real.sinh t : ℂ) * (w * (3 - I) + star w * (3 + I)) := by
  simp [OMA.S_mo_47076.expression, ma, mb, Matrix.mul_apply, Fin.sum_univ_three]
  ring_nf; simp [Complex.I_sq]; ring

lemma scale {A : Type} [NonUnitalCStarAlgebra A] (c : ℂ) (a b : A) (t : ℝ) (w : ℂ) :
    OMA.S_mo_47076.expression (c • a) (c • b) t w
      = (c ^ 2) • OMA.S_mo_47076.expression a b t w := by
  simp only [OMA.S_mo_47076.expression, smul_mul_smul_comm, smul_add, smul_smul]
  congr 1 <;> [ring_nf; (congr 1 <;> [ring_nf; ring_nf])]

lemma real_bound (t : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    14641 / 1600 < |11 * Real.cosh t + σ * 6 * Real.sinh t| := by
  have h1 := Real.cosh_sq t
  have h2 := Real.cosh_pos t
  have h3 : |Real.sinh t| < Real.cosh t := by
    rw [abs_lt]; constructor <;> nlinarith [Real.sinh_lt_cosh t, Real.cosh_pos t, sq_nonneg (Real.sinh t)]
  have hpos : 0 < 11 * Real.cosh t + σ * 6 * Real.sinh t := by
    rcases hσ with rfl | rfl <;> rw [abs_lt] at h3 <;> nlinarith
  rw [abs_of_pos hpos]
  have hsq : 85 ≤ (11 * Real.cosh t + σ * 6 * Real.sinh t) ^ 2 := by
    have hs2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    nlinarith [sq_nonneg (6 * Real.cosh t + σ * 11 * Real.sinh t)]
  nlinarith


lemma lower (t : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    14641 / 1600 < ‖OMA.S_mo_47076.expression ma mb t (σ : ℂ)‖ := by
  refine lt_of_lt_of_le (real_bound t σ hσ) (le_trans (le_of_eq ?_) (entry_le _ 1))
  rw [E11]
  have : (Real.cosh t : ℂ) * 11 + (Real.sinh t : ℂ) * ((σ:ℂ) * (3 - I) + star (σ:ℂ) * (3 + I))
      = ((11 * Real.cosh t + σ * 6 * Real.sinh t : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs]

end L47076

open L47076 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47076.main) := by
  intro h
  have hw0 : ‖(⟨-12/13, -5/13⟩ : ℂ)‖ = 1 := by
    have h2 : ‖(⟨-12/13, -5/13⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have h3 := norm_nonneg (⟨-12/13, -5/13⟩ : ℂ)
    nlinarith
  have hc : ‖((40/121 : ℝ) : ℂ) ^ 2‖ = 1600/14641 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hsc : IsSelfAdjoint ((40/121 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  have ha : IsSelfAdjoint (((40/121 : ℝ) : ℂ) • ma) := IsSelfAdjoint.smul hsc sa
  have hb : IsSelfAdjoint (((40/121 : ℝ) : ℂ) • mb) := IsSelfAdjoint.smul hsc sb
  obtain ⟨t, w, hw, hle⟩ := h (Matrix (Fin 3) (Fin 3) ℂ) _ _ ha hb
    ⟨Real.log 2, ⟨-12/13, -5/13⟩, hw0, by
      rw [scale, norm_smul, hc, expr_E0]
      have := E0_bound
      nlinarith⟩
  rw [scale, norm_smul, hc] at hle
  rcases hw with rfl | rfl
  · have := lower t 1 (Or.inl rfl)
    push_cast at this
    nlinarith
  · have := lower t (-1) (Or.inr rfl)
    push_cast at this
    nlinarith
