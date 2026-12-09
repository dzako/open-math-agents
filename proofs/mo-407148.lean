import OMAStatements.S_mo_407148
import Mathlib

open Filter OMA.S_mo_407148
open scoped Topology

namespace MO407148Disproof

/-- Exponent modulation `ψ(t) = t - (3/20) sin(10 t) cos(10 t)`. -/
noncomputable def ψ (t : ℝ) : ℝ := t + (-3 / 20) * Real.sin (10 * t) * Real.cos (10 * t)

noncomputable def ψ' (t : ℝ) : ℝ := 1 + (-3 / 2) * Real.cos (20 * t)

noncomputable def ψ'' (t : ℝ) : ℝ := 30 * Real.sin (20 * t)

/-- Smooth periodic stiffness `m₀(t) ∈ [30, 200]` tuned to parametric resonance. -/
noncomputable def m₀ (t : ℝ) : ℝ :=
  100 * (1 - (3 / 5) * Real.sin (20 * t) - (9 / 400) * (Real.cos (20 * t)) ^ 2 +
    (9 / 200) * Real.cos (20 * t)) - 2

/-- Scalar exponentially growing solution `q₀(t)` and velocity `p₀(t) = q₀'(t)`. -/
noncomputable def q₀ (t : ℝ) : ℝ := Real.exp (ψ t) * Real.sin (10 * t)

noncomputable def p₀ (t : ℝ) : ℝ :=
  Real.exp (ψ t) * (ψ' t * Real.sin (10 * t) + 10 * Real.cos (10 * t))

noncomputable def M₀ (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => m₀ t
noncomputable def Q₀ (t : ℝ) : Fin 1 → ℝ := fun _ => q₀ t
noncomputable def P₀ (t : ℝ) : Fin 1 → ℝ := fun _ => p₀ t

lemma contDiff_m₀ : ContDiff ℝ 1 m₀ := by
  unfold m₀
  have hlin : ContDiff ℝ 1 (fun t : ℝ => (20 : ℝ) * t) := contDiff_const.mul contDiff_id
  have hsin : ContDiff ℝ 1 (fun t : ℝ => Real.sin (20 * t)) := Real.contDiff_sin.comp hlin
  have hcos : ContDiff ℝ 1 (fun t : ℝ => Real.cos (20 * t)) := Real.contDiff_cos.comp hlin
  exact (contDiff_const.mul
    (((contDiff_const.sub (contDiff_const.mul hsin)).sub
      (contDiff_const.mul (hcos.pow 2))).add (contDiff_const.mul hcos))).sub contDiff_const

lemma m₀_bounds (t : ℝ) : 30 ≤ m₀ t ∧ m₀ t ≤ 200 := by
  have hs1 : -1 ≤ Real.sin (20 * t) := Real.neg_one_le_sin _
  have hs2 : Real.sin (20 * t) ≤ 1 := Real.sin_le_one _
  have hc1 : -1 ≤ Real.cos (20 * t) := Real.neg_one_le_cos _
  have hc2 : Real.cos (20 * t) ≤ 1 := Real.cos_le_one _
  have hc2_lb : 0 ≤ (Real.cos (20 * t)) ^ 2 := sq_nonneg _
  have hc2_ub : (Real.cos (20 * t)) ^ 2 ≤ 1 := by nlinarith
  unfold m₀
  constructor <;> linarith

lemma uniformlyPosDef_M₀ : UniformlyPosDef 30 200 M₀ := by
  refine ⟨by norm_num, by norm_num, fun t _ => ⟨?_, fun v => ?_⟩⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · simp only [quadForm, M₀, Fin.sum_univ_one]
    have hbd := m₀_bounds t
    have hv : 0 ≤ (v 0) ^ 2 := sq_nonneg _
    have hq : v 0 * m₀ t * v 0 = m₀ t * (v 0) ^ 2 := by ring
    rw [hq]
    constructor <;> nlinarith

lemma hasDerivAt_ψ (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
  have h10 : HasDerivAt (fun s : ℝ => 10 * s) 10 t := by
    simpa using (hasDerivAt_id' t).const_mul (10 : ℝ)
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (10 * s)) (Real.cos (10 * t) * 10) t :=
    (Real.hasDerivAt_sin (10 * t)).comp t h10
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (10 * s)) (-Real.sin (10 * t) * 10) t :=
    (Real.hasDerivAt_cos (10 * t)).comp t h10
  have hprod : HasDerivAt (fun s : ℝ => (-3 / 20 : ℝ) * Real.sin (10 * s) * Real.cos (10 * s))
      (((-3 / 20 : ℝ) * (Real.cos (10 * t) * 10)) * Real.cos (10 * t) +
        ((-3 / 20 : ℝ) * Real.sin (10 * t)) * (-Real.sin (10 * t) * 10)) t :=
    (hsin.const_mul (-3 / 20 : ℝ)).fun_mul hcos
  have h := (hasDerivAt_id' t).fun_add hprod
  refine h.congr_deriv ?_
  have hcos2 : Real.cos (20 * t) = (Real.cos (10 * t)) ^ 2 - (Real.sin (10 * t)) ^ 2 := by
    rw [show (20 : ℝ) * t = 2 * (10 * t) by ring, Real.cos_two_mul']
  unfold ψ'
  rw [hcos2]
  ring

lemma hasDerivAt_ψ' (t : ℝ) : HasDerivAt ψ' (ψ'' t) t := by
  have h20 : HasDerivAt (fun s : ℝ => 20 * s) 20 t := by
    simpa using (hasDerivAt_id' t).const_mul (20 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (20 * s)) (-Real.sin (20 * t) * 20) t :=
    (Real.hasDerivAt_cos (20 * t)).comp t h20
  have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hcos.const_mul (-3 / 2 : ℝ))
  refine h.congr_deriv ?_
  unfold ψ''; ring

lemma hasDerivAt_q₀ (t : ℝ) : HasDerivAt q₀ (p₀ t) t := by
  have h10 : HasDerivAt (fun s : ℝ => 10 * s) 10 t := by
    simpa using (hasDerivAt_id' t).const_mul (10 : ℝ)
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (10 * s)) (Real.cos (10 * t) * 10) t :=
    (Real.hasDerivAt_sin (10 * t)).comp t h10
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (ψ s)) (Real.exp (ψ t) * ψ' t) t :=
    (Real.hasDerivAt_exp (ψ t)).comp t (hasDerivAt_ψ t)
  have h := hexp.fun_mul hsin
  refine h.congr_deriv ?_
  unfold p₀; ring

lemma hasDerivAt_p₀ (t : ℝ) : HasDerivAt p₀ (-m₀ t * q₀ t - p₀ t) t := by
  have h10 : HasDerivAt (fun s : ℝ => 10 * s) 10 t := by
    simpa using (hasDerivAt_id' t).const_mul (10 : ℝ)
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (10 * s)) (Real.cos (10 * t) * 10) t :=
    (Real.hasDerivAt_sin (10 * t)).comp t h10
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (10 * s)) (-Real.sin (10 * t) * 10) t :=
    (Real.hasDerivAt_cos (10 * t)).comp t h10
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (ψ s)) (Real.exp (ψ t) * ψ' t) t :=
    (Real.hasDerivAt_exp (ψ t)).comp t (hasDerivAt_ψ t)
  have hfac : HasDerivAt (fun s : ℝ => ψ' s * Real.sin (10 * s) + 10 * Real.cos (10 * s))
      ((ψ'' t * Real.sin (10 * t) + ψ' t * (Real.cos (10 * t) * 10)) +
        10 * (-Real.sin (10 * t) * 10)) t :=
    ((hasDerivAt_ψ' t).fun_mul hsin).fun_add (hcos.const_mul (10 : ℝ))
  have h := hexp.fun_mul hfac
  refine h.congr_deriv ?_
  have hsin2 : Real.sin (20 * t) = 2 * Real.sin (10 * t) * Real.cos (10 * t) := by
    rw [show (20 : ℝ) * t = 2 * (10 * t) by ring, Real.sin_two_mul]
  have hcos2 : 1 - Real.cos (20 * t) = 2 * (Real.sin (10 * t)) ^ 2 := by
    have h1 := Real.cos_two_mul' (10 * t)
    have h2 := Real.sin_sq_add_cos_sq (10 * t)
    rw [show (20 : ℝ) * t = 2 * (10 * t) by ring, h1]
    linarith
  have hkey : (20 * ψ' t + 10) * Real.cos (10 * t) = 30 * Real.sin (10 * t) * Real.sin (20 * t) := by
    unfold ψ'
    calc (20 * (1 + (-3 / 2) * Real.cos (20 * t)) + 10) * Real.cos (10 * t)
        = 30 * (1 - Real.cos (20 * t)) * Real.cos (10 * t) := by ring
      _ = 30 * (2 * (Real.sin (10 * t)) ^ 2) * Real.cos (10 * t) := by rw [hcos2]
      _ = 30 * Real.sin (10 * t) * (2 * Real.sin (10 * t) * Real.cos (10 * t)) := by ring
      _ = 30 * Real.sin (10 * t) * Real.sin (20 * t) := by rw [← hsin2]
  unfold q₀ p₀
  have hstep :
      Real.exp (ψ t) * ψ' t * (ψ' t * Real.sin (10 * t) + 10 * Real.cos (10 * t)) +
        Real.exp (ψ t) * (ψ'' t * Real.sin (10 * t) + ψ' t * (Real.cos (10 * t) * 10) +
          10 * (-Real.sin (10 * t) * 10)) -
      (-m₀ t * (Real.exp (ψ t) * Real.sin (10 * t)) -
        Real.exp (ψ t) * (ψ' t * Real.sin (10 * t) + 10 * Real.cos (10 * t))) =
      Real.exp (ψ t) *
        ((ψ'' t + (ψ' t) ^ 2 - 100 + ψ' t + m₀ t) * Real.sin (10 * t) +
          (20 * ψ' t + 10) * Real.cos (10 * t)) := by ring
  apply sub_eq_zero.mp
  rw [hstep, hkey]
  unfold ψ' ψ'' m₀
  ring

lemma isLTVSolution_Q₀_P₀ : IsLTVSolution 1 M₀ Q₀ P₀ := by
  intro t _ i
  fin_cases i
  refine ⟨hasDerivAt_q₀ t, ?_⟩
  simp only [Fin.sum_univ_one, M₀, Q₀, P₀]
  have h := hasDerivAt_p₀ t
  exact h.congr_deriv (by ring)

lemma not_tendsto_Q₀ : ¬ Tendsto Q₀ atTop (𝓝 0) := by
  intro htend
  have h0 : Tendsto q₀ atTop (𝓝 0) := by
    have := (continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp htend
    simpa [Function.comp_def, Q₀] using this
  let seq : ℕ → ℝ := fun k => ((4 * k + 1 : ℕ) : ℝ) * Real.pi / 20
  have hseq_top : Tendsto seq atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (4 : ℝ) * (k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => ((4 : ℝ) * (k : ℝ) + 1) * (Real.pi / 20)) atTop atTop :=
      h1.atTop_mul_const (by positivity)
    refine h2.congr fun k => ?_
    simp only [seq]; push_cast; ring
  have hsub : Tendsto (fun k => q₀ (seq k)) atTop (𝓝 0) := h0.comp hseq_top
  have hge1 : ∀ k : ℕ, 1 ≤ q₀ (seq k) := by
    intro k
    have harg : 10 * seq k = (k : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
      simp only [seq]; push_cast; ring
    have hsin : Real.sin (10 * seq k) = 1 := by
      rw [harg, add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hcos : Real.cos (10 * seq k) = 0 := by
      rw [harg, add_comm, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hψ : ψ (seq k) = seq k := by unfold ψ; rw [hsin, hcos]; ring
    have hnn : 0 ≤ seq k := by simp only [seq]; positivity
    unfold q₀
    rw [hψ, hsin, mul_one]
    exact Real.one_le_exp hnn
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hsub hge1
  norm_num at hle0

end MO407148Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407148.main) := by
  intro hmain
  have h := hmain 1 (by norm_num) 1 30 200 (by norm_num)
    MO407148Disproof.M₀
    (fun i j => by fin_cases i; fin_cases j; exact MO407148Disproof.contDiff_m₀)
    MO407148Disproof.uniformlyPosDef_M₀
    MO407148Disproof.Q₀ MO407148Disproof.P₀
    MO407148Disproof.isLTVSolution_Q₀_P₀
  exact MO407148Disproof.not_tendsto_Q₀ h.1
