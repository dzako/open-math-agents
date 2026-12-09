import OMAStatements.S_mo_460068
import Mathlib

open MeasureTheory

namespace MO460068Aux

theorem translate (K : ℝ)
    (hK : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 / ‖x‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ψ (x + y)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have h2 : HasCompactSupport (fun x => ψ (x + y)) :=
    hψc.comp_homeomorph (Homeomorph.addRight y)
  have key := hK _ h1 h2
  have e1 : ∫ x, ψ (x + y) ^ 2 / ‖x‖ ^ 2 = ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
    have := integral_add_right_eq_self (μ := volume) (fun x => ψ x ^ 2 / ‖x - y‖ ^ 2) y
    simpa using this
  have e2 : ∫ x, ‖fderiv ℝ (fun x => ψ (x + y)) x‖ ^ 2 = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    simp_rw [fderiv_comp_add_right]
    exact integral_add_right_eq_self (μ := volume) (fun x => ‖fderiv ℝ ψ x‖ ^ 2) y
  rw [e1, e2] at key
  exact key

end MO460068Aux

theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K hK ψ φ hψ hψc hφ hφc
  set B := ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 with hB
  have hA : ∀ y, ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ K * B :=
    fun y => MO460068Aux.translate K hK ψ hψ hψc y
  have hA0 : ∀ y, 0 ≤ ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 :=
    fun y => integral_nonneg fun x => by positivity
  have hF : ∀ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 =
      φ y ^ 2 * ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
    intro y
    rw [← integral_const_mul]
    congr 1; funext x; ring
  have hG : ∀ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 = B * φ y ^ 2 :=
    fun y => integral_mul_const _ _
  simp_rw [hF, hG]
  rw [← integral_const_mul]
  have hint : Integrable (fun y => K * (B * φ y ^ 2)) := by
    have hc := hφ.continuous
    have : Continuous (fun y => K * (B * φ y ^ 2)) := by fun_prop
    refine this.integrable_of_hasCompactSupport (hφc.mono ?_)
    intro y hy
    simp only [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    rw [h0]
    ring
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hA0 y)
  · exact hint
  · refine Filter.Eventually.of_forall fun y => ?_
    have := mul_le_mul_of_nonneg_left (hA y) (sq_nonneg (φ y))
    calc φ y ^ 2 * ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ φ y ^ 2 * (K * B) := this
      _ = K * (B * φ y ^ 2) := by ring
