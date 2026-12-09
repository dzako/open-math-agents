import OMAStatements.S_mo_135615
import Mathlib

namespace OMA.H135615
open OMA.S_mo_135615 MeasureTheory

lemma int_of {μ : Measure ℝ} (h : P2 μ) : Integrable (fun x : ℝ => x) μ := by
  have := h.1; exact h.2.integrable (by norm_num)

lemma mean_shift (a : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hi : Integrable (fun x : ℝ => x) μ) :
    mean (shift a μ) = mean μ + a := by
  unfold mean shift
  rw [integral_map (f := fun x : ℝ => x) (by fun_prop) (by fun_prop), integral_add hi (integrable_const a)]
  simp

lemma shift_shift (a b : ℝ) (μ : Measure ℝ) : shift a (shift b μ) = shift (b + a) μ := by
  unfold shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp only [Function.comp]; ring

lemma shift_zero (μ : Measure ℝ) : shift 0 μ = μ := by
  simp [shift]

lemma P2_shift (a : ℝ) {μ : Measure ℝ} (h : P2 μ) : P2 (shift a μ) := by
  have := h.1
  refine ⟨Measure.isProbabilityMeasure_map (by fun_prop), ?_⟩
  unfold shift
  rw [memLp_map_measure_iff (g := fun x : ℝ => x) (by fun_prop) (by fun_prop)]
  exact h.2.add (memLp_const a)

theorem X : type_of% @OMA.S_mo_135615.main := by
  refine ⟨fun μ h => ?_, ?_⟩
  · have := h.1
    have hi := int_of h
    refine ⟨P2_shift _ h, fun a => ?_, ?_, ?_⟩
    · rw [mean_shift a hi]; constructor <;> intro <;> linarith
    · have hm : mean (feedback μ) = mean μ + mean μ := mean_shift _ hi
      rw [hm, feedback, shift_shift, show mean μ + -(mean μ + mean μ) / 2 = 0 by ring, shift_zero]
    · have h2 := P2_shift (-(mean μ)/2) h
      have := h2.1
      have hm : mean (shift (-(mean μ)/2) μ) = mean μ + -(mean μ)/2 := mean_shift _ hi
      rw [feedback, hm, shift_shift, show -mean μ / 2 + (mean μ + -mean μ / 2) = 0 by ring, shift_zero]
  · intro Ω _ P _ X V hX hV hXL hVL
    have hXi : Integrable X P := hXL.integrable (by norm_num)
    have hVi : Integrable V P := hVL.integrable (by norm_num)
    have e : (fun t : ℝ => mean (P.map (fun ω => X ω + t * V ω))) = fun t => (∫ ω, X ω ∂P) + t * ∫ ω, V ω ∂P := by
      funext t
      unfold mean
      rw [integral_map (φ := fun ω => X ω + t * V ω) (f := fun x : ℝ => x) (by fun_prop) (by fun_prop),
        integral_add hXi (hVi.const_mul t), integral_const_mul]
    rw [e]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (∫ ω, V ω ∂P)).const_add (∫ ω, X ω ∂P)
end OMA.H135615

theorem OMA.solution : type_of% @OMA.S_mo_135615.main := OMA.H135615.X
