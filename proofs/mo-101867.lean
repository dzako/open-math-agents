import OMAStatements.S_mo_101867
import Mathlib

open MeasureTheory
theorem OMAH101867.jen {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (h1 : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, (f x - c) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - c ^ 2 := by
    have : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 + ((-2 * c) * f x + c ^ 2) := by
      funext x; ring
    have hI : Integrable (fun x => -2 * c * f x + c ^ 2) μ := (h1.const_mul _).add (integrable_const _)
    have hJ : Integrable (fun x => -2 * c * f x) μ := h1.const_mul _
    rw [this, integral_add h2 hI, integral_add hJ (integrable_const _), integral_const_mul, integral_const]
    simp [c]; ring
  linarith

theorem OMAH101867.aeconst {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (c : ℝ) (h : f =ᵐ[μ] fun _ => c) :
    (∫ x, f x ∂μ) = c ∧ (∫ x, f x ^ 2 ∂μ) = c ^ 2 := by
  constructor
  · rw [integral_congr_ae h]; simp
  · have h' : (fun x => f x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := h.mono fun x hx => by simp only [hx]
    rw [integral_congr_ae h']; simp

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hi hi2 hnn hex hconst a
  have pos : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnn b)
  constructor
  · intro ha b
    obtain ⟨c, hc⟩ := hconst a ha
    obtain ⟨e1, e2⟩ := OMAH101867.aeconst μ (L a) c hc
    rw [e2]
    have := OMAH101867.jen μ (L b) (hi b) (hi2 b)
    have hab := ha b
    rw [e1] at hab
    have hc0 : 0 ≤ c := e1 ▸ pos a
    nlinarith
  · intro ha b
    obtain ⟨a0, h0⟩ := hex
    obtain ⟨c, hc⟩ := hconst a0 h0
    obtain ⟨e1, e2⟩ := OMAH101867.aeconst μ (L a0) c hc
    have h1 := ha a0
    rw [e2] at h1
    have h2 := OMAH101867.jen μ (L a) (hi a) (hi2 a)
    have h3 := h0 a
    have h4 := h0 b
    rw [e1] at h3 h4
    have hc0 : 0 ≤ c := e1 ▸ pos a0
    have : (∫ x, L a x ∂μ) ≤ c := by nlinarith [pos a]
    linarith
