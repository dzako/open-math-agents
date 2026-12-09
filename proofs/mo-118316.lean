import OMAStatements.S_mo_118316
import Mathlib

namespace OMA.P_mo_118316

open MeasureTheory Real
open scoped ENNReal FourierTransform RealInnerProductSpace

/-- the frequency of norm one -/
noncomputable def xi : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- the pure character with frequency `xi` -/
noncomputable def chi (v : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  Complex.exp ((↑(2 * π * ⟪v, xi⟫) : ℂ) * Complex.I)

lemma norm_xi : ‖xi‖ = 1 := by simp [xi]

lemma norm_chi (v : EuclideanSpace ℝ (Fin 1)) : ‖chi v‖ = 1 := by
  unfold chi
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_chi : Continuous chi := by
  unfold chi
  fun_prop

lemma pairing (φ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) :
    (∫ x, chi x * (𝓕 (φ : _ → ℂ)) x) = φ xi := by
  have h1 : Integrable (φ : EuclideanSpace ℝ (Fin 1) → ℂ) := φ.integrable
  have h2 : Integrable (𝓕 (φ : EuclideanSpace ℝ (Fin 1) → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 φ).integrable
  have h3 := h1.fourierInv_fourier_eq h2 (v := xi) φ.continuous.continuousAt
  rw [Real.fourierInv_eq'] at h3
  rw [← h3]
  rfl

end OMA.P_mo_118316

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118316.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 1 0 ⊤ 1 one_pos le_top le_rfl
  have hmem : MeasureTheory.MemLp OMA.P_mo_118316.chi ⊤ MeasureTheory.volume :=
    MeasureTheory.memLp_top_of_bound OMA.P_mo_118316.continuous_chi.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => (OMA.P_mo_118316.norm_chi v).le)
  have key := hC OMA.P_mo_118316.chi hmem ?_
  · have hl : MeasureTheory.eLpNorm OMA.P_mo_118316.chi 1 MeasureTheory.volume = ⊤ := by
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
      have : ∀ x, ‖OMA.P_mo_118316.chi x‖ₑ = 1 := fun x => by
        rw [← ofReal_norm_eq_enorm, OMA.P_mo_118316.norm_chi, ENNReal.ofReal_one]
      simp [this]
    have hr : MeasureTheory.eLpNorm OMA.P_mo_118316.chi ⊤ MeasureTheory.volume ≤ 1 := by
      have := MeasureTheory.eLpNorm_le_of_ae_bound (μ := (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1))))
        (p := ⊤) (f := OMA.P_mo_118316.chi) (C := 1)
        (Filter.Eventually.of_forall fun v => (OMA.P_mo_118316.norm_chi v).le)
      simpa using this
    rw [hl] at key
    have hfin : ENNReal.ofReal C * MeasureTheory.eLpNorm OMA.P_mo_118316.chi ⊤ MeasureTheory.volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hr ENNReal.one_lt_top)
    exact absurd key (not_le.mpr hfin)
  · intro φ _ hd
    rw [OMA.P_mo_118316.pairing]
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    refine Set.disjoint_left.mp hd hx ?_
    simp only [Set.mem_setOf_eq, OMA.P_mo_118316.norm_xi]
    norm_num
