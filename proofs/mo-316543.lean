import OMAStatements.S_mo_316543
import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal
open OMA.S_mo_316543

-- With `ContDiff ℝ ⊤` (analytic), a compactly supported test function on ℝⁿ (n > 0) is zero.
theorem omaAnalyticCompactZero {n : ℕ} (hn : 0 < n) (φ : Space n → ℝ)
    (hφ : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  have hA : AnalyticOnNhd ℝ φ univ := by
    unfold AnalyticOnNhd
    intro x _
    first
    | exact (contDiffAt_omega_iff.mp hφ.contDiffAt)
    | exact hφ.contDiffAt.analyticAt
    | exact (contDiff_omega_iff.mp hφ) x (mem_univ x)
    | exact hφ.analyticAt x
  have hcpt : IsCompact (tsupport φ) := hc.isCompact
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : Space n)
  have hzn : R < ‖(Pi.single (⟨0, hn⟩ : Fin n) (|R| + 1) : Space n)‖ := by
    have h1 := norm_le_pi_norm (Pi.single (⟨0, hn⟩ : Fin n) (|R| + 1) : Space n) (⟨0, hn⟩ : Fin n)
    rw [Pi.single_eq_same, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ |R| + 1)] at h1
    have := le_abs_self R
    linarith
  have hz_not : (Pi.single (⟨0, hn⟩ : Fin n) (|R| + 1) : Space n) ∉ tsupport φ := by
    intro hmem
    have h2 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    linarith
  have hev : φ =ᶠ[nhds (Pi.single (⟨0, hn⟩ : Fin n) (|R| + 1) : Space n)] (0 : Space n → ℝ) := by
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hopen.mem_nhds hz_not] with y hy
    by_contra h
    have h' : φ y ≠ 0 := h
    exact absurd (subset_tsupport φ (Function.mem_support.mpr h')) hy
  have hEq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) hev
  funext x
  exact hEq (mem_univ x)

-- Every test function in the weak gradient condition on ℝⁿ vanishes, so the condition holds.
theorem omaWeakGradUniv {n : ℕ} (hn : 0 < n) (F : Space n → ℝ) :
    HasWeakGradient univ F (fun _ => 0) := by
  intro i φ hφ hc _
  have h0 := omaAnalyticCompactZero hn φ hφ hc
  subst h0
  have hd : fderiv ℝ (0 : Space n → ℝ) = fun _ => 0 := by
    first
    | exact fderiv_const (0:ℝ)
    | simp
  first
  | simp [hd]
  | simp [Pi.zero_def]

-- Extension by zero as a linear map.
noncomputable def omaIndLin {n : ℕ} (Ω : Set (Space n)) :
    (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ) where
  toFun f := Ω.indicator f
  map_add' f g := by
    funext x
    by_cases h : x ∈ Ω <;> simp [Set.indicator_apply, h]
  map_smul' c f := by
    funext x
    by_cases h : x ∈ Ω <;> simp [Set.indicator_apply, h]

theorem OMA.solution : type_of% @OMA.S_mo_316543.main := by
  intro n Ω hn hΩo hconn hbdd p q r h1 h2 h3 h4 h5
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  unfold IsExtensionDomain
  refine ⟨omaIndLin Ω, 1, ?_⟩
  intro f g hfg
  unfold IsSobolev at hfg
  obtain ⟨hf, _, _⟩ := hfg
  refine ⟨?_, ?_⟩
  · show Ω.indicator f =ᵐ[volume.restrict Ω] f
    first
    | exact indicator_ae_eq_restrict hΩm
    | exact (ae_restrict_mem hΩm).mono fun x hx => by simp [Set.indicator_of_mem hx]
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · unfold IsSobolev
      refine ⟨?_, fun _ => by
        first
        | exact MeasureTheory.zero_memLp
        | exact MeasureTheory.MemLp.zero
        | exact MeasureTheory.memLp_zero
        | simp, omaWeakGradUniv hn _⟩
      show MemLp (Ω.indicator f) r (volume.restrict univ)
      rw [Measure.restrict_univ]
      exact (memLp_indicator_iff_restrict hΩm).2 hf
    · have hL : eLpNorm (omaIndLin Ω f) r (volume.restrict univ)
          = eLpNorm f r (volume.restrict Ω) := by
        rw [Measure.restrict_univ]
        exact eLpNorm_indicator_eq_eLpNorm_restrict hΩm
      unfold sobolevNorm
      simp only [eLpNorm_zero, Finset.sum_const_zero, add_zero, hL,
        ENNReal.coe_one, one_mul]
      first
      | exact le_self_add
      | exact le_add_right le_rfl
      | simp
