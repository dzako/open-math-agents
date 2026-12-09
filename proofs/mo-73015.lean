import OMAStatements.S_mo_73015
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_73015

open OMA.S_mo_73015

/-- Pointwise Lagrange remainder bound for the quadratic Taylor polynomial. -/
lemma pointwise {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {M m x : ℝ}
    (hb : ∀ t ∈ uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hx : m = x
  · subst hx
    have : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hb m left_mem_uIcc)
    simp [quadraticTaylor]
  have hco : ContDiffOn ℝ ((2 : ℕ) + 1) g (uIcc m x) := (hg.of_le le_top).contDiffOn
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hco
  have hu : UniqueDiffOn ℝ (uIcc m x) := uniqueDiffOn_uIcc hx
  have hT : taylorWithinEval g 2 (uIcc m x) m x = quadraticTaylor g m x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le le_top)
        left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le le_top)
        left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le le_top)
        left_mem_uIcc]
    simp only [iteratedDeriv_zero, iteratedDeriv_one, quadraticTaylor, smul_eq_mul]
    norm_num
    ring
  rw [hT] at h
  rw [h]
  have hξ' : ξ ∈ uIcc m x := Ioo_subset_Icc_self hξ
  have := hb ξ hξ'
  rw [abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  have h3 : 0 ≤ |x - m| ^ 3 := by positivity
  nlinarith

end OMA.P_mo_73015

open OMA.P_mo_73015 OMA.S_mo_73015 in
theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  dsimp only
  set m := ∫ z, X z ∂μ with hm
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hXm3 : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hXm2 : MemLp (fun ω => X ω - m) 2 μ := hX2.sub (memLp_const m)
  have hcube : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have := hXm3.integrable_norm_pow (p := 3) (by norm_num)
    simpa [Real.norm_eq_abs] using this
  have hT : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    have h1 : Integrable (fun ω => X ω - m) μ := hXm3.integrable (by norm_num)
    have h2 : Integrable (fun ω => (X ω - m) ^ 2) μ := hXm2.integrable_sq
    have := ((integrable_const (g m)).add (h1.const_mul (deriv g m))).add
      (h2.const_mul (iteratedDeriv 2 g m / 2))
    exact this.congr (Filter.Eventually.of_forall fun ω => by simp [quadraticTaylor])
  have hbound : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact pointwise hg hω
  have hmeas : AEStronglyMeasurable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ :=
    (hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub hT.aestronglyMeasurable
  have hdiff : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ :=
    Integrable.mono' (hcube.const_mul (M / 6)) hmeas
      (hbound.mono fun ω h => by rwa [Real.norm_eq_abs])
  have hgX : Integrable (fun ω => g (X ω)) μ := by
    exact (hdiff.add hT).congr (Filter.Eventually.of_forall fun ω => by simp)
  rw [← integral_sub hgX hT]
  calc |∫ ω, g (X ω) - quadraticTaylor g m (X ω) ∂μ|
      ≤ ∫ ω, |g (X ω) - quadraticTaylor g m (X ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, M / 6 * |X ω - m| ^ 3 ∂μ :=
        integral_mono_ae hdiff.abs (hcube.const_mul (M / 6)) hbound
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := integral_const_mul _ _
