import OMAStatements.S_arxiv_2507_15589
import Mathlib

namespace OMA.P_arxiv_2507_15589

open MeasureTheory

theorem solution_main : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hX h01 hp
  set A : Set Ω := {w | r * N ≤ ∑ i, X i w} with hAdef
  have hS : Measurable (fun w => ∑ i, X i w) := Finset.measurable_sum _ (fun i _ => hX i)
  have hA : MeasurableSet A := measurableSet_le measurable_const hS
  have hE : ∀ i, MeasurableSet {w | X i w = 1} := fun i => hX i (measurableSet_singleton 1)
  have hInd : ∀ i, X i = Set.indicator {w | X i w = 1} 1 := by
    intro i
    funext w
    rcases h01 i w with h | h
    · have : w ∉ {w | X i w = 1} := by simp [h]
      rw [Set.indicator_of_notMem this, h]
    · have : w ∈ {w | X i w = 1} := h
      rw [Set.indicator_of_mem this, h]
      rfl
  have hInt : ∀ i, Integrable (X i) μ := by
    intro i
    rw [hInd i]
    exact (integrable_const (1 : ℝ)).indicator (hE i)
  have hIntX : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    have h := integral_indicator_one (μ := μ) (hE i)
    rw [← hInd i] at h
    exact h
  have hle1 : ∀ i w, X i w ≤ 1 := by
    intro i w
    rcases h01 i w with h | h <;> rw [h] <;> norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpt : ∀ w, ∑ i, X i w ≤ (N : ℝ) * A.indicator 1 w + r * N := by
    intro w
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      have : ∑ i, X i w ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hle1 i w)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at this
      simp only [Pi.one_apply, mul_one]
      nlinarith
    · rw [Set.indicator_of_notMem hw]
      have : ¬ (r * N ≤ ∑ i, X i w) := hw
      simp only [mul_zero, zero_add]
      linarith
  have hIndA : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hRHS : Integrable (fun w => (N : ℝ) * A.indicator 1 w + r * N) μ :=
    (hIndA.const_mul _).add (integrable_const _)
  have hmono : ∫ w, ∑ i, X i w ∂μ ≤ ∫ w, ((N : ℝ) * A.indicator 1 w + r * N) ∂μ :=
    integral_mono (integrable_finsetSum _ (fun i _ => hInt i)) hRHS hpt
  rw [integral_finsetSum _ (fun i _ => hInt i)] at hmono
  rw [integral_add (hIndA.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one hA, integral_const] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  simp only [hIntX] at hmono
  have hsum : (N : ℝ) * p ≤ ∑ i, μ.real {w | X i w = 1} := by
    have : ∑ _i : Fin N, p ≤ ∑ i, μ.real {w | X i w = 1} := Finset.sum_le_sum (fun i _ => hp i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have key : (N : ℝ) * (p - r) ≤ (N : ℝ) * μ.real A := by nlinarith
  exact le_of_mul_le_mul_left key hNpos

end OMA.P_arxiv_2507_15589

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main :=
  OMA.P_arxiv_2507_15589.solution_main
