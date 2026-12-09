import OMAStatements.S_mo_110972
import Mathlib

open MeasureTheory OMA.S_mo_110972
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  intro X _ N A hA hN hμ
  choose ν hνp hνa hνA using hμ
  have hw : ∀ i : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) ≠ 0 :=
    fun i => pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  let μ : Measure X := Measure.sum (fun i => ((2 : ℝ≥0∞)⁻¹ ^ (i + 1)) • ν i)
  have hμapp : ∀ E, MeasurableSet E → μ E = ∑' i, (2 : ℝ≥0∞)⁻¹ ^ (i + 1) * ν i E := by
    intro E hE
    simp only [μ, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  have hzero : ∀ E, MeasurableSet E → (μ E = 0 ↔ ∀ i, ν i E = 0) := by
    intro E hE
    rw [hμapp E hE, ENNReal.tsum_eq_zero]
    simp only [mul_eq_zero, hw, false_or]
  refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
  · rw [hμapp _ MeasurableSet.univ]
    simp only [measure_univ, mul_one]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  · intro E hE hE0
    have : ¬ ∀ i, ν i E = 0 := fun h => hE0 ((hzero E hE).mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp this
    obtain ⟨F, hFE, hF, hF1, hF2⟩ := hνa i E hE hi
    refine ⟨F, hFE, hF, fun h => hF1 ((hzero F hF).mp h i), fun h => hF2 ?_⟩
    exact (hzero (E \ F) (hE.diff hF)).mp h i
  · intro E hE h0
    by_contra hEN
    obtain ⟨i, hi⟩ := hN E hE hEN
    have := (hzero E hE).mp h0 i
    exact hνA i (measure_mono_null hi this)
