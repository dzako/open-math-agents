import OMAStatements.S_arxiv_2310_09284
import Mathlib

namespace OMA.T2310
open OMA.S_arxiv_2310_09284 MeasureTheory

lemma ber_single (u : ℝ) (b : Bool) : ber u {b} = ENNReal.ofReal (if b then u else 1 - u) := by
  cases b <;> simp [ber]

lemma dens_prod (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1)
    (x : Fin m → Bool) :
    dens m u w x = ∏ i, (if x i then w / u else (1 - w) / (1 - u)) := by
  unfold dens
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - w := by linarith
  have hexp : Real.exp (Real.log (w / (1 - w)) - Real.log (u / (1 - u))) =
      (w / (1 - w)) / (u / (1 - u)) := by
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [Finset.mul_sum, Real.exp_sum]
  have : ((1 - w) / (1 - u)) ^ m = ∏ _i : Fin m, ((1 - w) / (1 - u)) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases x i
  · simp
  · simp only [if_true, mul_one]
    rw [hexp]
    field_simp

lemma berfin (v : ℝ) : IsFiniteMeasure (ber v) := ⟨by simp [ber]⟩

lemma eqm (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  haveI := berfin u
  haveI := berfin w
  apply Measure.ext_of_singleton
  intro x
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - w := by linarith
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  unfold P
  rw [Measure.pi_singleton, Measure.pi_singleton]
  simp only [ber_single]
  rw [dens_prod m u w hu0 hu1 hw0 hw1 x, ENNReal.ofReal_prod_of_nonneg, ← Finset.prod_mul_distrib]
  · apply Finset.prod_congr rfl
    intro i _
    cases x i
    · simp only [Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    · simp only [if_true]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
  · intro i _
    split_ifs <;> positivity

end OMA.T2310

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu0 hu1 hw0 hw1
  have e := OMA.T2310.eqm m u w hu0 hu1 hw0 hw1
  have e' := OMA.T2310.eqm m w u hw0 hw1 hu0 hu1
  refine ⟨e, ?_, ?_⟩
  · rw [e]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
  · rw [e']; exact MeasureTheory.withDensity_absolutelyContinuous _ _
