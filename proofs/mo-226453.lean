import OMAStatements.S_mo_226453
import Mathlib

open MeasureTheory OMA.S_mo_226453
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_226453.main := by
  intro ν _ w h
  let f (k : ℕ) (x : I) := (x.val : ℂ) ^ k * w x
  have hf (k : ℕ) : Integrable (f k) ν := h.mono
    ((Continuous.pow (Complex.continuous_ofReal.comp continuous_subtype_val) k).aestronglyMeasurable.mul h.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      dsimp [f]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.2 x.2)))
  have hk (n : ℕ) (x y : I) : kernel n x y = ∑ k ∈ Finset.range n, ((x.val : ℂ) * y.val) ^ k := by
    unfold kernel; dsimp only; split_ifs with e
    · simp [e]
    · exact (geom_sum_eq e n).symm
  have he (n : ℕ) : (∫ x, (∫ y, kernel n x y * w x * conj (w y) ∂ν) ∂ν).re = ∑ k ∈ Finset.range n, ‖moment ν w k‖ ^ 2 := by
    have hin (x : I) : (∫ y, kernel n x y * w x * conj (w y) ∂ν) = ∑ k ∈ Finset.range n, f k x * conj (moment ν w k) := by
      simp_rw [hk, Finset.sum_mul, show ∀ k y, ((x.val : ℂ) * y.val) ^ k * w x * conj (w y) = f k x * conj (f k y) by
        intro k y; simp [f, mul_pow, mul_comm, mul_assoc]]
      rw [integral_finsetSum _ (f := fun k y => f k x * conj (f k y)) fun k _ => (Complex.conjCLE.integrable_comp_iff.2 (hf k)).const_mul _]
      simp only [integral_const_mul, integral_conj, moment, f]
    simp_rw [hin]
    rw [integral_finsetSum _ fun k _ => (hf k).mul_const _]
    simp [integral_mul_const, f, moment, Complex.mul_conj, Complex.sq_norm, Complex.re_sum]
  simp_rw [he]
  exact ⟨fun hs => ⟨_, fun n => hs.sum_le_tsum _ fun _ _ => sq_nonneg _⟩,
    fun ⟨B, hB⟩ => summable_of_sum_le (fun _ => sq_nonneg _) fun s =>
      let ⟨n, hn⟩ := s.exists_nat_subset_range
      (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => sq_nonneg _).trans (hB n)⟩
