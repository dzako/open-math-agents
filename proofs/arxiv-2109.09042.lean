import OMAStatements.S_arxiv_2109_09042
import Mathlib

namespace OMA.X210909042
open OMA.S_arxiv_2109_09042
open scoped ENNReal NNReal

theorem scale {ι : Type*} (s : Finset ι) (p : ℝ) (hp : 0 < p) (c : ℝ≥0∞) (t : ι → ℝ≥0∞) :
    (∑ l ∈ s, (c * t l) ^ p) ^ p⁻¹ = c * (∑ l ∈ s, t l ^ p) ^ p⁻¹ := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
    ENNReal.rpow_rpow_inv hp.ne']

theorem boundV {M Y : Type*} [CStarAlgebra M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (p : ℝ) (hp : 0 < p) (V : M →L[ℂ] (Y →L[ℂ] Y)) (P : M) (τ : OrthogonalTree M)
    (y : Y) (c : ℝ≥0) (hy : ‖y‖ ≤ c) :
    (∑ l ∈ terminal τ, (↑‖V (branch τ l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ ≤
      (c : ℝ≥0∞) * variation p V P := by
  rcases eq_or_ne c 0 with rfl | hc
  · have : y = 0 := norm_le_zero_iff.1 (by simpa using hy)
    subst this
    simp [ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]
  · have hcpos : (0 : ℝ) < c := by
      have := pos_iff_ne_zero.2 hc
      exact_mod_cast this
    set y' : Y := ((((c : ℝ) : ℂ))⁻¹) • y with hy'def
    have hy' : ‖y'‖ ≤ 1 := by
      rw [hy'def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos,
        inv_mul_le_iff₀ hcpos, mul_one]
      exact hy
    have hyy : y = (((c : ℝ) : ℂ)) • y' := by
      rw [hy'def, smul_smul, mul_inv_cancel₀ (by simp [hc]), one_smul]
    have e : ∀ l, (‖V (branch τ l P) y‖₊ : ℝ≥0∞) =
        (c : ℝ≥0∞) * ‖V (branch τ l P) y'‖₊ := by
      intro l
      rw [hyy, map_smul, nnnorm_smul]
      have : ‖(((c : ℝ) : ℂ))‖₊ = c := by
        ext
        simp [abs_of_pos hcpos]
      rw [this, ENNReal.coe_mul]
    simp_rw [e]
    rw [scale _ p hp]
    gcongr
    unfold variation
    exact le_iSup₂_of_le (f := fun (x : {x : Y // ‖x‖ ≤ 1}) (T : OrthogonalTree M) =>
      (∑ l ∈ terminal T, (↑‖V (branch T l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) ⟨y', hy'⟩ τ le_rfl

end OMA.X210909042

open OMA.S_arxiv_2109_09042 OMA.X210909042 in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hp0 : 0 < p := by linarith
  have key : variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
    refine iSup₂_le (fun x τ => ?_)
    have h1 : ∀ l, (↑‖U (branch τ l P) x.val‖₊ : ℝ≥0∞) ≤
        (‖S‖₊ : ℝ≥0∞) * ↑‖V (branch τ l P) (T x.val)‖₊ := by
      intro l
      rw [hU, ← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.2 (S.le_opNNNorm _)
    have hTx : ‖T x.val‖ ≤ (‖T‖₊ : ℝ) := by
      have := T.le_opNorm x.val
      have hx := x.2
      rw [coe_nnnorm]
      nlinarith [norm_nonneg T]
    calc (∑ l ∈ terminal τ, (↑‖U (branch τ l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
        ≤ (∑ l ∈ terminal τ, ((‖S‖₊ : ℝ≥0∞) * ↑‖V (branch τ l P) (T x.val)‖₊) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun l _ => ENNReal.rpow_le_rpow (h1 l) hp0.le)
            (inv_nonneg.2 hp0.le)
      _ = (‖S‖₊ : ℝ≥0∞) * (∑ l ∈ terminal τ, (↑‖V (branch τ l P) (T x.val)‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
          scale _ p hp0 _ _
      _ ≤ (‖S‖₊ : ℝ≥0∞) * ((‖T‖₊ : ℝ≥0∞) * variation p V P) :=
          by gcongr; exact boundV p hp0 V P τ (T x.val) ‖T‖₊ hTx
      _ = ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by ring
  refine ⟨lt_of_le_of_lt key ?_, key⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hV P hP)) ENNReal.coe_lt_top
