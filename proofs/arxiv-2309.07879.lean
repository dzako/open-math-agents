import OMAStatements.S_arxiv_2309_07879
import Mathlib

open OMA.S_arxiv_2309_07879 in
lemma key2309 (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1) :
    0 < nextSilver z ∧ nextSilver z ≤ 1 ∧
    (1 - nextSilver z) / (1 + nextSilver z) ≤ ((1 - z) / (1 + z)) ^ 2 := by
  have hns : nextSilver z = z * (1 - z + Real.sqrt (1 + (1 - z) ^ 2)) := rfl
  set s := Real.sqrt (1 + (1 - z) ^ 2) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = 1 + (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
  set a := 1 - z with ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a < 1 := by linarith
  have hz : z = 1 - a := by linarith
  have hs1 : 1 ≤ s := by nlinarith
  have hpos : 0 < nextSilver z := by
    rw [hns]; exact mul_pos h0 (by linarith)
  have hle : nextSilver z ≤ 1 := by
    rw [hns, hz]
    have h2 : ((1 - a) * s) ^ 2 ≤ (1 - a + a ^ 2) ^ 2 := by
      rw [mul_pow, hs]; nlinarith [sq_nonneg a]
    have hX : 0 ≤ (1 - a) * s := mul_nonneg (by linarith) hs0
    have hY : 0 ≤ 1 - a + a ^ 2 := by nlinarith
    have h3 : (1 - a) * s ≤ 1 - a + a ^ 2 := by nlinarith
    nlinarith
  have hs2 : 4 + 3 * a ^ 2 ≤ s * (4 + a ^ 2) := by
    have h4 : (4 + 3 * a ^ 2) / (4 + a ^ 2) ≤ s := by
      rw [hsdef, Real.le_sqrt (by positivity)]
      · rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (a ^ 3)]
      · positivity
    exact (div_le_iff₀ (by positivity)).mp h4
  have hK : 4 ≤ (a + s) * (4 - 4 * a + 2 * a ^ 2) := by
    have hq : 0 ≤ 2 - 2 * a + a ^ 2 := by nlinarith
    have h5 : 2 * (4 + a ^ 2) ≤ ((a + s) * (2 - 2 * a + a ^ 2)) * (4 + a ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hs2 hq, pow_nonneg ha0 4, pow_nonneg ha0 5]
    have h6 := le_of_mul_le_mul_right h5 (by positivity)
    nlinarith
  refine ⟨hpos, hle, ?_⟩
  rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity), hns, hz]
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 1 - a)]

open OMA.S_arxiv_2309_07879 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ
  have hb : ∀ i, 0 < silver κ i ∧ silver κ i ≤ 1 := by
    intro i
    induction i with
    | zero =>
      show 0 < 1 / κ ∧ 1 / κ ≤ 1
      exact ⟨by positivity, (div_le_one (by linarith)).mpr hκ⟩
    | succ i ih =>
      obtain ⟨p, q, -⟩ := key2309 _ ih.1 ih.2
      exact ⟨p, q⟩
  intro i
  obtain ⟨p, q, r⟩ := key2309 _ (hb i).1 (hb i).2
  show ((1 - nextSilver (silver κ i)) / (1 + nextSilver (silver κ i))) ^ 2 ≤
    (((1 - silver κ i) / (1 + silver κ i)) ^ 2) ^ 2
  have hr0 : 0 ≤ (1 - nextSilver (silver κ i)) / (1 + nextSilver (silver κ i)) :=
    div_nonneg (by linarith) (by linarith)
  exact pow_le_pow_left₀ hr0 r 2
