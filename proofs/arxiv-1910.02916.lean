import OMAStatements.S_arxiv_1910_02916
import Mathlib

namespace P1910_02916
open OMA.S_arxiv_1910_02916

theorem key (a b c M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM1 : 2 * vol a b c + (vol a b c) ^ 2 / 3 ≤ M) (hM2 : (vol a b c) ^ 2 ≤ M) :
    gain a b c ≤ M := by
  have hVdef : vol a b c = 3 * a + 3 * b ^ 2 + c ^ 3 := rfl
  set V := vol a b c with hV
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have haV : 3 * a ≤ V := by rw [hVdef]; nlinarith
  have hbV : 3 * b ^ 2 ≤ V := by rw [hVdef]; nlinarith
  have hcV : c ^ 3 ≤ V := by rw [hVdef]; nlinarith
  have t1 : V * (6 * a + 3 * a ^ 2) ≤ 3 * a * M := by
    have h0 : 0 ≤ a * V * (V - 3 * a) := mul_nonneg (mul_nonneg ha hV0) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hM1 (by linarith : (0:ℝ) ≤ 3 * a)]
  have hbb : 4 * b * V + 3 * b ^ 2 * V ≤ 3 * M := by
    have e1 : 0 ≤ V * (b - 3 / 2) ^ 2 := mul_nonneg hV0 (sq_nonneg _)
    have e2 : 0 ≤ V * (V - 3 * b ^ 2) := mul_nonneg hV0 (by linarith)
    nlinarith [e1, e2, hM1, hM2, sq_nonneg V]
  have t2 : V * (4 * b ^ 3 + 3 * b ^ 4) ≤ 3 * b ^ 2 * M := by
    have := mul_le_mul_of_nonneg_left hbb hb2
    nlinarith [this]
  have t3 : V * c ^ 6 ≤ c ^ 3 * M := by
    have h1 : c ^ 3 * c ^ 3 * V ≤ c ^ 3 * V * V := by
      have := mul_le_mul_of_nonneg_left hcV (mul_nonneg hc3 hV0)
      nlinarith [this]
    have h2 : c ^ 3 * V ^ 2 ≤ c ^ 3 * M := mul_le_mul_of_nonneg_left hM2 hc3
    nlinarith [h1, h2]
  have hsum : V * gain a b c ≤ V * M := by
    have e : V * gain a b c = V * (6 * a + 3 * a ^ 2) + V * (4 * b ^ 3 + 3 * b ^ 4) + V * c ^ 6 := by
      simp only [gain]; ring
    have e' : V * M = 3 * a * M + 3 * b ^ 2 * M + c ^ 3 * M := by rw [hVdef]; ring
    rw [e, e']
    linarith
  rcases hV0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left hsum hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b ^ 2 = 0 := by linarith
    have hc0 : c ^ 3 = 0 := by linarith
    have e : gain a b c = 6 * a + 3 * a ^ 2 + 4 * b ^ 2 * b + 3 * (b ^ 2) ^ 2 + (c ^ 3) ^ 2 := by
      simp only [gain]; ring
    rw [e, ha0, hb0, hc0]
    nlinarith [hM2, sq_nonneg V]

end P1910_02916

open OMA.S_arxiv_1910_02916 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hsq : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have hsqrt3 : 3 < Real.sqrt (9 + 3 * δ) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  set s := Real.sqrt (9 + 3 * δ) - 3 with hs
  have hs0 : 0 < s := by linarith
  have hsd : 2 * s + s ^ 2 / 3 = δ := by
    rw [hs]; linear_combination (1 / 3 : ℝ) * hsq
  have hrd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hr0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have h6 : (δ ^ ((1:ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have h3 : (δ ^ ((1:ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hc0 : 0 ≤ δ ^ ((1:ℝ) / 6) := Real.rpow_nonneg hδ.le _
  have part2 : δ ≤ gain (s / 3) 0 0 ∧ vol (s / 3) 0 0 = s := by
    constructor
    · simp only [gain]; nlinarith [hsd]
    · simp only [vol]; ring
  have part3 : δ ≤ gain 0 0 (δ ^ ((1:ℝ) / 6)) ∧ vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ := by
    constructor
    · simp only [gain]; nlinarith [h6]
    · simp only [vol]; nlinarith [h3]
  refine ⟨?_, part2, part3⟩
  apply IsLeast.csInf_eq
  constructor
  · rcases min_choice s (Real.sqrt δ) with h | h
    · rw [h]; exact ⟨s / 3, 0, 0, by positivity, le_rfl, le_rfl, part2.1, part2.2.symm⟩
    · rw [h]; exact ⟨0, 0, δ ^ ((1:ℝ) / 6), le_rfl, le_rfl, hc0, part3.1, part3.2.symm⟩
  · rintro v ⟨a, b, c, ha, hb, hc, hg, rfl⟩
    by_contra hlt
    push Not at hlt
    have hV0 : 0 ≤ vol a b c := by simp only [vol]; positivity
    have hms : min s (Real.sqrt δ) ≤ s := min_le_left _ _
    have hmr : min s (Real.sqrt δ) ≤ Real.sqrt δ := min_le_right _ _
    have hVs : vol a b c < s := lt_of_lt_of_le hlt hms
    have hVr : vol a b c < Real.sqrt δ := lt_of_lt_of_le hlt hmr
    have hM1 : 2 * vol a b c + (vol a b c) ^ 2 / 3 < δ := by
      nlinarith [mul_lt_mul_of_pos_left hVs hs0, mul_le_mul_of_nonneg_left hVs.le hV0]
    have hM2 : (vol a b c) ^ 2 < δ := by
      nlinarith [mul_lt_mul_of_pos_left hVr hr0, mul_le_mul_of_nonneg_left hVr.le hV0]
    have hk := P1910_02916.key a b c (max (2 * vol a b c + (vol a b c) ^ 2 / 3) ((vol a b c) ^ 2))
      ha hb hc (le_max_left _ _) (le_max_right _ _)
    have := max_lt hM1 hM2
    linarith
