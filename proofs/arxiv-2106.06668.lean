import OMAStatements.S_arxiv_2106_06668
import Mathlib

theorem Ycore (A1 A2 T1 T2 a b Y z m : ℝ) (h1 : A1 ^ 2 + T1 ^ 2 = 16 / 9)
    (h2 : A2 ^ 2 + T2 ^ 2 = 16 / 9) (hA1 : a ^ 2 + Y ^ 2 ≤ A1) (hA2 : b ^ 2 + Y ^ 2 ≤ A2)
    (hab : 4 ≤ (a - b) ^ 2) (hT : T1 - T2 = m * z) (hm : 1 ≤ m ^ 2)
    (hz : Y ^ 2 ≤ 1 / 3 → 16 / 3 ≤ z ^ 2) : False := by
  have p1 : 0 ≤ A1 := le_trans (by positivity) hA1
  have p2 : 0 ≤ A2 := le_trans (by positivity) hA2
  have e1 : A1 ≤ 4 / 3 := by nlinarith only [h1, sq_nonneg T1, p1]
  have e2 : A2 ≤ 4 / 3 := by nlinarith only [h2, sq_nonneg T2, p2]
  have e3 : 2 ≤ a ^ 2 + b ^ 2 := by nlinarith only [hab, sq_nonneg (a + b)]
  have e4 : Y ^ 2 ≤ 1 / 3 := by linarith only [hA1, hA2, e1, e2, e3]
  have e5 := hz e4
  have e6 : 16 / 3 ≤ (T1 - T2) ^ 2 := by
    rw [hT, mul_pow]; nlinarith only [hm, e5, sq_nonneg z]
  have e7 : (T1 - T2) ^ 2 ≤ 2 * (T1 ^ 2 + T2 ^ 2) := by nlinarith only [sq_nonneg (T1 + T2)]
  have e8 : 2 ≤ A1 + A2 := by linarith only [hA1, hA2, e3, sq_nonneg Y]
  have e9 : (A1 + A2) ^ 2 ≤ 2 * (A1 ^ 2 + A2 ^ 2) := by nlinarith only [sq_nonneg (A1 - A2)]
  have e10 : 4 ≤ (A1 + A2) ^ 2 := by nlinarith only [e8]
  linarith only [e6, e7, h1, h2, e9, e10]

theorem Yint (j k : ℤ) (hjk : j ≠ k) : 1 ≤ ((k : ℝ) - j) ^ 2 := by
  have : (1:ℤ) ≤ (k - j) ^ 2 := by
    rcases lt_or_gt_of_ne hjk with h | h <;> nlinarith
  exact_mod_cast this

theorem Yab (x : ℝ) (j k : ℤ) (hjk : j ≠ k) : 4 ≤ (x + 2 * j - (x + 2 * k)) ^ 2 := by
  have := Yint j k hjk
  have e : (x + 2 * j - (x + 2 * k)) ^ 2 = 4 * ((k : ℝ) - j) ^ 2 := by ring
  rw [e]; linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := by positivity
  have h8 : 8 / Real.sqrt 3 = 8 * Real.sqrt 3 / 3 := by field_simp; linarith
  have h2' : 2 / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by field_simp; linarith
  refine ⟨?_, ?_⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ h1 h2
    simp only [OMA.S_arxiv_2106_06668.plusSphere, Set.mem_setOf_eq] at h1 h2
    obtain ⟨hu, e1⟩ := h1
    obtain ⟨-, e2⟩ := h2
    refine Ycore _ _ _ _ (x + 2 * j) (x + 2 * k) y (8 / Real.sqrt 3 + 4 * y) ((k : ℝ) - j)
      e1 e2 (by linarith only [hu]) (by linarith only [hu]) (Yab x j k hjk) (by ring)
      (Yint j k hjk) ?_
    intro hy
    rw [h8]
    have : -(Real.sqrt 3 / 3) ≤ y := by
      by_contra hc
      have hc' : y < -(Real.sqrt 3 / 3) := lt_of_not_ge hc
      nlinarith only [hc', hy, hr, hr0]
    nlinarith only [this, hr, hr0]
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ h1 h2
    simp only [OMA.S_arxiv_2106_06668.minusSphere, Set.mem_setOf_eq] at h1 h2
    obtain ⟨hu, e1⟩ := h1
    obtain ⟨-, e2⟩ := h2
    refine Ycore _ _ _ _ (x + 2 * j) (x + 2 * k) (y + 2 / Real.sqrt 3) (4 * y) ((k : ℝ) - j)
      e1 e2 (by linarith only [hu]) (by linarith only [hu]) (Yab x j k hjk) (by ring)
      (Yint j k hjk) ?_
    intro hy
    rw [h2'] at hy
    have : y + 2 * Real.sqrt 3 / 3 ≤ Real.sqrt 3 / 3 := by
      by_contra hc
      have hc' : Real.sqrt 3 / 3 < y + 2 * Real.sqrt 3 / 3 := lt_of_not_ge hc
      nlinarith only [hc', hy, hr, hr0]
    nlinarith only [this, hr, hr0]
