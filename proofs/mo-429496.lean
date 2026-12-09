import OMAStatements.S_mo_429496

-- Problem: MO 429496 (x minimises |x| + |x-1| exactly on the unit interval)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 : |x| + |x - 1| ≤ 1 := by
      have := h 0
      simpa using this
    constructor
    · by_contra hx
      push Not at hx
      rw [abs_of_neg hx, abs_of_neg (by linarith : x - 1 < 0)] at h0
      linarith
    · by_contra hx
      push Not at hx
      rw [abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < x - 1)] at h0
      linarith
  · rintro ⟨h1, h2⟩ z
    have hx : |x| + |x - 1| = 1 := by
      rw [abs_of_nonneg h1, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      ring
    have htri : (1 : ℝ) ≤ |z| + |z - 1| := by
      by_cases hz : 0 ≤ z
      · by_cases hz1 : z ≤ 1
        · rw [abs_of_nonneg hz, abs_of_nonpos (by linarith : z - 1 ≤ 0)]
          linarith
        · push Not at hz1
          rw [abs_of_nonneg hz, abs_of_pos (by linarith : 0 < z - 1)]
          linarith
      · push Not at hz
        rw [abs_of_neg hz, abs_of_neg (by linarith : z - 1 < 0)]
        linarith
    linarith
