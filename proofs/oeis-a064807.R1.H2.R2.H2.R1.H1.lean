import OMAReductions.R_oeis_a064807_R1_H2_R2_H2_R1

-- Step oeis-a064807.R1.H2.R2.H2.R1.H1
-- Credit: @shingokmg

theorem OMA.solution : OMA.R_oeis_a064807_R1_H2_R2_H2_R1.H1 := by
  intro t j ho hm hle h
  rw [Nat.odd_iff] at ho
  interval_cases t <;> try omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 17) = 144 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 35) = 342 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 53) = 432 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 71) = 576 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 89) = 720 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 107) = 864 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 125) = 1248 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 143) = 1344 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 161) = 1368 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 179) = 1440 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 197) = 1584 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 215) = 2112 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 233) = 1872 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 251) = 2016 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 269) = 2160 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 (7 * 287) = 2394 := by decide +kernel
    rw [hs] at h; omega
