import OMAReductions.R_oeis_a064807_R1_H2_R2_H1_R1

-- Step oeis-a064807.R1.H2.R2.H1.R1.H1
-- Credit: @shingokmg

theorem OMA.solution : OMA.R_oeis_a064807_R1_H2_R2_H1_R1.H1 := by
  intro m j ho hm hle h
  rw [Nat.odd_iff] at ho
  interval_cases m <;> try omega
  · have hs : ArithmeticFunction.sigma 1 11 = 12 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 13 = 14 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 29 = 30 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 31 = 32 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 47 = 48 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 49 = 57 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 65 = 84 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 67 = 68 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 83 = 84 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 85 = 108 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 101 = 102 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 103 = 104 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 119 = 144 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 121 = 133 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 137 = 138 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 139 = 140 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 155 = 192 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 157 = 158 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 173 = 174 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 175 = 248 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 191 = 192 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 193 = 194 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 209 = 240 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 211 = 212 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 227 = 228 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 229 = 230 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 245 = 342 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 247 = 280 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 263 = 264 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 265 = 324 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 281 = 282 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 283 = 284 := by decide +kernel
    rw [hs] at h; omega
  · have hs : ArithmeticFunction.sigma 1 299 = 336 := by decide +kernel
    rw [hs] at h; omega
