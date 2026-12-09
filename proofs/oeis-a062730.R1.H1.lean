import OMAReductions.R_oeis_a062730_R1

/- A062730. Use the adjacent-coefficient identities from first proof #70016
and signed shortening #19617. If B is the middle entry and D its excess
over the first, then D (r-2i-2) = 2B. In a strictly increasing progression
D is nonzero. Cancelling D gives the square criterion and also identifies
the common difference as twice the middle term divided by the square root. -/
theorem OMA.solution : OMA.R_oeis_a062730_R1.H1 := by
  intro r i _ h inc _ ap
  have left := Nat.choose_succ_right_eq r i
  have right := Nat.choose_succ_right_eq r (i+1)
  apply Int.isSquare_natCast_iff.mp
  refine ⟨(r : ℤ) - 2*i - 2, ?_⟩
  zify [show i ≤ r by omega, show i+1 ≤ r by omega] at *
  have gap : ((r.choose (i+1) : ℤ) - r.choose i) * (r-2*i-2) = 2 * r.choose (i+1) := by
    linear_combination left - right - (i+2 : ℤ)*ap
  apply mul_left_cancel₀ (sub_ne_zero.mpr inc.ne')
  grobner
