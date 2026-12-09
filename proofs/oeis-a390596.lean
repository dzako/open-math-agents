import OMAStatements.S_oeis_a390596


set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
section
private theorem twoLo : Real.exp (0.693147180559945309417232121458175 : ℝ) < (2 : ℝ) := by
  have h := Real.exp_bound (x := (0.693147180559945309417232121458175 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem twoHi : (2 : ℝ) < Real.exp (0.693147180559945309417232121458178 : ℝ) := by
  have h := Real.exp_bound (x := (0.693147180559945309417232121458178 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem threeHalfLo : Real.exp (0.405465108108164381978013115464348 : ℝ) < (1.5 : ℝ) := by
  have h := Real.exp_bound (x := (0.405465108108164381978013115464348 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem threeHalfHi : (1.5 : ℝ) < Real.exp (0.405465108108164381978013115464351 : ℝ) := by
  have h := Real.exp_bound (x := (0.405465108108164381978013115464351 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem xLoExp : Real.exp (-0.460560748198363343186773490317184 : ℝ) < (0.630929753571457437099527114342749 : ℝ) := by
  have h := Real.exp_bound (x := (-0.460560748198363343186773490317184 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem xHiExp : (0.630929753571457437099527114342772 : ℝ) < Real.exp (-0.460560748198363343186773490317144 : ℝ) := by
  have h := Real.exp_bound (x := (-0.460560748198363343186773490317144 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem yLoExp : Real.exp (-0.996768283334578998708221180029559 : ℝ) < (0.369070246428542562900472885657228 : ℝ) := by
  have h := Real.exp_bound (x := (-0.996768283334578998708221180029559 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem yHiExp : (0.369070246428542562900472885657251 : ℝ) < Real.exp (-0.996768283334578998708221180029493 : ℝ) := by
  have h := Real.exp_bound (x := (-0.996768283334578998708221180029493 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem finalLo : (1.931813106466875447211075835606 : ℝ) < Real.exp (0.658458995327927850032944669912328 : ℝ) := by
  have h := Real.exp_bound (x := (0.658458995327927850032944669912328 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

private theorem finalHi : Real.exp (0.658458995327927850032944669912415 : ℝ) < (1.931813106466875447211075835607 : ℝ) := by
  have h := Real.exp_bound (x := (0.658458995327927850032944669912415 : ℝ)) (n := 32) (by norm_num) (by decide)
  have h' := (abs_sub_le_iff.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith only [h']

theorem OMA.solution : type_of% @OMA.S_oeis_a390596.main := by
  have h2l : (0.693147180559945309417232121458175 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 twoLo
  have h2u : Real.log 2 < (0.693147180559945309417232121458178 : ℝ) := (Real.log_lt_iff_lt_exp (by norm_num)).2 twoHi
  have h15l : (0.405465108108164381978013115464348 : ℝ) < Real.log (1.5 : ℝ) := (Real.lt_log_iff_exp_lt (by norm_num)).2 threeHalfLo
  have h15u : Real.log (1.5 : ℝ) < (0.405465108108164381978013115464351 : ℝ) := (Real.log_lt_iff_lt_exp (by norm_num)).2 threeHalfHi
  have heq : Real.log 3 = Real.log 2 + Real.log (1.5 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (1.5:ℝ) ≠ 0)]
    norm_num
  have h3l : (1.098612288668109691395245236922523 : ℝ) < Real.log 3 := by rw [heq]; linarith only [h2l, h15l]
  have h3u : Real.log 3 < (1.098612288668109691395245236922529 : ℝ) := by rw [heq]; linarith only [h2u, h15u]
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let x : ℝ := Real.log 2 / Real.log 3
  have hxL : (0.630929753571457437099527114342749 : ℝ) < x := (lt_div_iff₀ hp).2 (by linarith only [h3u,h2l])
  have hxU : x < (0.630929753571457437099527114342772 : ℝ) := (div_lt_iff₀ hp).2 (by linarith only [h3l,h2u])
  have hx : 0 < x := lt_trans (by norm_num) hxL
  have hy : 0 < 1-x := by linarith only [hxU]
  have hyL : (0.369070246428542562900472885657228 : ℝ) < 1-x := by linarith only [hxU]
  have hyU : 1-x < (0.369070246428542562900472885657251 : ℝ) := by linarith only [hxL]
  have logxL : (-0.460560748198363343186773490317184 : ℝ) < Real.log x := (Real.lt_log_iff_exp_lt hx).2 (xLoExp.trans hxL)
  have logxU : Real.log x < (-0.460560748198363343186773490317144 : ℝ) := (Real.log_lt_iff_lt_exp hx).2 (hxU.trans xHiExp)
  have logyL : (-0.996768283334578998708221180029559 : ℝ) < Real.log (1-x) := (Real.lt_log_iff_exp_lt hy).2 (yLoExp.trans hyL)
  have logyU : Real.log (1-x) < (-0.996768283334578998708221180029493 : ℝ) := (Real.log_lt_iff_lt_exp hy).2 (hyU.trans yHiExp)
  have prodxL : (0.630929753571457437099527114342749 : ℝ) * (-(-0.460560748198363343186773490317144 : ℝ)) < x * (-Real.log x) := by
    exact mul_lt_mul_of_pos_left (neg_lt_neg logxU) (by norm_num : 0 < (0.630929753571457437099527114342749 : ℝ)) |>.trans
      (mul_lt_mul_of_pos_right hxL (by linarith only [logxU]))
  have prodxU : x * (-Real.log x) < (0.630929753571457437099527114342772 : ℝ) * (-(-0.460560748198363343186773490317184 : ℝ)) := by
    exact (mul_lt_mul_of_pos_left (neg_lt_neg logxL) hx).trans
      (mul_lt_mul_of_pos_right hxU (by norm_num))
  have prodyL : (0.369070246428542562900472885657228 : ℝ) * (-(-0.996768283334578998708221180029493 : ℝ)) < (1-x) * (-Real.log (1-x)) := by
    exact mul_lt_mul_of_pos_left (neg_lt_neg logyU) (by norm_num : 0 < (0.369070246428542562900472885657228 : ℝ)) |>.trans
      (mul_lt_mul_of_pos_right hyL (by linarith only [logyU]))
  have prodyU : (1-x) * (-Real.log (1-x)) < (0.369070246428542562900472885657251 : ℝ) * (-(-0.996768283334578998708221180029559 : ℝ)) := by
    exact (mul_lt_mul_of_pos_left (neg_lt_neg logyL) hy).trans
      (mul_lt_mul_of_pos_right hyU (by norm_num))
  have eh : OMA.S_oeis_a390596.h x = x * (-Real.log x) + (1-x) * (-Real.log (1-x)) := by
    unfold OMA.S_oeis_a390596.h
    ring
  have hL : (0.658458995327927850032944669912328 : ℝ) < OMA.S_oeis_a390596.h x := by rw [eh]; linarith only [prodxL,prodyL]
  have hU : OMA.S_oeis_a390596.h x < (0.658458995327927850032944669912415 : ℝ) := by rw [eh]; linarith only [prodxU,prodyU]
  change (1.931813106466875447211075835606 : ℝ) < Real.exp (OMA.S_oeis_a390596.h x) ∧ Real.exp (OMA.S_oeis_a390596.h x) < (1.931813106466875447211075835607 : ℝ)
  exact ⟨finalLo.trans (Real.exp_lt_exp.mpr hL), (Real.exp_lt_exp.mpr hU).trans finalHi⟩


end