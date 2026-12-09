import OMAStatements.S_mo_296708

/-!
# Certified Fourier quadrature for the von Mangoldt exponential sum

We prove `OMA.S_mo_296708.main`:
1. Swapping the finite sums expresses `ZMod.dft (coefficients X N) (-j)` as
   `expSum X (j / N)`.
2. Partitioning `[0, 1]` into `N` equal subintervals `[j/N, (j+1)/N]` and
   bounding `‖exp (I * θ₁) - exp (I * θ₂)‖ ≤ |θ₁ - θ₂|` yields the
   quadrature error bound `slopeBound X / N`.
-/

open OMA.S_mo_296708 ArithmeticFunction

namespace OMA.P_mo_296708

private lemma stdAddChar_nat (N : ℕ) [NeZero N] (m : ℕ) :
    ZMod.stdAddChar (m : ZMod N) =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  have hm : (m : ZMod N) = ((m : ℤ) : ZMod N) := by norm_cast
  rw [hm, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma dft_coefficients_eq (X N : ℕ) [NeZero N] (j : ℕ) :
    ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ) / N) := by
  rw [ZMod.dft_apply]
  simp_rw [smul_eq_mul, mul_neg, neg_neg, coefficients, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold expSum
  refine Finset.sum_congr rfl fun n _ => ?_
  have hite : ∀ a : ZMod N,
      ZMod.stdAddChar (a * (j : ZMod N)) *
          (if (n : ZMod N) = a then (↑(vonMangoldt n) : ℂ) else 0) =
        if a = (n : ZMod N) then
          ZMod.stdAddChar ((n : ZMod N) * (j : ZMod N)) * (↑(vonMangoldt n) : ℂ)
        else 0 := by
    intro a
    split_ifs with h1 h2 h2
    · rw [h1]
    · exfalso; exact h2 h1.symm
    · exfalso; exact h1 h2.symm
    · simp
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm _ (↑(vonMangoldt n) : ℂ)]
  congr 1
  have hnat : ((n : ZMod N) * (j : ZMod N)) = ((n * j : ℕ) : ZMod N) := by push_cast; rfl
  rw [hnat, stdAddChar_nat]
  congr 1
  push_cast
  ring

private lemma norm_exp_I_sub_exp_I_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  let f : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
  let f' : ℝ → ℂ := fun s => Complex.I * Complex.exp (Complex.I * (s : ℂ))
  have hf : ∀ s ∈ Set.uIcc θ₂ θ₁, HasDerivAt f (f' s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    simpa [f, f', mul_comm] using h1.cexp
  have hint : IntervalIntegrable f' MeasureTheory.volume θ₂ θ₁ := by
    have hcont : Continuous f' := by
      dsimp [f']
      continuity
    exact hcont.intervalIntegrable θ₂ θ₁
  have hftc : ∫ s in θ₂..θ₁, f' s = f θ₁ - f θ₂ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf hint
  have hnorm : ∀ s : ℝ, ‖f' s‖ ≤ 1 := by
    intro s
    dsimp [f']
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  calc
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖
      = ‖∫ s in θ₂..θ₁, f' s‖ := by rw [hftc]
    _ ≤ (1 : ℝ) * |θ₁ - θ₂| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hnorm s
    _ = |θ₁ - θ₂| := one_mul _

private lemma norm_expSum_sub_le (X : ℕ) (t s : ℝ) :
    |‖expSum X t‖ - ‖expSum X s‖| ≤ slopeBound X * |t - s| := by
  have htri : |‖expSum X t‖ - ‖expSum X s‖| ≤ ‖expSum X t - expSum X s‖ :=
    abs_norm_sub_norm_le _ _
  have hdiff : expSum X t - expSum X s =
      ∑ n ∈ Finset.range (X + 1), (↑(vonMangoldt n) : ℂ) *
        (Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ))) := by
    unfold expSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hsum : ‖expSum X t - expSum X s‖ ≤ slopeBound X * |t - s| := by
    rw [hdiff, slopeBound, Finset.sum_mul]
    calc
      ‖∑ n ∈ Finset.range (X + 1), (↑(vonMangoldt n) : ℂ) *
          (Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ)))‖
        ≤ ∑ n ∈ Finset.range (X + 1), ‖(↑(vonMangoldt n) : ℂ) *
            (Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (X + 1), |vonMangoldt n| * (2 * Real.pi * n) * |t - s| := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hexp := norm_exp_I_sub_exp_I_le (2 * Real.pi * n * t) (2 * Real.pi * n * s)
          have htheta : |2 * Real.pi * n * t - 2 * Real.pi * n * s| =
              (2 * Real.pi * n) * |t - s| := by
            rw [show 2 * Real.pi * n * t - 2 * Real.pi * n * s =
                (2 * Real.pi * n) * (t - s) by ring, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))]
          rw [htheta] at hexp
          calc
            |vonMangoldt n| * ‖Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
                Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ))‖
              ≤ |vonMangoldt n| * ((2 * Real.pi * n) * |t - s|) :=
                mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
            _ = |vonMangoldt n| * (2 * Real.pi * n) * |t - s| := by ring
  exact htri.trans hsum

private lemma continuous_expSum (X : ℕ) : Continuous (expSum X) := by
  unfold expSum
  continuity

private lemma quadrature_bound (X N : ℕ) [NeZero N] :
    |(∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
       (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N| ≤ slopeBound X / N := by
  let f : ℝ → ℝ := fun t => ‖expSum X t‖
  let a : ℕ → ℝ := fun j => (j : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hcont_f : Continuous f := (continuous_expSum X).norm
  have hsplit : ∑ j ∈ Finset.range N, ∫ t in (a j)..(a (j + 1)), f t = ∫ t in (0 : ℝ)..1, f t := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := a) (n := N)
      (fun j _ => hcont_f.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    have ha0 : a 0 = 0 := by simp [a]
    have haN : a N = 1 := by simp [a, hN_ne]
    rwa [ha0, haN] at hsum
  have hrhs : (∑ j ∈ Finset.range N, f (a j)) / N =
      ∑ j ∈ Finset.range N, ∫ t in (a j)..(a (j + 1)), f (a j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstep : a (j + 1) - a j = 1 / (N : ℝ) := by
      dsimp [a]
      push_cast
      field_simp [hN_ne]
      ring
    rw [hstep]
    ring
  have hdiff_eq : (∫ t in (0 : ℝ)..1, f t) - (∑ j ∈ Finset.range N, f (a j)) / N =
      ∑ j ∈ Finset.range N, ∫ t in (a j)..(a (j + 1)), (f t - f (a j)) := by
    rw [← hsplit, hrhs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_sub (hcont_f.intervalIntegrable _ _) intervalIntegrable_const]
  rw [show (∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
      (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N =
      ∑ j ∈ Finset.range N, ∫ t in (a j)..(a (j + 1)), (f t - f (a j)) from hdiff_eq]
  have hterm : ∀ j ∈ Finset.range N,
      |∫ t in (a j)..(a (j + 1)), (f t - f (a j))| ≤ slopeBound X / ((N : ℝ) * (N : ℝ)) := by
    intro j _
    have haj : a j ≤ a (j + 1) := by
      dsimp [a]
      exact div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have habs_le : |∫ t in (a j)..(a (j + 1)), (f t - f (a j))| ≤
        ∫ t in (a j)..(a (j + 1)), |f t - f (a j)| :=
      intervalIntegral.abs_integral_le_integral_abs haj
    have hint_abs : IntervalIntegrable (fun t => |f t - f (a j)|) MeasureTheory.volume
        (a j) (a (j + 1)) :=
      (hcont_f.sub continuous_const).abs.intervalIntegrable _ _
    have hmono : (∫ t in (a j)..(a (j + 1)), |f t - f (a j)|) ≤
        ∫ t in (a j)..(a (j + 1)), slopeBound X / N := by
      refine intervalIntegral.integral_mono_on haj hint_abs intervalIntegrable_const fun t ht => ?_
      have hsb_nn : 0 ≤ slopeBound X := Finset.sum_nonneg fun n _ => by positivity
      have hdist : |t - a j| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        have hstep : a (j + 1) - a j = 1 / (N : ℝ) := by
          dsimp [a]; push_cast; field_simp [hN_ne]; ring
        constructor <;> linarith [ht.1, ht.2]
      calc
        |f t - f (a j)| ≤ slopeBound X * |t - a j| := norm_expSum_sub_le X t (a j)
        _ ≤ slopeBound X * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist hsb_nn
        _ = slopeBound X / N := by ring
    have hconst_val : (∫ t in (a j)..(a (j + 1)), slopeBound X / N) =
        slopeBound X / ((N : ℝ) * (N : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hstep : a (j + 1) - a j = 1 / (N : ℝ) := by
        dsimp [a]; push_cast; field_simp [hN_ne]; ring
      rw [hstep]
      ring
    exact habs_le.trans (hmono.trans_eq hconst_val)
  calc
    |∑ j ∈ Finset.range N, ∫ t in (a j)..(a (j + 1)), (f t - f (a j))|
      ≤ ∑ j ∈ Finset.range N, |∫ t in (a j)..(a (j + 1)), (f t - f (a j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, slopeBound X / ((N : ℝ) * (N : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = slopeBound X / N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hN_ne]

end OMA.P_mo_296708

/-- Proof of `OMA.S_mo_296708.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  exact ⟨OMA.P_mo_296708.dft_coefficients_eq X N, OMA.P_mo_296708.quadrature_bound X N⟩
