import OMAStatements.S_mo_207654
import Mathlib

namespace MO207654

open OMA.S_mo_207654

theorem fac_succ (m : ℕ) : fac (m + 1) = fac m * ((m : ℝ) + 1) := by
  unfold fac; push_cast [Nat.factorial_succ]; ring

theorem fac_pos (m : ℕ) : 0 < fac m := by unfold fac; exact_mod_cast Nat.factorial_pos m

theorem rising_succ (x : ℝ) (n : ℕ) : rising x (n + 1) = rising x n * (x + n) := by
  unfold rising; rw [Finset.prod_range_succ]

theorem rising_zero (x : ℝ) : rising x 0 = 1 := by simp [rising]

theorem rising_shift (x : ℝ) (n : ℕ) : rising x (n + 1) = x * rising (x + 1) n := by
  unfold rising
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · apply Finset.prod_congr rfl; intro j _; push_cast; ring

theorem rising_one (n : ℕ) : rising 1 n = fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih => rw [rising_succ, ih, fac_succ]; ring

theorem rising_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  unfold rising
  apply Finset.prod_pos; intro j _; positivity

theorem rising_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    0 ≤ rising x n ∧ rising x n ≤ fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, fac_succ]
    have h1 : 0 ≤ x + n := by positivity
    have h2 : x + n ≤ (n : ℝ) + 1 := by linarith
    exact ⟨mul_nonneg ih.1 h1, mul_le_mul ih.2 h2 h1 (fac_pos n).le⟩

/-- coefficient bound -/
theorem coeff_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    |coeff r (1 - r) (1 / 2) 1 1 n| ≤ 1 := by
  unfold coeff
  rw [rising_one]
  obtain ⟨a0, a1⟩ := rising_le r hr0 hr1 n
  obtain ⟨b0, b1⟩ := rising_le (1 - r) (by linarith) (by linarith) n
  obtain ⟨c0, c1⟩ := rising_le (1 / 2) (by norm_num) (by norm_num) n
  have hf := fac_pos n
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  calc rising r n * rising (1 - r) n * rising (1 / 2) n ≤ fac n * fac n * fac n := by
        apply mul_le_mul (mul_le_mul a1 b1 b0 hf.le) c1 c0 (by positivity)

theorem shift_id (r z : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (coeff r (1 - r) (1 / 2) 1 1 (n + 1) * z ^ (n + 1)) =
      (z * (r * (1 - r) * (1 / 2))) * (coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n) := by
  unfold coeff
  rw [rising_shift r, rising_shift (1 - r), rising_shift (1 / 2), rising_shift 1, fac_succ]
  have e1 : (1 - r) + 1 = 2 - r := by ring
  have e2 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  have e3 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [e1, e2, e3]
  have h2 := rising_pos 2 (by norm_num) n
  have hf := fac_pos n
  push_cast
  field_simp
  ring

theorem gen (r sc Cc AA BB : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hC : Cc < 0) (hsc : sc ≠ 0)
    (hz : |sc / Cc| < 1) (FR : ℕ → ℝ)
    (hFR : ∀ n, FR n = sc ^ n * (rising r n * rising (1 - r) n * rising (1 / 2) n) / fac n ^ 3) :
    HasSum (fun n : ℕ => FR n * (1 / Cc) ^ n * (AA * n + BB) / Real.sqrt (-Cc))
      ((BB * hypergeom r (1 - r) (1 / 2) 1 1 (sc / Cc) +
        (AA * (sc * r * (1 - r) * (1 / 2)) / Cc) *
          hypergeom (r + 1) (2 - r) (3 / 2) 2 2 (sc / Cc)) / Real.sqrt (-Cc)) := by
  set z := sc / Cc with hzdef
  set c : ℕ → ℝ := fun n => coeff r (1 - r) (1 / 2) 1 1 n with hc
  have hterm : ∀ n, FR n * (1 / Cc) ^ n = c n * z ^ n := by
    intro n
    rw [hFR, hc, hzdef]
    simp only [coeff, rising_one]
    have hf := fac_pos n
    have hC0 : Cc ≠ 0 := hC.ne
    have hCn : Cc ^ n ≠ 0 := pow_ne_zero n hC0
    have hfn : fac n ≠ 0 := hf.ne'
    simp only [div_pow, one_pow]
    field_simp
    try ring
  have hzn : ‖z‖ < 1 := by rw [Real.norm_eq_abs]; exact hz
  have hs1 : Summable (fun n => c n * z ^ n) := by
    apply Summable.of_norm_bounded (g := fun n => ‖z‖ ^ n) (summable_geometric_of_lt_one (norm_nonneg _) hzn)
    intro n
    rw [norm_mul, norm_pow]
    have := coeff_bound r hr0.le hr1.le n
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) this
  have hs2 : Summable (fun n : ℕ => (n : ℝ) * (c n * z ^ n)) := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ 1 * ‖z‖ ^ n)
    · exact summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [norm_norm]; exact hzn)
    intro n
    rw [norm_mul, norm_mul, norm_pow, pow_one, Real.norm_natCast]
    have := coeff_bound r hr0.le hr1.le n
    rw [Real.norm_eq_abs]
    have : |c n| * ‖z‖ ^ n ≤ ‖z‖ ^ n := mul_le_of_le_one_left (by positivity) this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hz0 : z ≠ 0 := div_ne_zero hsc hC.ne
  set K := z * (r * (1 - r) * (1 / 2)) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    have : (1 - r) ≠ 0 := by linarith
    have : r ≠ 0 := hr0.ne'
    positivity
  have hshift : ∀ m : ℕ, (fun n : ℕ => (n : ℝ) * (c n * z ^ n)) (m + 1) =
      K * (coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m) := by
    intro m
    have := shift_id r z m
    push_cast at this ⊢
    rw [hc, hK]
    exact this
  have hs3 : Summable (fun m => coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m) := by
    have h := (summable_nat_add_iff 1).mpr hs2
    simp only [hshift] at h
    exact (summable_mul_left_iff hK0).mp h
  have hF2 : HasSum (fun m => coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m)
      (hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := hs3.hasSum
  have hF1 : HasSum (fun n => c n * z ^ n) (hypergeom r (1 - r) (1 / 2) 1 1 z) := hs1.hasSum
  have hN : HasSum (fun n : ℕ => (n : ℝ) * (c n * z ^ n)) (K * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    simp only [hshift]
    exact hF2.mul_left K
  have := ((hF1.mul_left BB).add (hN.mul_left AA)).div_const (Real.sqrt (-Cc))
  have e1 : (fun n : ℕ => FR n * (1 / Cc) ^ n * (AA * n + BB) / Real.sqrt (-Cc)) =
      fun i : ℕ => (BB * (c i * z ^ i) + AA * ((i : ℝ) * (c i * z ^ i))) / Real.sqrt (-Cc) := by
    funext n
    rw [show FR n * (1 / Cc) ^ n * (AA * n + BB) = (FR n * (1 / Cc) ^ n) * (AA * n + BB) by ring, hterm]
    ring
  have e2 : (BB * hypergeom r (1 - r) (1 / 2) 1 1 z +
        AA * (sc * r * (1 - r) * (1 / 2)) / Cc * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) / Real.sqrt (-Cc) =
      (BB * hypergeom r (1 - r) (1 / 2) 1 1 z + AA * (K * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z)) /
        Real.sqrt (-Cc) := by
    rw [hK, hzdef]
    ring
  rw [e1, e2]
  exact this

theorem core0 (n : ℕ) : fac (6 * n) = fac (3 * n) * 1728 ^ n *
    (rising (1 / 6) n * rising (5 / 6) n * rising (1 / 2) n) := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 6 * (n + 1) = 6 * n + 1 + 1 + 1 + 1 + 1 + 1 by ring,
      show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [fac_succ]
    rw [ih, rising_succ, rising_succ, rising_succ]
    push_cast
    ring

theorem core1 (n : ℕ) : fac (4 * n) = fac n * 256 ^ n *
    (rising (1 / 4) n * rising (3 / 4) n * rising (1 / 2) n) := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    simp only [fac_succ]
    rw [ih, rising_succ, rising_succ, rising_succ]
    push_cast
    ring

theorem core2 (n : ℕ) : fac (2 * n) * fac (3 * n) = fac n ^ 2 * 108 ^ n *
    (rising (1 / 3) n * rising (2 / 3) n * rising (1 / 2) n) := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [fac_succ]
    rw [rising_succ, rising_succ, rising_succ]
    push_cast
    linear_combination ((2 * (n : ℝ) + 1) * (2 * n + 2) * (3 * n + 1) * (3 * n + 2) * (3 * n + 3)) * ih

theorem core3 (n : ℕ) : fac (2 * n) ^ 3 = fac n ^ 3 * 64 ^ n *
    (rising (1 / 2) n * rising (1 / 2) n * rising (1 / 2) n) := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [fac_succ]
    rw [rising_succ]
    have e : ((fac (2 * n) * (↑(2 * n) + 1)) * (↑(2 * n + 1) + 1)) ^ 3 =
        fac (2 * n) ^ 3 * ((↑(2 * n) + 1) * (↑(2 * n + 1) + 1)) ^ 3 := by ring
    rw [e, ih]
    push_cast
    ring

end MO207654

open OMA.S_mo_207654 in
theorem OMA.solution : type_of% @OMA.S_mo_207654.main := by
  have h0 : ∀ n, factorialRatio 0 n = scale 0 ^ n *
      (rising (alpha 0) n * rising (1 - alpha 0) n * rising (1 / 2) n) / fac n ^ 3 := by
    intro n
    have hf := MO207654.fac_pos n
    have h3 := MO207654.fac_pos (3 * n)
    simp only [factorialRatio, scale, alpha, Matrix.cons_val_zero]
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, MO207654.core0]
    field_simp
  have h1 : ∀ n, factorialRatio 1 n = scale 1 ^ n *
      (rising (alpha 1) n * rising (1 - alpha 1) n * rising (1 / 2) n) / fac n ^ 3 := by
    intro n
    have hf := MO207654.fac_pos n
    simp only [factorialRatio, scale, alpha, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, MO207654.core1]
    field_simp
  have h2 : ∀ n, factorialRatio 2 n = scale 2 ^ n *
      (rising (alpha 2) n * rising (1 - alpha 2) n * rising (1 / 2) n) / fac n ^ 3 := by
    intro n
    have hf := MO207654.fac_pos n
    simp only [factorialRatio, scale, alpha]
    simp
    rw [show (1 : ℝ) - 3⁻¹ = 2 / 3 by norm_num]
    rw [MO207654.core2]
    field_simp
  have h3 : ∀ n, factorialRatio 3 n = scale 3 ^ n *
      (rising (alpha 3) n * rising (1 - alpha 3) n * rising (1 / 2) n) / fac n ^ 3 := by
    intro n
    have hf := MO207654.fac_pos n
    simp only [factorialRatio, scale, alpha]
    simp
    rw [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num]
    rw [MO207654.core3]
    field_simp
  intro i
  fin_cases i
  · exact MO207654.gen (alpha 0) (scale 0) (C 0) (A 0) (B 0) (by norm_num [alpha]) (by norm_num [alpha])
      (by norm_num [C]) (by norm_num [scale]) (by norm_num [scale, C, abs_div]) _ h0
  · exact MO207654.gen (alpha 1) (scale 1) (C 1) (A 1) (B 1) (by norm_num [alpha]) (by norm_num [alpha])
      (by norm_num [C]) (by norm_num [scale]) (by norm_num [scale, C, abs_div]) _ h1
  · have a3 : alpha 2 = 1 / 3 := rfl
    have s3 : scale 2 = 108 := rfl
    have c3 : C 2 = -300 ^ 3 := rfl
    exact MO207654.gen (alpha 2) (scale 2) (C 2) (A 2) (B 2) (by rw [a3]; norm_num) (by rw [a3]; norm_num)
      (by rw [c3]; norm_num) (by rw [s3]; norm_num) (by rw [s3, c3]; norm_num [abs_div]) _ h2
  · have a3 : alpha 3 = 1 / 2 := rfl
    have s3 : scale 3 = 64 := rfl
    have c3 : C 3 = -2 ^ 9 := rfl
    exact MO207654.gen (alpha 3) (scale 3) (C 3) (A 3) (B 3) (by rw [a3]; norm_num) (by rw [a3]; norm_num)
      (by rw [c3]; norm_num) (by rw [s3]; norm_num) (by rw [s3, c3]; norm_num [abs_div]) _ h3
