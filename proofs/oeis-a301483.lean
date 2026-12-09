import OMAStatements.S_oeis_a301483

namespace OMA.A301483
open OMA.S_oeis_a301483 PowerSeries

def b : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 11
  | n + 4 => 3 * b (n + 3) + 3 * b (n + 2) + b (n + 1) - 1

lemma key (c : ℝ) (h0 : 0 < c) (hc : c ^ 3 = 2) (n : ℕ) :
    ⌊(b (n + 1) : ℝ) / (c - 1)⌋ = b (n + 2) := by
  have l : 12599 / 10000 < c := by nlinarith [sq_nonneg (c - 12599 / 10000)]
  have u : c < 126 / 100 := by nlinarith [sq_nonneg (c - 126 / 100)]
  set g : ℕ → ℝ := fun n => (c ^ 2 + c + 1) * b (n + 1) - b (n + 2) - (c ^ 2 + c) / 6 with hg
  have gr (n : ℕ) : g (n + 1 + 1) = (2 - c - c ^ 2) * g (n + 1) - (c - 1) * g n := by
    simp only [hg, show b (n + 1 + 1 + 2) = 3 * b (n + 3) + 3 * b (n + 2) + b (n + 1) - 1 from rfl]
    push_cast
    linear_combination ((c + 2) * (b (n + 2) : ℝ) + b (n + 1) - (c + 3) / 6) * hc
  set N : ℕ → ℝ := fun n => g (n + 1) ^ 2 - (2 - c - c ^ 2) * g n * g (n + 1) + (c - 1) * g n ^ 2
    with hN
  have Nr (n : ℕ) : N n = (c - 1) ^ n * N 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_right_comm, ← ih]; simp only [hN, gr]; ring
  have N0 : N 0 = 7 / 6 * c ^ 2 + 1 / 6 * c - 2 := by
    simp [hN, hg, b]
    linear_combination ((-15) + (-5 / 4) * c + (70 / 9) * c ^ 2 + (85 / 36) * c ^ 3) * hc
  have hs (m : ℕ) : (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * g m ^ 2 ≤ N m := by
    have := sq_nonneg (g (m + 1) - (2 - c - c ^ 2) * g m / 2)
    simp only [hN]
    linear_combination this + (g m ^ 2 * (c + 2) / 4) * hc
  have hb : g n ^ 2 < ((c ^ 2 + c) / 6) ^ 2 := by
    cases n with
    | zero => simp [hg, b]; nlinarith
    | succ m =>
      have h := hs (m + 1)
      rw [Nr, N0] at h
      have q : 0 < 13 / 12 * c ^ 2 + 53 / 24 * c - 9 / 2 := by nlinarith
      have : (c - 1) * (7 / 6 * c ^ 2 + 1 / 6 * c - 2) <
          (3 / 4 * c ^ 2 + 3 / 2 * c - 3) * ((c ^ 2 + c) / 6) ^ 2 := by
        linear_combination q - ((-5 / 4) + (1 / 48) * c + (1 / 12) * c ^ 2 + (1 / 48) * c ^ 3) * hc
      have p : (c - 1) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      rw [pow_succ (c - 1) m] at h
      have := mul_nonneg (sub_nonneg.2 p) (mul_nonneg (by linarith : 0 ≤ c - 1)
        (by nlinarith : 0 ≤ 7 / 6 * c ^ 2 + 1 / 6 * c - 2))
      exact lt_of_mul_lt_mul_left (by linarith) (by nlinarith : 0 ≤ 3 / 4 * c ^ 2 + 3 / 2 * c - 3)
  have := abs_lt_of_sq_lt_sq' hb (by positivity)
  rw [show (b (n + 1) : ℝ) / (c - 1) = (c ^ 2 + c + 1) * b (n + 1) by
    field_simp [show c - 1 ≠ 0 by linarith]; linear_combination (-(b (n + 1) : ℝ)) * hc,
    Int.floor_eq_iff]
  simp only [hg] at this
  have : c ^ 2 + c < 3 := by nlinarith
  constructor <;> linarith

lemma ab : a = b := by
  have hc : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 | 1 => rfl
  | n + 2 =>
    show ⌊(a (n + 1) : ℝ) / _⌋ = _
    rw [ih _ (by omega), key _ (by positivity) hc]

end OMA.A301483

open OMA.A301483 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a301483.main := by
  rw [ab]
  have r (n : ℕ) (h : 4 < n) : b n = 4 * b (n - 1) - 2 * b (n - 3) - b (n - 4) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [b]
    ring
  refine ⟨?_, r⟩
  ext n
  rw [show ((1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) : ℤ⟦X⟧) = 1 - C 4 * X ^ 1 + C 2 * X ^ 3 + X ^ 4 by
    simp only [map_ofNat]; ring, show (X * (1 - X - X ^ 2) : ℤ⟦X⟧) = X ^ 1 - X ^ 2 - X ^ 3 by ring]
  simp only [add_mul, sub_mul, mul_assoc, one_mul, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
    coeff_mk, coeff_X_pow]
  rcases lt_or_ge n 5 with h | h
  · obtain rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    all_goals rfl
  · have := r n h
    simp [show 1 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega]
    linarith
