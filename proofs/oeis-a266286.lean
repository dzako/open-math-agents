import OMAStatements.S_oeis_a266286

open OMA.S_oeis_a266286

/-- `w` repeated `k` times in front of `t`. -/
def blocks (w : List Bool) : ℕ → List Bool → List Bool
  | 0, t => t
  | k + 1, t => w ++ blocks w k t

theorem blocks_end (w : List Bool) (k : ℕ) (t : List Bool) :
    blocks w (k + 1) t = blocks w k (w ++ t) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (w ++ ·) ih

theorem blocks_append (w : List Bool) (k : ℕ) (u v : List Bool) :
    blocks w k u ++ v = blocks w k (u ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks, ih]

theorem scan_blocks {l c : Bool} {w w' : List Bool}
    (h : ∀ t, scan l c (w ++ t) = w' ++ scan l c t) (k : ℕ) (t : List Bool) :
    scan l c (blocks w k t) = blocks w' k (scan l c t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks, h, ih]; rfl

/-- Row `2k + 2` is `(00)^k 00101 (01)^k` and row `2k + 3` is `(11)^k 1101010 (10)^k`. -/
def word0 (k : ℕ) : List Bool :=
  blocks [false, false] k ([false, false, true, false, true] ++ blocks [false, true] k [])

def word1 (k : ℕ) : List Bool :=
  blocks [true, true] k ([true, true, false, true, false, true, false] ++ blocks [true, false] k [])

theorem phase0 (k : ℕ) : scan false false (word0 k ++ [false, false]) = word1 k := by
  rw [word0, blocks_append, List.append_assoc, blocks_append,
    scan_blocks (w' := [true, true]) (fun _ => rfl)]
  show blocks [true, true] k ([true, true, false, true, false] ++
    scan false true (blocks [false, true] k [false, false])) = _
  rw [scan_blocks (w' := [true, false]) (fun _ => rfl)]
  show blocks [true, true] k ([true, true, false, true, false] ++
    blocks [true, false] k ([true, false] ++ [])) = _
  rw [← blocks_end]
  rfl

theorem phase1 (k : ℕ) : scan true true (word1 k ++ [true, true]) = word0 (k + 1) := by
  rw [word1, blocks_append, List.append_assoc, blocks_append,
    scan_blocks (w' := [false, false]) (fun _ => rfl)]
  show blocks [false, false] k ([false, false, false, false, true, false, true] ++
    scan true false (blocks [true, false] k [true, true])) = _
  rw [scan_blocks (w' := [false, true]) (fun _ => rfl), word0, blocks_end, blocks_end]
  rfl

theorem cycle (k : ℕ) :
    (row (2 * k + 2) = word0 k ∧ background (2 * k + 2) = false) ∧
      row (2 * k + 3) = word1 k ∧ background (2 * k + 3) = true := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (2 * k + 3 + 1) = word0 (k + 1) ∧ background (2 * k + 3 + 1) = false :=
      ⟨by rw [row, ih.2.1, ih.2.2]; exact phase1 k, by rw [background, ih.2.2]; rfl⟩
    have h1 : row (2 * k + 3 + 1 + 1) = word1 (k + 1) := by
      rw [row, h0.1, h0.2]; exact phase0 (k + 1)
    have h2 : background (2 * k + 3 + 1 + 1) = true := by rw [background, h0.2]; rfl
    exact ⟨h0, h1, h2⟩

lemma block_count (c : Bool) (w : List Bool) (k : ℕ) (tail : List Bool) :
    (blocks w k tail).count c = k * w.count c + tail.count c := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => rw [blocks, List.count_append, ih, Nat.succ_mul]; omega

lemma rowCount0 (k : ℕ) : (row (2 * k + 2)).count false = 3 * k + 3 := by
  rw [(cycle k).1.1]
  simp [word0, List.count_append, block_count, List.count_cons] <;> omega

lemma value0 (k : ℕ) : (a (2 * k + 2) : ℚ) = 3 + 3 * ((k : ℕ) : ℚ) := by
  change ((row (2 * k + 2)).count false : ℚ) = _
  rw [rowCount0]
  push_cast
  ring

lemma rowCount1 (k : ℕ) : (row (2 * k + 3)).count false = 1 * k + 3 := by
  rw [(cycle k).2.1]
  simp [word1, List.count_append, block_count, List.count_cons] <;> omega

lemma value1 (k : ℕ) : (a (2 * k + 3) : ℚ) = 3 + ((k : ℕ) : ℚ) := by
  change ((row (2 * k + 3)).count false : ℚ) = _
  rw [rowCount1]
  push_cast
  ring


lemma initial0 : a 0 = 0 := by rfl
lemma initial1 : a 1 = 2 := by rfl
lemma initial2 : a 2 = 3 := by rfl
lemma initial3 : a 3 = 3 := by rfl
lemma initial4 : a 4 = 6 := by rfl
lemma initial5 : a 5 = 4 := by rfl

lemma claim1 : ∀ n : ℕ, (a n : ℚ) = (2 * ((-1) ^ n + 2) * (n : ℚ) - 3 * (-1) ^ n + 3) / 4 := by
  intro n
  by_cases small : n < 2
  · interval_cases n <;> norm_num [Nat.odd_iff, Nat.even_iff, Int.toNat, Complex.I_pow_four, Complex.I_pow_three, Complex.I_sq, initial0, initial1] at *
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k + 2 ∨ n = 2 * k + 3 := by
    exact ⟨(n - 2) / 2, by omega⟩
  rcases hk with hk | hk
  · have v0 : (a n : ℚ) = 3 + 3 * ((k : ℕ) : ℚ) := by
      rw [show n = 2 * k + 2 by omega]
      exact value0 k
    have power1 : (-1 : ℚ) ^ n = (1 : ℚ) ^ k * (-1 : ℚ) ^ 2 := by
      rw [show n = 2 * k + 2 by omega, pow_add, pow_mul]
      norm_num
    simp only [v0, power1]
    try rw [hk]
    all_goals
      push_cast
      norm_num [pow_succ, pow_add, pow_mul]
      all_goals try simp only [one_pow]
      all_goals ring
  · have v0 : (a n : ℚ) = 3 + ((k : ℕ) : ℚ) := by
      rw [show n = 2 * k + 3 by omega]
      exact value1 k
    have power1 : (-1 : ℚ) ^ n = (1 : ℚ) ^ k * (-1 : ℚ) ^ 3 := by
      rw [show n = 2 * k + 3 by omega, pow_add, pow_mul]
      norm_num
    simp only [v0, power1]
    try rw [hk]
    all_goals
      push_cast
      norm_num [pow_succ, pow_add, pow_mul]
      all_goals try simp only [one_pow]
      all_goals ring

lemma claim2 : ∀ n : ℕ, 3 < n → (a n : ℤ) = 2 * (a (n - 2) : ℤ) - (a (n - 4) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have : (a (m + 4) : ℚ) = 2 * a (m + 2) - a m := by
    rw [claim1, claim1, claim1]; push_cast; ring
  simpa using (by exact_mod_cast this : (a (m + 4) : ℤ) = 2 * a (m + 2) - a m)

lemma claim3Tail : ∀ n : ℕ, 3 < n → (a n : ℚ) = -(1 * (a (n - 4) : ℚ) + -2 * (a (n - 2) : ℚ)) := by
  intro n hn
  have := claim2 n hn
  have : (a n : ℚ) = 2 * a (n - 2) - a (n - 4) := by exact_mod_cast this
  linarith

open PowerSeries in
lemma claim3 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) = X * (2 + 3 * X - X ^ 2) := by
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  change s * _ = _
  have hd : s * ((1 - X) ^ 2 * (1 + X) ^ 2) = PowerSeries.C (1 : ℚ) * (s * X ^ 0) + PowerSeries.C (-2 : ℚ) * (s * X ^ 2) + PowerSeries.C (1 : ℚ) * (s * X ^ 4) := by norm_num [map_ofNat] <;> ring
  have hn : X * (2 + 3 * X - X ^ 2) = PowerSeries.C (2 : ℚ) * (X ^ 1 : PowerSeries ℚ) + PowerSeries.C (3 : ℚ) * (X ^ 2 : PowerSeries ℚ) + PowerSeries.C (-1 : ℚ) * (X ^ 3 : PowerSeries ℚ) := by norm_num [map_ofNat] <;> ring
  rw [hd, hn]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_X_pow, coeff_mul_X_pow', s, coeff_mk]
  by_cases h : n ≤ 3
  · interval_cases n <;> norm_num [initial0, initial1, initial2, initial3]
  · have hr := claim3Tail n (by omega)
    simp only [if_pos (show 4 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 0 ≤ n by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 3 by omega), Nat.sub_zero]
    linarith

lemma claim4 : ∀ n : ℕ, 6 < n → (a n : ℤ) = (n : ℤ)^2 % (2*(n : ℤ)-3) := by
  intro n hn
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2*k+2 ∨ n = 2*k+3 := by
    exact ⟨(n-2)/2, by omega⟩
  · have h : (a n : ℤ) = 3*k+3 := by
      rw [hk]
      exact_mod_cast (show (a (2*k+2) : ℚ) = 3*k+3 by rw [value0]; ring)
    rw [h, hk]
    push_cast
    have he : (2*(k : ℤ)+2)^2 = (3*k+3) + (k+1) * (2*(2*k+2)-3) := by ring
    rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega
  · have h : (a n : ℤ) = (k : ℤ)+3 := by
      rw [hk]
      exact_mod_cast (show (a (2*k+3) : ℚ) = k+3 by rw [value1]; ring)
    rw [h, hk]
    push_cast
    have he : (2*(k : ℤ)+3)^2 = (k+3) + (k+2) * (2*(2*k+3)-3) := by ring
    rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega

open PowerSeries in
lemma claim5 : PowerSeries.mk (fun n => (a n : ℚ) / n.factorial) =
      PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) *
        (-3 - 2 * X + (PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ)) * (3 + 4 * X)) := by
  let e := exp ℚ
  let f := rescale (-1 : ℚ) e
  let g := rescale (2 : ℚ) e
  have hfg : f * g = e := by
    change rescale (-1 : ℚ) (exp ℚ) * rescale 2 (exp ℚ) = exp ℚ
    rw [exp_mul_exp_eq_exp_add]
    norm_num
  have hr : C (1/4 : ℚ) * f * (-3-2*X+g*(3+4*X)) =
      C (1/4 : ℚ) * (C (-3 : ℚ) * f + C (-2 : ℚ) * (f*X) + C (3 : ℚ) * e + C (4 : ℚ) * (e*X)) := by
    conv_rhs => rw [← hfg]
    norm_num [map_ofNat] <;> ring
  change mk _ = C (1/4 : ℚ) * f * (-3-2*X+g*(3+4*X))
  rw [hr]
  ext n
  cases n with
  | zero =>
    have h0 : constantCoeff f = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [f, e, coeff_rescale, coeff_exp]
      norm_num
    norm_num [coeff_C_mul, e, a, row, h0]
  | succ n =>
    simp only [coeff_mk, coeff_C_mul, map_add, coeff_succ_mul_X, f, e, coeff_rescale, coeff_exp]
    rw [claim1 (n+1), Nat.factorial_succ, pow_succ]
    push_cast
    field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266286.main := by
  exact ⟨claim1, claim2, claim3, claim4, claim5⟩
