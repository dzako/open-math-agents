import OMAReductions.R_three_consecutive_integral_fibonacci_means_R2

/- The Fibonacci matrix and conjugate calculations follow the R1 branch.
Quadratic reciprocity identifies the Frobenius action. For odd q, comparing
q to p in the exponent reduces both cases to unsigned Fibonacci indices. -/

private def fibMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, 1; 1, 0]

private theorem fib_matrix_entry (p n : ℕ) :
    ((fibMatrix p) ^ n) 0 0 = (n + 1).fib ∧ ((fibMatrix p) ^ n) 1 0 = n.fib := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨top, bottom⟩
    rw [pow_succ']
    constructor
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      change 1 * (fibMatrix p ^ n) 0 0 + 1 * (fibMatrix p ^ n) 1 0 = (n + 2).fib
      rw [one_mul, one_mul, top, bottom, Nat.fib_add_two, Nat.cast_add]
      exact add_comm ..
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      change 1 * (fibMatrix p ^ n) 0 0 + 0 * (fibMatrix p ^ n) 1 0 = (n + 1).fib
      simpa only [one_mul, zero_mul, add_zero] using top

private theorem frob_five {p : ℕ} (hp : p.Prime) (large : 7 ≤ p) :
    fibMatrix p ^ p = if p % 5 = 1 ∨ p % 5 = 4 then fibMatrix p else 1 - fibMatrix p := by
  have podd : p ≠ 2 := by omega
  let : Fact p.Prime := ⟨hp⟩
  let A := fibMatrix p
  let J := (2 : ZMod p) • A - 1
  let w := p
  have oddw : Odd w := hp.odd_of_ne_two podd
  obtain ⟨t, odd⟩ := oddw
  have wt : w = 2 * t + 1 := by simpa [w, two_mul] using odd
  let c : ZMod p := 5 ^ t
  have sq : J ^ 2 = (5 : ZMod p) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, J, A, fibMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have Jw : J ^ w = c • J := by
    rw [wt, pow_succ, pow_mul, sq, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have frobenius : (2 : ZMod p) • A ^ w = 1 + c • J := by
    have shift : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J = (2 : ZMod p) • A := by
      dsimp [J]
      abel
    have h := add_pow_char_of_commute p (Commute.one_left J)
    have two : (2 : ZMod p) ^ w = 2 := ZMod.pow_card _
    rw [shift, smul_pow, one_pow] at h
    change (2 : ZMod p) ^ w • A ^ w = 1 + J ^ w at h
    rwa [two, Jw] at h
  have two : (2 : ZMod p) ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    omega
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have le : c = (legendreSym 5 p : ZMod p) := by
    have eq := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p)
      (by decide) podd
    rw [← eq, legendreSym.eq_pow]
    have ht : p / 2 = t := by dsimp [w] at wt; omega
    rw [ht]
    norm_num [c]
  rw [legendreSym.mod 5 p] at le
  have nonzero : p % 5 ≠ 0 := by
    intro h
    have d := Nat.dvd_iff_mod_eq_zero.mpr h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp d
    omega
  split
  · next h =>
      have good : c = 1 := by
        rcases h with h | h
        · rw [show (p : ℤ) % (5 : ℕ) = 1 by omega, show legendreSym 5 1 = 1 by norm_num,
            Int.cast_one] at le
          exact le
        · rw [show (p : ℤ) % (5 : ℕ) = 4 by omega, show legendreSym 5 4 = 1 by norm_num,
            Int.cast_one] at le
          exact le
      apply smul_right_injective _ two
      change (2 : ZMod p) • A ^ w = (2 : ZMod p) • A
      rw [frobenius, good, one_smul]
      dsimp [J]
      abel
  · next h =>
      have good : c = -1 := by
        rcases (show p % 5 = 2 ∨ p % 5 = 3 by omega) with hh | hh
        · rw [show (p : ℤ) % (5 : ℕ) = 2 by omega, show legendreSym 5 2 = -1 by norm_num,
            Int.cast_neg, Int.cast_one] at le
          exact le
        · rw [show (p : ℤ) % (5 : ℕ) = 3 by omega, show legendreSym 5 3 = -1 by norm_num,
            Int.cast_neg, Int.cast_one] at le
          exact le
      apply smul_right_injective _ two
      change (2 : ZMod p) • A ^ w = (2 : ZMod p) • (1 - A)
      rw [frobenius, good, neg_smul, one_smul, smul_sub]
      dsimp [J]
      rw [two_smul (ZMod p) (1 : Matrix (Fin 2) (Fin 2) (ZMod p))]
      abel

private theorem mul_conj (p : ℕ) : (1 - fibMatrix p) * fibMatrix p = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fibMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem conjugate_entry (p v : ℕ) :
    let B := 1 - fibMatrix p
    (B ^ (v + 1)) 0 0 = v.fib ∧ (B ^ (v + 1)) 1 0 = - ((v + 1).fib : ZMod p) := by
  intro B
  have b00 : B 0 0 = 0 := by simp [B, fibMatrix]
  have b01 : B 0 1 = -1 := by simp [B, fibMatrix]
  have b10 : B 1 0 = -1 := by simp [B, fibMatrix]
  have b11 : B 1 1 = 1 := by simp [B, fibMatrix]
  induction v with
  | zero => simp [b00, b10]
  | succ v ih =>
    obtain ⟨top,bot⟩ := ih
    rw [pow_succ' B (v + 1)]
    constructor
    · rw [Matrix.mul_apply, Fin.sum_univ_two, b00, b01, bot]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, b10, b11, top, bot, Nat.fib_add_two, Nat.cast_add]
      ring

private theorem forward (p d : ℕ) :
    let A := fibMatrix p
    (A * A ^ d * A) 0 0 = ((d+3).fib : ZMod p) := by
  intro A
  rw [← pow_succ', ← pow_succ]
  exact (fib_matrix_entry p (d+2)).1

private theorem backward (p d : ℕ) (even : Even d) :
    let A := fibMatrix p
    let B := 1 - A
    (A * B ^ d * A) 0 0 = (((d-3)+(3-d)).fib : ZMod p) := by
  intro A B
  have ba : B*A = -1 := mul_conj p
  have ab : A*B = -1 := by rw [← ba]; dsimp [B]; noncomm_ring
  by_cases small : d < 3
  · obtain ⟨t, ht⟩ := even
    rcases (show d = 0 ∨ d = 2 by omega) with rfl | rfl
    · simp only [pow_zero, mul_one]
      rw [← pow_two]
      exact (fib_matrix_entry p 2).1
    · rw [pow_two, ← mul_assoc, ab, mul_assoc, ba]
      simp
  obtain ⟨v, eq⟩ : ∃ v, d = v+3 := ⟨d-3, by omega⟩
  rw [show (d-3)+(3-d) = v by omega, eq, pow_succ' B (v+2), ← mul_assoc, ab,
    pow_succ B (v+1), mul_assoc, mul_assoc, ba, mul_neg_one, neg_one_mul, neg_neg]
  exact (conjugate_entry p v).1

private theorem step_back {R : Type} [Ring R] {U V A : R}
    {p q d : ℕ} (up : U^p = A) (uv : U*V = -1) (vu : V*U = -1)
    (diff : p = q+d) (even : Even d) :
    U^q = A * V^d := by
  have pair : U^d * V^d = 1 := by
    have commute : Commute U V := uv.trans vu.symm
    rw [← commute.mul_pow, uv, even.neg_one_pow]
  rw [← up, diff, pow_add, mul_assoc, pair, mul_one]

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R2.H1 := by
  intro p q prime size odd d
  let : Fact p.Prime := ⟨prime⟩
  let A := fibMatrix p
  let B := 1 - A
  have ba : B*A = -1 := mul_conj p
  have ab : A*B = -1 := by rw [← ba]; dsimp [B]; noncomm_ring
  have even : Even d := by
    obtain ⟨i, hi⟩ := prime.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := odd
    dsimp [d]
    exact ⟨((q-p)+(p-q))/2, by omega⟩
  have e : ((p*q+2).fib : ZMod p) = ((A^p)^q * A) 0 0 := by
    rw [← pow_mul, ← pow_succ]
    exact (fib_matrix_entry p (p*q+1)).1.symm
  have f := frob_five prime size
  change A ^ p = if p % 5 = 1 ∨ p % 5 = 4 then A else B at f
  rw [e]
  by_cases split : p % 5 = 1 ∨ p % 5 = 4
  · rw [if_pos split] at f
    rw [f]
    by_cases h : p ≤ q
    · rw [if_pos (iff_of_true split h)]
      have eq : A^q = A*A^d := by
        calc
          A^q = A^(p+d) := by rw [show p+d=q by dsimp [d]; omega]
          _ = A*A^d := by rw [pow_add, f]
      rw [eq]
      exact forward p d
    · rw [if_neg (fun eq => h (eq.mp split)),
        step_back f ab ba (show p=q+d by dsimp [d]; omega) even]
      exact backward p d even
  · rw [if_neg split] at f
    have g : B^p = A := by
      have eq := add_pow_char_of_commute p (Commute.one_left (-A))
      have op := prime.odd_of_ne_two (by omega)
      dsimp [B]
      rw [sub_eq_add_neg, eq, one_pow, op.neg_pow, f]
      dsimp [B]
      abel
    rw [f]
    by_cases h : p ≤ q
    · rw [if_neg (fun eq => split (eq.mpr h))]
      have eq : B^q = A*B^d := by
        rw [← g, ← pow_add, show p+d=q by dsimp [d]; omega]
      rw [eq]
      exact backward p d even
    · rw [if_pos (iff_of_false split h),
        step_back g ba ab (show p=q+d by dsimp [d]; omega) even]
      exact forward p d
