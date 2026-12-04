import OMAStatements.S_oeis_a000254
import Mathlib

-- Credit: @ivillar, original solution.

namespace A000254Aux

open OMA.S_oeis_a000254

private theorem pair_dvd_factorial {x y n : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ n) :
    x * y ∣ n.factorial := by
  cases y with
  | zero => omega
  | succ y =>
    apply dvd_trans _ (Nat.factorial_dvd_factorial hy)
    rw [Nat.factorial_succ, mul_comm x]
    exact mul_dvd_mul_left _ (Nat.dvd_factorial hx (by omega))

private theorem composite_dvd {n : ℕ} (hn : 2 ≤ n) (h4 : n ≠ 4) (hp : ¬ n.Prime) :
    n ∣ (n - 1).factorial := by
  obtain ⟨x, ⟨y, rfl⟩, hx, hxn⟩ := Nat.exists_dvd_of_not_prime2 hn hp
  have hy : 2 ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
    omega
  rcases lt_trichotomy x y with h | rfl | h
  · exact pair_dvd_factorial (by omega) h (by
      have := Nat.mul_le_mul_right y hx
      omega)
  · have hx3 : 3 ≤ x := by
      by_contra! h
      obtain rfl : x = 2 := by omega
      exact h4 rfl
    apply dvd_trans (show x * x ∣ x * (2 * x) from ⟨2, by ring⟩)
    apply pair_dvd_factorial (by omega) (by omega)
    have := Nat.mul_le_mul_right x hx3
    omega
  · rw [mul_comm x y]
    exact pair_dvd_factorial (by omega) h (by
      have := Nat.mul_le_mul_right x hy
      omega)

private theorem a_succ (n : ℕ) : a (n + 1) = (n + 1) * a n + n.factorial := rfl

private theorem cast_factorial {n : ℕ} (hn : 2 ≤ n) (h4 : n ≠ 4) :
    ((n - 1).factorial : ZMod n) = if n.Prime then -1 else 0 := by
  by_cases hp : n.Prime
  · have : Fact n.Prime := ⟨hp⟩
    simpa only [if_pos hp] using ZMod.wilsons_lemma n
  · rw [if_neg hp, ZMod.natCast_eq_zero_iff]
    exact composite_dvd hn h4 hp

private theorem cast_a {n : ℕ} (hn : 2 ≤ n) (h4 : n ≠ 4) :
    (a n : ZMod n) = if n.Prime then -1 else 0 := by
  rw [← cast_factorial hn h4]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
    Nat.add_sub_cancel]

private theorem mod_of_cast {n x r : ℕ} (hr : r < n) (h : (x : ZMod n) = r) :
    x % n = r :=
  ((ZMod.natCast_eq_natCast_iff' x r n).mp h).trans (Nat.mod_eq_of_lt hr)

private theorem first (n : ℕ) (hn : 2 ≤ n) (h4 : n ≠ 4) :
    (n.Prime → a n % n = n - 1) ∧ (¬ n.Prime → a n % n = 0) := by
  constructor <;> intro hp <;> apply mod_of_cast (by omega)
  · rw [cast_a hn h4, if_pos hp, Nat.cast_sub (by omega : 1 ≤ n),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  · rw [cast_a hn h4, if_neg hp, Nat.cast_zero]

private theorem remaining (n : ℕ) (hn : 3 ≤ n) :
    ((n.Prime → a (n + 1) ^ 2 - a n ^ 2 ≡ 4 * n [MOD n ^ 2]) ∧
      (¬ n.Prime → (a (n + 1) ^ 2 - a n ^ 2) % n ^ 2 = 0)) ∧
    ((n.Prime → (a (n + 1) ^ 3 - a n ^ 2) % n = n - 2) ∧
      (¬ n.Prime → (a (n + 1) ^ 3 - a n ^ 2) % n = 0)) ∧
    ((n.Prime → (a n ^ 2 + a (n + 1) ^ 2) % n = 2) ∧
      (¬ n.Prime → (a n ^ 2 + a (n + 1) ^ 2) % n = 0)) := by
  by_cases h4 : n = 4
  · subst n
    norm_num [a, Nat.factorial, Nat.ModEq]
  let r : ZMod n := if n.Prime then -1 else 0
  let F := (n - 1).factorial
  have hf : (F : ZMod n) = r := cast_factorial (by omega) h4
  have ha : (a n : ZMod n) = r := cast_a (by omega) h4
  have step : a (n + 1) = a n + n * (a n + F) := by
    dsimp only [F]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [a_succ, Nat.factorial_succ, Nat.add_sub_cancel]
    ring
  have hb : (a (n + 1) : ZMod n) = r := by
    rw [step, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ha]
  have bound : a n ^ 2 ≤ a (n + 1) ^ 3 := by
    apply (Nat.pow_le_pow_left (by omega : a n ≤ a (n + 1)) 2).trans
    apply Nat.pow_le_pow_right _ (by decide)
    rw [a_succ]
    have := Nat.factorial_pos n
    omega
  let cofactor := (a n + F) * (a (n + 1) + a n)
  have diff : a (n + 1) ^ 2 - a n ^ 2 = n * cofactor := by
    have h : a (n + 1) ^ 2 = a n ^ 2 + n * cofactor := by
      dsimp only [cofactor]
      conv_lhs => rw [step]
      conv_rhs => rw [step]
      ring
    omega
  have hcof : (cofactor : ZMod n) = (r + r) * (r + r) := by
    dsimp only [cofactor]
    push_cast
    rw [ha, hb, hf]
  have hcube : ((a (n + 1) ^ 3 - a n ^ 2 : ℕ) : ZMod n) = r ^ 3 - r ^ 2 := by
    rw [Nat.cast_sub bound, Nat.cast_pow, Nat.cast_pow, ha, hb]
  have hsum : ((a n ^ 2 + a (n + 1) ^ 2 : ℕ) : ZMod n) = r ^ 2 + r ^ 2 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, ha, hb]
  have e2 : a (n + 1) ^ 2 - a n ^ 2 ≡ n * (if n.Prime then 4 else 0) [MOD n ^ 2] := by
    rw [diff, sq]
    apply Nat.ModEq.mul_left'
    rw [← ZMod.natCast_eq_natCast_iff, hcof]
    by_cases hp : n.Prime <;> simp only [r, hp, if_true, if_false, Nat.cast_ofNat, Nat.cast_zero] <;> ring
  have e3 : (a (n + 1) ^ 3 - a n ^ 2) % n = if n.Prime then n - 2 else 0 := by
    apply mod_of_cast (by split <;> omega)
    rw [hcube]
    by_cases hp : n.Prime
    · rw [if_pos hp, Nat.cast_sub (by omega : 2 ≤ n), ZMod.natCast_self]
      simp only [r, hp, if_true, Nat.cast_ofNat]
      ring
    · simp [r, hp]
  have e4 : (a n ^ 2 + a (n + 1) ^ 2) % n = if n.Prime then 2 else 0 := by
    apply mod_of_cast (by split <;> omega)
    rw [hsum]
    by_cases hp : n.Prime <;> simp only [r, hp, if_true, if_false, Nat.cast_ofNat, Nat.cast_zero] <;> ring
  exact ⟨⟨fun hp => by simpa [hp, mul_comm n 4] using e2,
      fun hp => by simpa [Nat.ModEq, hp] using e2⟩,
    ⟨fun hp => by simpa [hp] using e3, fun hp => by simpa [hp] using e3⟩,
    ⟨fun hp => by simpa [hp] using e4, fun hp => by simpa [hp] using e4⟩⟩

end A000254Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a000254.main :=
  ⟨A000254Aux.first, fun n hn => (A000254Aux.remaining n hn).1,
    fun n hn => (A000254Aux.remaining n hn).2.1,
    fun n hn => (A000254Aux.remaining n hn).2.2⟩
