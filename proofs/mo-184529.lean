import OMAStatements.S_mo_184529
import Mathlib
/-! # Coding for channels with concentrated error
https://mathoverflow.net/questions/184529

Strict lower/upper density inequalities are expressed via arbitrarily late prefix counts with a fixed positive margin. The target is decoded upper error density strictly below one half (in particular necessary for asymptotically error-free transmission).
-/

namespace X184
open OMA.S_mo_184529

theorem errors_le (x y : Stream) (n : ℕ) : errors x y n ≤ n := by
  induction n with
  | zero => simp [errors]
  | succ n ih => simp only [errors]; split_ifs <;> omega

theorem errors_eq_block (x y : Stream) (m : ℕ) :
    ∀ n, m ≤ n → (∀ i, m ≤ i → i < n → x i = y i) → errors x y n = errors x y m := by
  intro n
  induction n with
  | zero => intro hn _; have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro hn h
    rcases Nat.eq_or_lt_of_le hn with h1 | h1
    · rw [h1]
    · simp only [errors]
      rw [if_pos (h n (by omega) (by omega)), ih (by omega) (fun i h2 h3 => h i h2 (by omega))]
      rfl

theorem errors_ne_block (x y : Stream) (m : ℕ) :
    ∀ n, m ≤ n → (∀ i, m ≤ i → i < n → x i ≠ y i) → errors x y n = errors x y m + (n - m) := by
  intro n
  induction n with
  | zero => intro hn _; have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro hn h
    rcases Nat.eq_or_lt_of_le hn with h1 | h1
    · rw [h1]; simp
    · simp only [errors]
      rw [if_neg (h n (by omega) (by omega)), ih (by omega) (fun i h2 h3 => h i h2 (by omega))]
      omega

theorem log_block (k i : ℕ) (h1 : 10 ^ k ≤ i) (h2 : i < 10 ^ (k + 1)) : Nat.log 10 i = k :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem low (x r : Stream) (k : ℕ) (h : ∀ i, 10 ^ k ≤ i → i < 10 ^ (k + 1) → x i = r i) :
    (errors x r (10 ^ (k + 1)) : ℝ) < (1 / 2 - 1 / 4) * (10 ^ (k + 1) : ℕ) := by
  have hle : 10 ^ k ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [errors_eq_block x r (10 ^ k) _ hle h]
  have := errors_le x r (10 ^ k)
  have h3 : (errors x r (10 ^ k) : ℝ) ≤ (10 ^ k : ℕ) := by exact_mod_cast this
  have h4 : ((10 ^ (k + 1) : ℕ) : ℝ) = 10 * ((10 ^ k : ℕ) : ℝ) := by push_cast; ring
  have h5 : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
  rw [h4]; linarith

theorem high (x r : Stream) (k : ℕ) (h : ∀ i, 10 ^ k ≤ i → i < 10 ^ (k + 1) → x i ≠ r i) :
    (1 / 2 + 1 / 4) * ((10 ^ (k + 1) : ℕ) : ℝ) < (errors x r (10 ^ (k + 1)) : ℝ) := by
  have hle : 10 ^ k ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [errors_ne_block x r (10 ^ k) _ hle h]
  have h4 : ((10 ^ (k + 1) : ℕ) : ℝ) = 10 * ((10 ^ k : ℕ) : ℝ) := by push_cast; ring
  have h6 : ((10 ^ (k + 1) - 10 ^ k : ℕ) : ℝ) = 9 * ((10 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, h4]; ring
  have h5 : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
  push_cast [h6] at *
  rw [h4]
  nlinarith

theorem errors_compl (m1 m2 z : Stream) (h : ∀ i, m1 i ≠ m2 i) (n : ℕ) :
    errors m1 z n + errors m2 z n = n := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    simp only [errors]
    have := h n
    cases h1 : m1 n <;> cases h2 : m2 n <;> cases h3 : z n <;> simp_all <;> omega

end X184

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184529.main) := by
  rintro ⟨enc, dec, H⟩
  let m1 : OMA.S_mo_184529.Stream := fun _ => false
  let m2 : OMA.S_mo_184529.Stream := fun _ => true
  let x := enc m1
  let y := enc m2
  let r : OMA.S_mo_184529.Stream := fun n =>
    if Nat.log 10 n % 4 = 0 then x n else if Nat.log 10 n % 4 = 1 then !x n
    else if Nat.log 10 n % 4 = 2 then y n else !y n
  have hr : ∀ k i, 10 ^ k ≤ i → i < 10 ^ (k + 1) → r i =
      (if k % 4 = 0 then x i else if k % 4 = 1 then !x i
        else if k % 4 = 2 then y i else !y i) := by
    intro k i h1 h2
    simp only [r, X184.log_block k i h1 h2]
  have hN : ∀ N j : ℕ, N ≤ 10 ^ (4 * N + j + 1) := by
    intro N j
    calc N ≤ 10 ^ N := (Nat.lt_pow_self (by norm_num)).le
      _ ≤ 10 ^ (4 * N + j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx : OMA.S_mo_184529.swings x r := by
    refine ⟨1 / 4, by norm_num, fun N => ⟨10 ^ (4 * N + 0 + 1), hN N 0, ?_⟩,
      fun N => ⟨10 ^ (4 * N + 1 + 1), hN N 1, ?_⟩⟩
    · apply X184.low
      intro i h1 h2
      rw [hr _ i h1 h2, if_pos (by omega)]
    · apply X184.high
      intro i h1 h2
      rw [hr _ i h1 h2, if_neg (by omega), if_pos (by omega)]
      cases x i <;> simp
  have hy : OMA.S_mo_184529.swings y r := by
    refine ⟨1 / 4, by norm_num, fun N => ⟨10 ^ (4 * N + 2 + 1), hN N 2, ?_⟩,
      fun N => ⟨10 ^ (4 * N + 3 + 1), hN N 3, ?_⟩⟩
    · apply X184.low
      intro i h1 h2
      rw [hr _ i h1 h2, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · apply X184.high
      intro i h1 h2
      rw [hr _ i h1 h2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      cases y i <;> simp
  obtain ⟨d1, hd1, N1, h1⟩ := H m1 r hx
  obtain ⟨d2, hd2, N2, h2⟩ := H m2 r hy
  have e1 := h1 (N1 + N2 + 1) (by omega)
  have e2 := h2 (N1 + N2 + 1) (by omega)
  have hc := X184.errors_compl m1 m2 (dec r) (fun i => by simp [m1, m2]) (N1 + N2 + 1)
  have hc' : (OMA.S_mo_184529.errors m1 (dec r) (N1 + N2 + 1) : ℝ) +
      (OMA.S_mo_184529.errors m2 (dec r) (N1 + N2 + 1) : ℝ) = ((N1 + N2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hpos : (0 : ℝ) < ((N1 + N2 + 1 : ℕ) : ℝ) := by positivity
  nlinarith
