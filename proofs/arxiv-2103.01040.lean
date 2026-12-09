import OMAStatements.S_arxiv_2103_01040
import Mathlib

namespace P11j0W2103
open OMA.S_arxiv_2103_01040

def beta (x : ℕ) : ℕ := ∑ j ∈ bits x, (((bits x).filter (fun i => j < i)).card - 1)

theorem bits_double (m : ℕ) : bits (2 * m) = (bits m).image (· + 1) := by
  ext x; simp [bits, Nat.bitIndices_two_mul]

theorem bits_double_one (m : ℕ) : bits (2 * m + 1) = insert 0 ((bits m).image (· + 1)) := by
  ext x; simp [bits, Nat.bitIndices_two_mul_add_one]

theorem zero_nmem (m : ℕ) : 0 ∉ (bits m).image (· + 1) := by
  simp

theorem filt_image (S : Finset ℕ) (j : ℕ) :
    (((S.image (· + 1)).filter (fun i => j + 1 < i)).card) = (S.filter (fun i => j < i)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_left_injective 1)]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp

theorem card_double (m : ℕ) : (bits (2 * m)).card = (bits m).card := by
  rw [bits_double, Finset.card_image_of_injective _ (add_left_injective 1)]

theorem card_double_one (m : ℕ) : (bits (2 * m + 1)).card = (bits m).card + 1 := by
  rw [bits_double_one, Finset.card_insert_of_notMem (zero_nmem m),
    Finset.card_image_of_injective _ (add_left_injective 1)]

theorem alpha_double (m : ℕ) : alpha (2 * m) = alpha m + beta m := by
  unfold alpha beta
  rw [bits_double, Finset.sum_image (fun a _ b _ h => add_left_injective 1 h), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [filt_image]
  ring

theorem filt_insert (S : Finset ℕ) (j : ℕ) :
    ((insert 0 (S.image (· + 1))).filter (fun i => j + 1 < i)).card = (S.filter (fun i => j < i)).card := by
  rw [Finset.filter_insert, if_neg (by omega), filt_image]

theorem alpha_double_one (m : ℕ) : alpha (2 * m + 1) = alpha m + beta m + ((bits m).card - 1) := by
  have h := alpha_double m
  unfold alpha beta at *
  rw [bits_double_one, Finset.sum_insert (zero_nmem m)]
  rw [bits_double] at h
  have e1 : ((insert 0 ((bits m).image (· + 1))).filter (fun i => 0 < i)).card = (bits m).card := by
    rw [Finset.filter_insert, if_neg (by omega)]
    rw [Finset.filter_true_of_mem (by intro x hx; simp at hx; omega)]
    exact Finset.card_image_of_injective _ (add_left_injective 1)
  rw [e1, Finset.sum_image (fun a _ b _ h => add_left_injective 1 h)]
  rw [Finset.sum_image (fun a _ b _ h => add_left_injective 1 h)] at h
  have e2 : ∑ x ∈ bits m, (((insert 0 ((bits m).image (· + 1))).filter (fun i => x + 1 < i)).card - 1) * (x + 1 + 1)
      = ∑ x ∈ bits m, ((((bits m).image (· + 1)).filter (fun i => x + 1 < i)).card - 1) * (x + 1 + 1) := by
    apply Finset.sum_congr rfl; intro x _; rw [filt_insert, filt_image]
  rw [e2, h]
  ring

theorem beta_double (m : ℕ) : beta (2 * m) = beta m := by
  unfold beta
  rw [bits_double, Finset.sum_image (fun a _ b _ h => add_left_injective 1 h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [filt_image]

theorem beta_double_one (m : ℕ) : beta (2 * m + 1) = beta m + ((bits m).card - 1) := by
  unfold beta
  rw [bits_double_one, Finset.sum_insert (zero_nmem m)]
  have e1 : ((insert 0 ((bits m).image (· + 1))).filter (fun i => 0 < i)).card = (bits m).card := by
    rw [Finset.filter_insert, if_neg (by omega)]
    rw [Finset.filter_true_of_mem (by intro x hx; simp at hx; omega)]
    exact Finset.card_image_of_injective _ (add_left_injective 1)
  rw [e1, Finset.sum_image (fun a _ b _ h => add_left_injective 1 h)]
  have e2 : ∑ x ∈ bits m, (((insert 0 ((bits m).image (· + 1))).filter (fun i => x + 1 < i)).card - 1)
      = ∑ x ∈ bits m, (((bits m).filter (fun i => x < i)).card - 1) := by
    apply Finset.sum_congr rfl; intro x _; rw [filt_insert]
  rw [e2]
  ring

theorem sum_split (g : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), g k = ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

def T (n : ℕ) : ℕ := ∑ k ∈ Finset.range (2 ^ n), alpha k
def B (n : ℕ) : ℕ := ∑ k ∈ Finset.range (2 ^ n), beta k
def P (n : ℕ) : ℕ := ∑ k ∈ Finset.range (2 ^ n), ((bits k).card - 1)
def Q (n : ℕ) : ℕ := ∑ k ∈ Finset.range (2 ^ n), (bits k).card

theorem Q_succ (n : ℕ) : Q (n + 1) = 2 * Q n + 2 ^ n := by
  unfold Q
  rw [pow_succ, mul_comm _ 2, sum_split]
  simp only [card_double, card_double_one]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp; ring

theorem P_succ (n : ℕ) : P (n + 1) = P n + Q n := by
  unfold P Q
  rw [pow_succ, mul_comm _ 2, sum_split]
  simp only [card_double, card_double_one, Nat.add_sub_cancel]
  rw [Finset.sum_add_distrib]

theorem B_succ (n : ℕ) : B (n + 1) = 2 * B n + P n := by
  unfold B P
  rw [pow_succ, mul_comm _ 2, sum_split]
  simp only [beta_double, beta_double_one]
  simp only [Finset.sum_add_distrib]
  ring

theorem T_succ (n : ℕ) : T (n + 1) = 2 * T n + 2 * B n + P n := by
  unfold T B P
  rw [pow_succ, mul_comm _ 2, sum_split]
  simp only [alpha_double, alpha_double_one]
  simp only [Finset.sum_add_distrib]
  ring

theorem Q_closed (n : ℕ) : 2 * (Q n : ℤ) = n * 2 ^ n := by
  induction n with
  | zero => simp [Q, bits]
  | succ n ih => rw [Q_succ]; push_cast; rw [pow_succ]; linear_combination 2 * ih

theorem P_closed (n : ℕ) : 2 * (P n : ℤ) = ((n : ℤ) - 2) * 2 ^ n + 2 := by
  induction n with
  | zero => simp [P, bits]
  | succ n ih => rw [P_succ]; push_cast; rw [pow_succ]; linear_combination ih + Q_closed n

theorem B_closed (n : ℕ) : 8 * (B n : ℤ) = ((n : ℤ) ^ 2 - 5 * n + 8) * 2 ^ n - 8 := by
  induction n with
  | zero => simp [B, beta, bits]
  | succ n ih => rw [B_succ]; push_cast; rw [pow_succ]; linear_combination 2 * ih + 4 * P_closed n

theorem T_closed (n : ℕ) : 24 * (T n : ℤ) = ((n : ℤ) ^ 3 - 6 * n ^ 2 + 17 * n - 24) * 2 ^ n + 24 := by
  induction n with
  | zero => simp [T, alpha, bits]
  | succ n ih =>
    rw [T_succ]; push_cast; rw [pow_succ]
    linear_combination 2 * ih + 6 * B_closed n + 12 * P_closed n

def U (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1)
def V (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * 2 ^ (i - 1)

theorem inner (i : ℕ) : 2 * ∑ j ∈ Finset.range i, ((j : ℤ) + 1) = (i : ℤ) * (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ]; push_cast; linear_combination ih

theorem U_closed (n : ℕ) : 6 * U n = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    unfold U at *
    rw [Finset.sum_range_succ]; push_cast
    linear_combination ih + 3 * inner n

theorem inner2 (i : ℕ) : 4 * ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * 2 ^ (i - 1) = (i : ℤ) * (i + 1) * 2 ^ i := by
  rw [← Finset.sum_mul]
  rcases i with _ | i
  · simp
  · rw [show i + 1 - 1 = i by omega, pow_succ]
    have h := inner (i + 1)
    push_cast at h ⊢
    linear_combination (2 * 2 ^ i) * h

theorem V_closed (n : ℕ) : 4 * V n = ((n : ℤ) ^ 2 - 3 * n + 4) * 2 ^ n - 4 := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    unfold V at *
    rw [Finset.sum_range_succ]; push_cast; rw [pow_succ]
    linear_combination ih + inner2 n

theorem main2103 : ∀ n : ℕ, 3 ≤ n →
    ((∑ k ∈ Finset.range (2 ^ n), alpha k : ℕ) : ℤ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i,
        ((j : ℤ) + 1) * (2 ^ (n - 2) - 2 ^ (i - 1)) := by
  intro n hn
  have hR : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * (2 ^ (n - 2) - 2 ^ (i - 1))
      = 2 ^ (n - 2) * U n - V n := by
    unfold U V
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hR]
  have h1 := T_closed n
  have h2 := U_closed n
  have h3 := V_closed n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega] 
  have hT : ((∑ k ∈ Finset.range (2 ^ (m + 2)), alpha k : ℕ) : ℤ) = T (m + 2) := rfl
  rw [hT]
  have : (24 : ℤ) * T (m + 2) = 24 * (2 ^ m * U (m + 2) - V (m + 2)) := by
    rw [h1]; push_cast at h2 h3 ⊢; rw [pow_add] at h1 h3 ⊢
    linear_combination (-4 * 2 ^ m) * h2 + 6 * h3
  linarith
end P11j0W2103

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_01040.main := P11j0W2103.main2103
