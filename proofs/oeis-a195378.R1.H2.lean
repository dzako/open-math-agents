import OMAReductions.R_oeis_a195378_R1

-- Step oeis-a195378.R1.H2: hypothesis H2 of reduction oeis-a195378.R1
-- Credit: @58trgrgy2s-oss
-- F(n) pandigital for 285<n<=5000: kernel walk of Fibonacci pairs with a bitmask digit scan, proved sound against Nat.digits.

open OMA.S_oeis_a195378

namespace OMA.P_oeis_a195378_R1_H2
open OMA.S_oeis_a195378

/-- scan the decimal digits of `m` (lowest first), recording seen digits as bits of `mask`,
stopping once all ten digits were seen (`mask = 1023`). -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, mask => mask == 1023
  | f + 1, m, mask => mask == 1023 ||
      (decide (0 < m) && scan f (m / 10) (mask ||| 2 ^ (m % 10)))

theorem full_bit (d : ℕ) (hd : d < 10) : Nat.testBit 1023 d = true := by
  interval_cases d <;> decide

theorem scan_sound : ∀ f m mask, scan f m mask = true →
    ∀ d < 10, mask.testBit d = true ∨ d ∈ Nat.digits 10 m := by
  intro f
  induction f with
  | zero =>
    intro m mask h d hd
    simp only [scan, beq_iff_eq] at h
    subst h
    exact Or.inl (full_bit d hd)
  | succ f ih =>
    intro m mask h d hd
    simp only [scan, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hm, h⟩
    · subst h
      exact Or.inl (full_bit d hd)
    · rcases ih _ _ h d hd with h' | h'
      · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · right
          rw [Nat.digits_def' (by norm_num) hm, h'']
          exact List.mem_cons_self
      · right
        rw [Nat.digits_def' (by norm_num) hm]
        exact List.mem_cons_of_mem _ h'

theorem pand_of_scan (m f : ℕ) (h : scan f m 0 = true) : IsPandigital m := by
  intro d hd
  rcases scan_sound f m 0 h d hd with h' | h'
  · simp at h'
  · exact h'

/-- walk the Fibonacci pairs from index `k`, scanning every `fib j` with `j ≥ 286`. -/
def fibCheck (f : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ r k a b => (decide (k < 286) || scan 1100 a 0) && r (k + 1) b (a + b)) f

theorem fibCheck_succ (f k a b : ℕ) : fibCheck (f + 1) k a b =
    ((decide (k < 286) || scan 1100 a 0) && fibCheck f (k + 1) b (a + b)) := rfl

theorem fibCheck_sound : ∀ f k, fibCheck f k (Nat.fib k) (Nat.fib (k + 1)) = true →
    ∀ j, k ≤ j → j < k + f → 286 ≤ j → IsPandigital (Nat.fib j) := by
  intro f
  induction f with
  | zero => intro k _ j h1 h2; omega
  | succ f ih =>
    intro k h j h1 h2 h3
    rw [fibCheck_succ] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, hg⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases hc with hc | hc
      · omega
      · exact pand_of_scan _ _ hc
    · rw [← Nat.fib_add_two] at hg
      exact ih (k + 1) hg j (by omega) (by omega) h3

theorem all_ok : fibCheck 5001 0 0 1 = true := by decide +kernel

end OMA.P_oeis_a195378_R1_H2

theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := by
  intro n h1 h2
  exact OMA.P_oeis_a195378_R1_H2.fibCheck_sound 5001 0 OMA.P_oeis_a195378_R1_H2.all_ok n
    (by omega) (by omega) (by omega)
