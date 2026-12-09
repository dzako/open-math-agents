import OMAReductions.R_oeis_a253241_R1

/-! Step oeis-a253241.R1.H1: none of the first 26 base-12 reverse-and-add iterates of 237 is a
base-12 palindrome. Base-12 digits with explicit fuel agree with `Nat.digits 12` below
`12 ^ fuel`, so the iterates and their reversals are one kernel computation. -/

namespace A253241Iter

open OMA.S_oeis_a253241

/-- Base-12 digits (least significant first) with explicit fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 12 :: dg f (n / 12)

theorem dg_eq : ∀ f n : ℕ, n < 12 ^ f → dg f n = Nat.digits 12 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · have hlt : n / 12 < 12 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hn
      rw [dg, if_neg h0, ih _ hlt, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]

/-- Reversal with fuel. -/
def revF (n : ℕ) : ℕ := Nat.ofDigits 12 (dg 20 n).reverse

/-- One reverse-and-add step with fuel. -/
def stepF (n : ℕ) : ℕ := n + revF n

theorem revF_eq (n : ℕ) (h : n < 12 ^ 20) : revF n = reverseDigits n := by
  rw [revF, reverseDigits, dg_eq 20 n h]

theorem check : ∀ k < 26, stepF^[k] 237 < 12 ^ 20 ∧
    stepF^[k] 237 ≠ revF (stepF^[k] 237) := by
  decide +kernel

theorem iter_eq : ∀ k, k ≤ 25 → step^[k] 237 = stepF^[k] 237 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have hb := (check k (by omega)).1
    rw [step, stepF, revF_eq _ hb]

end A253241Iter

theorem OMA.solution : OMA.R_oeis_a253241_R1.H1 := by
  intro k hk
  have h := A253241Iter.check k (by omega)
  rw [A253241Iter.iter_eq k hk, ← A253241Iter.revF_eq _ h.1]
  exact h.2
