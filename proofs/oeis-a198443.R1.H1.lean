import OMAReductions.R_oeis_a198443_R1

-- Step oeis-a198443.R1.H1: hypothesis H1 of reduction oeis-a198443.R1
-- Credit: @YevhenDiachenko0
-- Finite check over the bases x ≤ 1023: a candidate root s of x^5 is found by binary search,
-- checked against s*s ≤ x^5 (so s ≤ Nat.sqrt (x^5)), and the bound is checked with s + 1, all
-- by one linear Boolean walk with `decide +kernel`.

namespace OMA.F1A198443
open OMA.S_oeis_a198443

/-- Candidate integer square root of `n` by binary search over `b` bits (structural fuel). -/
def isq (n : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | b + 1, s => isq n b (if (s + 2 ^ b) * (s + 2 ^ b) ≤ n then s + 2 ^ b else s)

/-- The check for one base `x` with a candidate root `s` of `x ^ 5`. -/
def chk (x s : ℕ) : Bool :=
  decide (s * s ≤ x ^ 5) &&
    (List.range 31).all fun i => !decide (xs.getD i 0 ≤ x) || decide (ds.getD i 0 + x ^ 5 ≤ (s + 1) ^ 2)

/-- Walk over all bases `0, …, k`. -/
def walk : ℕ → Bool
  | 0 => chk 0 (isq 0 26 0)
  | k + 1 => chk (k + 1) (isq ((k + 1) ^ 5) 26 0) && walk k

theorem walk_ok : walk 1023 = true := by decide +kernel

theorem walk_spec : ∀ k, walk k = true → ∀ x ≤ k, chk x (isq (x ^ 5) 26 0) = true := by
  intro k
  induction k with
  | zero =>
    intro h x hx
    obtain rfl : x = 0 := by omega
    simpa [walk] using h
  | succ k ih =>
    intro h x hx
    simp only [walk, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge x (k + 1) with hlt | hge
    · exact ih h.2 x (by omega)
    · obtain rfl : x = k + 1 := by omega
      exact h.1

theorem chk_sound (x s : ℕ) (h : chk x s = true) (i : ℕ) (hi : i < 31) (hx : xs.getD i 0 ≤ x) :
    ds.getD i 0 + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have hs : s ≤ Nat.sqrt (x ^ 5) := Nat.le_sqrt.2 h.1
  rcases h.2 i hi with h1 | h1
  · exact absurd hx h1
  · calc ds.getD i 0 + x ^ 5 ≤ (s + 1) ^ 2 := h1
      _ ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2 := by gcongr

theorem H1_holds : ∀ i : ℕ, i < 31 → ∀ x : ℕ, xs.getD i 0 ≤ x → x ≤ 1023 →
    ds.getD i 0 + x ^ 5 ≤ (Nat.sqrt (x ^ 5) + 1) ^ 2 := fun i hi x hx hx' =>
  chk_sound x _ (walk_spec 1023 walk_ok x hx') i hi hx

end OMA.F1A198443

theorem OMA.solution : OMA.R_oeis_a198443_R1.H1 := OMA.F1A198443.H1_holds
