import OMAReductions.R_oeis_a294652_R1

/-! Step oeis-a294652.R1.H1: `digsum (4 ^ k - 1) < 3 * k` for `446 < k ≤ 460`.

A digit sum with explicit fuel agrees with `digsum` on numbers below `10 ^ fuel`; the fourteen
cases are then a single kernel computation. -/

namespace A294652Finite

open OMA.S_oeis_a294652

/-- Decimal digit sum with fuel. -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + ds f (n / 10)

theorem ds_eq : ∀ f n : ℕ, n < 10 ^ f → ds f n = digsum n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [ds, digsum]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [ds, digsum]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using hn
      rw [ds, if_neg h0, ih _ hlt]
      simp only [digsum]
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), List.sum_cons]

theorem check : ∀ k < 461, 446 < k → 4 ^ k - 1 < 10 ^ 300 ∧ ds 300 (4 ^ k - 1) < 3 * k := by
  decide +kernel

end A294652Finite

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  intro k hk1 hk2
  have h := A294652Finite.check k (by omega) hk1
  rw [← A294652Finite.ds_eq 300 _ h.1]
  exact h.2
