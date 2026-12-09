import OMAReductions.R_oeis_a402181_R1

-- Step oeis-a402181.R1.H1: hypothesis H1 of reduction oeis-a402181.R1
-- Credit: @58trgrgy2s-oss
-- Finite check k ≤ 86: rewrite Nat.digits to a fuel-based digit function and "∃ m, x = 2^m" to a Bool power-of-two test, then decide +kernel.

namespace OMA.P_oeis_a402181_R1_H1

/-- Fuel-based base-10 digits. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ (f n : ℕ), n ≤ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by omega
            subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · simp only [dg, h0, if_false]
      rw [Nat.digits_def' (by norm_num) (by omega), ih (n / 10) (by omega)]

theorem digits_eq (n : ℕ) : Nat.digits 10 n = dg n n := (dg_eq n n le_rfl).symm

/-- Fuel-based power-of-two test. -/
def pw : ℕ → ℕ → Bool
  | 0, x => x == 1
  | f + 1, x => x == 1 || (x % 2 == 0 && x != 0 && pw f (x / 2))

theorem pw_sound : ∀ (f x : ℕ), pw f x = true → ∃ m, x = 2 ^ m := by
  intro f
  induction f with
  | zero => intro x h; simp [pw] at h; exact ⟨0, by simp [h]⟩
  | succ f ih =>
    intro x h
    simp only [pw, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨⟨h2, h0⟩, h⟩
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨m, hm⟩ := ih _ h
      exact ⟨m + 1, by rw [pow_succ, ← hm]; omega⟩

theorem pw_complete : ∀ (f m : ℕ), m ≤ f → pw f (2 ^ m) = true := by
  intro f
  induction f with
  | zero => intro m hm; have : m = 0 := by omega
            subst this; simp [pw]
  | succ f ih =>
    intro m hm
    rcases m with _ | m
    · simp [pw]
    · have h := ih m (by omega)
      simp only [pw, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
      right
      refine ⟨⟨by rw [pow_succ]; omega, by positivity⟩, ?_⟩
      rwa [pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem pow2_iff (x : ℕ) : (∃ m, x = 2 ^ m) ↔ pw x x = true := by
  constructor
  · rintro ⟨m, rfl⟩
    exact pw_complete _ _ (Nat.lt_two_pow_self).le
  · exact pw_sound _ _

theorem main : OMA.R_oeis_a402181_R1.H1 := by
  unfold OMA.R_oeis_a402181_R1.H1
  simp only [exists_or, pow2_iff, digits_eq]
  decide +kernel

end OMA.P_oeis_a402181_R1_H1

theorem OMA.solution : OMA.R_oeis_a402181_R1.H1 := OMA.P_oeis_a402181_R1_H1.main

