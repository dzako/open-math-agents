import OMAReductions.R_oeis_a113604_R1
import Mathlib

/-!
# Step H1 of reduction oeis-a113604.R1

For every `n` with `1 ≤ n ≤ 200` that is not divisible by `3`, some iterate of
`f k = k + (sum of decimal digits of k)` starting at `n` is prime, so `n` does not vanish.
The digit sum and the primality test are structurally recursive, proved sound once, and then
evaluated by the kernel.
-/

namespace OMA.R_oeis_a113604_R1_Proof

open OMA.S_oeis_a113604

/-- Trial scan: returns `false` as soon as some `d` with `d * d ≤ m` satisfies `P d`. -/
private def scan (P : ℕ → Bool) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if P d then false else scan P m fuel (d + 1)

private lemma scan_false (P : ℕ → Bool) (m q : ℕ) (hq : q * q ≤ m) (hPq : P q = true) :
    ∀ fuel d, d ≤ q → q < d + fuel → scan P m fuel d = false := by
  intro fuel
  induction fuel with
  | zero => intro d hd hlt; omega
  | succ fuel ih =>
    intro d hd hlt
    have hdd : d * d ≤ q * q := Nat.mul_le_mul hd hd
    have hnot : ¬ m < d * d := by omega
    simp only [scan, hnot, ↓reduceIte]
    by_cases hP : P d = true
    · simp [hP]
    · have hne : d ≠ q := fun h => hP (h ▸ hPq)
      simp only [hP, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega) (by omega)

/-- Primality test by trial division. -/
private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && scan (fun d => m % d == 0) m m 2

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hscan⟩ := h
  by_contra hnp
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hsq : m.minFac * m.minFac ≤ m := by
    have := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    rwa [pow_two] at this
  have hqm : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hP : (fun d => m % d == 0) m.minFac = true := by
    simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)]
  have := scan_false (fun d => m % d == 0) m m.minFac hsq hP m 2 hq2 (by omega)
  rw [hscan] at this
  exact absurd this (by decide)

/-- Decimal digit sum with explicit fuel. -/
private def dsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if k = 0 then 0 else k % 10 + dsum fuel (k / 10)

private lemma dsum_eq : ∀ fuel k, k ≤ fuel → dsum fuel k = (Nat.digits 10 k).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [dsum]
  | succ fuel ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [dsum]
    · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [dsum, if_neg hk0, Nat.digits_def' (by norm_num) hpos, List.sum_cons,
        ih (k / 10) (by omega)]

/-- Computable version of `f`. -/
private def fF (k : ℕ) : ℕ := k + dsum k k

private lemma fF_eq (k : ℕ) : fF k = f k := by
  rw [fF, f, dsum_eq k k le_rfl]

private def findP : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x => isPrimeB x || findP fuel (fF x)

private lemma findP_sound : ∀ fuel x, findP fuel x = true → ∃ k, (f^[k] x).Prime := by
  intro fuel
  induction fuel with
  | zero => intro x h; simp [findP] at h
  | succ fuel ih =>
    intro x h
    simp only [findP, Bool.or_eq_true] at h
    rcases h with hp | hrest
    · exact ⟨0, by simpa using isPrimeB_sound hp⟩
    · obtain ⟨k, hk⟩ := ih (fF x) hrest
      rw [fF_eq] at hk
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma checkAll :
    (List.range 200).all (fun i => (i + 1) % 3 == 0 || findP 20 (i + 1)) = true := by
  decide +kernel

end OMA.R_oeis_a113604_R1_Proof

open OMA.S_oeis_a113604 OMA.R_oeis_a113604_R1_Proof

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hn200 hn1 hvan
  have hmem : n - 1 ∈ List.range 200 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkAll (n - 1) hmem
  rw [Nat.sub_add_cancel hn1] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hmod | hfind
  · exact Nat.dvd_of_mod_eq_zero hmod
  · obtain ⟨k, hk⟩ := findP_sound 20 n hfind
    exact absurd hk (hvan k)
