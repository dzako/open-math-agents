import OMAStatements.S_three_consecutive_integral_fibonacci_means

namespace OMA.R_three_consecutive_integral_fibonacci_means_R1

open OMA.S_three_consecutive_integral_fibonacci_means

private theorem periodic_fib {d t : ℕ} (h₀ : t.fib % d = 0) (h₁ : (t + 1).fib % d = 1 % d) :
    Function.Periodic (fun n : ℕ => n.fib % d) t := by
  intro n
  cases n with
  | zero => simpa
  | succ n =>
    change (n + 1 + t).fib % d = (n + 1).fib % d
    rw [show n + 1 + t = t + n + 1 by omega, Nat.fib_add]
    rw [Nat.add_mod, Nat.mul_mod t.fib, Nat.mul_mod (t + 1).fib, h₀, h₁, zero_mul,
      Nat.zero_mod, zero_add]
    rw [← Nat.mul_mod, one_mul, Nat.mod_mod]

private theorem fib_at_residue {d t : ℕ} (h₀ : t.fib % d = 0)
    (h₁ : (t + 1).fib % d = 1 % d) (n : ℕ) :
    (n % t).fib % d = n.fib % d := by
  have h := ((periodic_fib h₀ h₁).nsmul (n / t)) (n % t)
  change (n % t + (n / t) • t).fib % d = (n % t).fib % d at h
  rw [nsmul_eq_mul] at h
  change (n % t + (n / t) * t).fib % d = (n % t).fib % d at h
  rw [Nat.mul_comm (n / t) t, Nat.mod_add_div] at h
  exact h.symm

private theorem residue_necessary {n i d t M : ℕ} (hd : d ∣ M) (ht : t ∣ M)
    (d₀ : 1 < d) (h₀ : t.fib % d = 0) (h₁ : (t + 1).fib % d = 1 % d)
    (h : n + i ∣ (n + i + 2).fib - 1) (hr : (n % M + i) % d = 0) :
    ((n % M + i + 2) % t).fib % d = 1 := by
  have base : n % M ≡ n [MOD M] := Nat.mod_mod _ _
  have hMd := (base.of_dvd hd).add_right i
  change (n % M + i) % d = (n + i) % d at hMd
  have hdt : d ∣ n + i := Nat.dvd_iff_mod_eq_zero.mpr (hMd.symm.trans hr)
  have divi := hdt.trans h
  have hs : (n + i + 2).fib = 1 + ((n + i + 2).fib - 1) := by
    have pos := Nat.fib_pos.mpr (show 0 < n + i + 2 by omega)
    omega
  have hgood : (n + i + 2).fib % d = 1 := by
    conv_lhs => rw [hs, Nat.add_mod, Nat.mod_eq_zero_of_dvd divi, add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt d₀
  have hMt := ((base.of_dvd ht).add_right i).add_right 2
  change (n % M + i + 2) % t = (n + i + 2) % t at hMt
  rw [hMt, fib_at_residue h₀ h₁, hgood]

private theorem moduli_checked : ∀ q ∈ ([(2,3), (3,8), (4,6), (5,20), (7,16), (9,24),
    (11,10), (13,28)] : List (ℕ × ℕ)),
    q.1 ∣ 720720 ∧ q.2 ∣ 720720 ∧ 1 < q.1 ∧ q.2.fib % q.1 = 0 ∧
      (q.2 + 1).fib % q.1 = 1 % q.1 := by decide +kernel

private theorem classes_checked : ∀ r ∈ List.range 24,
    (∀ q ∈ ([(2,3), (3,8), (4,6), (8,12)] : List (ℕ × ℕ)),
      ∀ i ∈ List.range 3, (r + i) % q.1 = 0 → ((r + i + 2) % q.2).fib % q.1 = 1) →
    r ∈ ([0, 13, 23] : List ℕ) := by decide +kernel

private theorem mod24_checked : ∀ q ∈ ([(2,3), (3,8), (4,6), (8,12)] : List (ℕ × ℕ)),
    q.1 ∣ 24 ∧ q.2 ∣ 24 ∧ 1 < q.1 ∧ q.2.fib % q.1 = 0 ∧
      (q.2 + 1).fib % q.1 = 1 % q.1 := by decide +kernel

/-- Convert between prefix means and divisibility of a single Fibonacci number. -/
def H1 : Prop :=
  ∀ m : ℕ, HasIntegralFibonacciMean m ↔ 0 < m ∧ m ∣ m.succ.succ.fib - 1

/-- A solution must pass the mod-24 test and the eight prime-power period tests. -/
def H2 : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ n % 24 ∈ ([0, 13, 23] : List ℕ) ∧
    (∀ q ∈ ([(2,3), (3,8), (4,6), (5,20), (7,16), (9,24),
      (11,10), (13,28)] : List (ℕ × ℕ)), ∀ i ≤ 2,
      (n % 720720 + i) % q.1 = 0 → ((n % 720720 + i + 2) % q.2).fib % q.1 = 1) ∧
    ∀ i ≤ 2, n + i ∣ (n + i + 2).fib - 1

theorem main : H1 → H2 → type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main := by
  intro convert_mean h
  obtain ⟨n, hn, _, _, h⟩ := h
  refine ⟨n, by omega, (convert_mean _).mpr ⟨by omega, h 0 (by decide)⟩,
    (convert_mean _).mpr ⟨by omega, h 1 (by decide)⟩,
    (convert_mean _).mpr ⟨by omega, h 2 (by decide)⟩⟩

/-- The sieve loses no solutions to the exact problem. -/
private theorem sieve_complete (convert_mean : H1)
    (h : type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main) : H2 := by
  obtain ⟨n, hn, h₀, h₁, h₂⟩ := h
  have all (i : ℕ) (hi : i ≤ 2) : n + i ∣ (n + i + 2).fib - 1 := by
    interval_cases i
    · exact ((convert_mean _).mp h₀).2
    · exact ((convert_mean _).mp h₁).2
    · exact ((convert_mean _).mp h₂).2
  have hn3 : 3 ≤ n := by
    by_contra! hsmall
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact (by decide : ¬ 3 ∣ 4) (all 2 (by decide))
    · exact (by decide : ¬ 3 ∣ 4) (all 1 (by decide))
  refine ⟨n, hn3, ?_, ?_, all⟩
  · apply classes_checked (n % 24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    intro q hq i hi hdiv
    obtain ⟨hd, ht, dp, p₀, p₁⟩ := mod24_checked q hq
    exact residue_necessary hd ht dp p₀ p₁ (all i (by have := List.mem_range.mp hi; omega)) hdiv
  · intro q hq i hi hdiv
    obtain ⟨hd, ht, dp, p₀, p₁⟩ := moduli_checked q hq
    exact residue_necessary hd ht dp p₀ p₁ (all i hi) hdiv

end OMA.R_three_consecutive_integral_fibonacci_means_R1
