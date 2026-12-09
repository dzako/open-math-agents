import OMAReductions.R_oeis_a284919_R1

-- Step oeis-a284919.R1.H1: hypothesis H1 of reduction oeis-a284919.R1
-- Credit: @mkahugu
-- H1 := ∀ E : ℕ, E ≤ 900 → InSeq E → 0 < E → E ≠ 6 → Nat.Coprime E 3

/-! For each even multiple of 3 in (6, 900] a prime `p < E` with `E - p` and `E + p` prime is found by a
Boolean search over `p < E`, using trial-division primality up to the square root; the search is proved sound and run with
`decide +kernel`. Odd multiples of 3 are excluded by `Even E`. -/

namespace OMA.A284919H1

/-- `noDiv n f d`: no `m` with `d ≤ m`, `m * m ≤ n` and `m < d + f` divides `n` (trial division, fuel `f`). -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else n % d != 0 && noDiv n f (d + 1)

theorem noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → m < d + f → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ m h1 _ h3; omega
  | succ f ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hlt' h2 (by omega) hdvd

/-- Trial-division primality test up to the square root. -/
def isP (n : ℕ) : Bool := 2 ≤ n && noDiv n n 2

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hn1 : n ≠ 1 := by omega
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
  refine noDiv_sound n n 2 h.2 n.minFac hm2 (by nlinarith) (by omega) (Nat.minFac_dvd n)

/-- Search for a prime `p < E` with `E - p` and `E + p` prime. -/
def search (E : ℕ) : Bool := (List.range E).any (fun p => isP p && isP (E - p) && isP (E + p))

theorem search_sound (E : ℕ) (h : search E = true) :
    ∃ p : ℕ, p.Prime ∧ p < E ∧ (E - p).Prime ∧ (E + p).Prime := by
  simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨p, hp, ⟨⟨h1, h2⟩, h3⟩⟩ := h
  exact ⟨p, isP_sound _ h1, hp, isP_sound _ h2, isP_sound _ h3⟩

/-- `E` needs no witness, or the search finds one. -/
def ok (E : ℕ) : Bool := !(E % 6 == 0 && E != 0 && E != 6) || search E

theorem all_ok : ∀ E, E < 901 → ok E = true := by decide +kernel

end OMA.A284919H1

open OMA.A284919H1 in
theorem OMA.solution : OMA.R_oeis_a284919_R1.H1 := by
  intro E hE hIn hpos h6
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h3
  obtain ⟨⟨m, hm⟩, hno⟩ := hIn
  have hok := all_ok E (by omega)
  have h6d : E % 6 = 0 := by omega
  cases hs : search E
  · simp [ok, hs, h6d] at hok
    omega
  · exact hno (search_sound E hs)
