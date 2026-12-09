import OMAReductions.R_oeis_a261306_R1

open OMA.S_oeis_a261306

private def stepA (n x : ℕ) : ℕ :=
  if x = 0 then 6 * n + 5 else x - Nat.gcd x (6 * n + 5)

private lemma natAbs_sub_gcd (x y : ℕ) :
    Int.natAbs ((x : ℤ) - (Nat.gcd x y : ℤ)) = if x = 0 then y else x - Nat.gcd x y := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, ↓reduceIte]
    have hle : Nat.gcd x y ≤ x := Nat.gcd_le_left y (Nat.pos_of_ne_zero hx)
    have : (x : ℤ) - (Nat.gcd x y : ℤ) = ((x - Nat.gcd x y : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_natCast]

private lemma a_succ_eq {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = stepA n (a n) := by
  have hne : n ≠ 0 := by omega
  simp only [a, hne, ↓reduceIte, stepA, natAbs_sub_gcd]

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 20000) &&
  (List.range 142).all (fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0))

private lemma smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hsq hdiv
  have hrt : p.sqrt < 142 := Nat.sqrt_lt.mpr (by omega)
  have hchk := h.2 d (List.mem_range.mpr (by omega))
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hdlt : d < p := by
    have : d ^ 2 ≤ p := Nat.le_sqrt'.mp hsq
    nlinarith
  rcases hchk with h1 | h2 | h3 <;> omega

private def checkRun : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, k, x =>
    (if x == 0 then smallPrime (6 * k + 5) else true) &&
    checkRun len (k + 1) (stepA k x)

private lemma checkRun_sound :
    ∀ (len k : ℕ), 1 ≤ k → checkRun len k (a k) = true →
      ∀ n, k ≤ n → n < k + len → a n = 0 → (6 * n + 5).Prime := by
  intro len
  induction len with
  | zero =>
    intro k _ _ n h1 h2 _
    omega
  | succ len ih =>
    intro k hk h n h1 h2 ha0
    simp only [checkRun, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [ha0] at h
      exact smallPrime_sound (by simpa using h.1)
    · have hnext : checkRun len (k + 1) (a (k + 1)) = true := by
        rw [a_succ_eq hk]
        exact h.2
      exact ih (k + 1) (by omega) hnext n (by omega) (by omega) ha0

private theorem h_run : checkRun 3000 1 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a261306_R1.H1 := by
  intro n h1 h2 ha0
  have ha1 : a 1 = 1 := rfl
  exact checkRun_sound 3000 1 (by decide) (ha1 ▸ h_run) n h1 (by omega) ha0
