import OMAStatements.S_oeis_a303639

def cs : List ℕ := [3, 7, 11, 19, 23, 31, 43, 59, 67, 139, 163, 223, 227, 467, 563, 647, 719, 991, 1999, 2819, 12504647]

def bad : List (ℕ × ℕ) := [(4, 3), (8, 6), (16, 12), (32, 24), (64, 48), (81, 27), (81, 54)]

def g (c : ℕ) := (2 * c + 1).descFactorial c / c.factorial

def f (c d : ℕ) := 800322180 - g c - g d

theorem gc (c : ℕ) : OMA.S_oeis_a303639.binomial c = g c :=
  Nat.choose_eq_descFactorial_div_factorial _ _

theorem pr : ∀ p ∈ cs, p.Prime ∧ jacobiSym (-1) p = -1 := fun p h => by
  fin_cases h <;> norm_num

theorem rz : ∀ q ∈ bad, ∀ a b : ZMod q.1, (a ^ 2 + b ^ 2).val ≠ q.2 := fun q h => by
  fin_cases h <;> dsimp only <;> decide +kernel

theorem tb : ∀ c d : Fin 17, g c + g d ≤ 800322180 →
    (∃ q ∈ bad, f c d % q.1 = q.2) ∨ ∃ p ∈ cs, p ∣ f c d ∧ ¬ p ^ 2 ∣ f c d := by
  decide +kernel

theorem bd (c : ℕ) (h : g c ≤ 800322180) : c < 17 := by
  by_contra! h'
  have := (Nat.centralBinom_strictMono.monotone h').trans
    ((Nat.choose_le_succ _ _).trans ((gc c).trans_le h))
  rw [Nat.centralBinom, Nat.choose_eq_descFactorial_div_factorial] at this
  exact absurd this (by decide +kernel)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303639.main) := fun h => by
  obtain ⟨x, y, c, d, -, -, e⟩ := h 800322180 (by norm_num)
  rw [gc, gc] at e
  have hc : g c + g d ≤ 800322180 := by omega
  have hf : f c d = x ^ 2 + y ^ 2 := by unfold f; omega
  obtain ⟨q, hq, hr⟩ | ⟨p, hp, h1, h2⟩ := tb ⟨c, bd c (by omega)⟩ ⟨d, bd d (by omega)⟩ hc
  · exact rz q hq x y (by rw [← hr, hf, ← ZMod.val_natCast]; push_cast; rfl)
  · rw [hf] at h1 h2
    have := Fact.mk (pr p hp).1
    obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one (pr p hp).2 (x := x) (y := y)
      (by simpa using Int.natCast_dvd_natCast.2 h1)
    exact h2 (dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hx) 2)
      (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hy) 2))
