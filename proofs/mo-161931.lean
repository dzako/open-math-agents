import OMAStatements.S_mo_161931
import Mathlib

/-!
In ZMod q (q ≥ 5 prime) the residues 0, -2 and -1/2 are pairwise distinct, and 2 x + 1 = 0
exactly when x = -1/2. Hence the four sets have q - 1, q - 2, q -2 and q - 3 elements, and
the ratio of fractions is (q - 3)(q - 1)/(q - 2)^2 = 1 - 1/(q - 2)^2 < 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq base twins germain both twinFraction baseFraction
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).1 h')
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 q).1 h')
    omega
  have hg : ∀ x : ZMod q, 2 * x + 1 = 0 ↔ x = -2⁻¹ := by
    intro x
    rw [eq_neg_iff_add_eq_zero]
    constructor
    · intro h
      linear_combination (2 : ZMod q)⁻¹ * h - x * inv_mul_cancel₀ h2
    · intro h
      linear_combination 2 * h - mul_inv_cancel₀ h2
  have n0 : (0 : ZMod q) ≠ -2 := by
    intro h
    exact h2 (by linear_combination h)
  have n0' : (0 : ZMod q) ≠ -2⁻¹ := by
    intro h
    exact h2 (inv_eq_zero.1 (by linear_combination h))
  have n1 : (-2 : ZMod q) ≠ -2⁻¹ := by
    intro h
    exact h3 (by linear_combination -2 * h + mul_inv_cancel₀ h2)
  have e1 : base = Finset.univ.erase 0 := by
    ext x
    simp [base]
  have e2 : twins = (Finset.univ.erase (-2)).erase 0 := by
    ext x
    simp only [twins, base, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]
    exact and_congr_right fun _ => not_congr add_eq_zero_iff_eq_neg
  have e3 : germain = (Finset.univ.erase (-2⁻¹)).erase 0 := by
    ext x
    simp only [germain, base, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]
    exact and_congr_right fun _ => not_congr (hg x)
  have e4 : both = ((Finset.univ.erase (-2⁻¹)).erase (-2)).erase 0 := by
    ext x
    simp only [both, twins, base, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and]
    exact and_assoc.trans (and_congr_right fun _ =>
      and_congr (not_congr add_eq_zero_iff_eq_neg) (not_congr (hg x)))
  have c1 : base.card = q - 1 := by
    rw [e1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have c2 : twins.card = q - 2 := by
    rw [e2, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have c3 : germain.card = q - 2 := by
    rw [e3, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n0', Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have c4 : both.card = q - 3 := by
    rw [e4, Finset.card_erase_of_mem
        (Finset.mem_erase.2 ⟨n0, Finset.mem_erase.2 ⟨n0', Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n1, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have r1 : (base.card : ℝ) = q - 1 := by
    rw [c1, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have r2 : (twins.card : ℝ) = q - 2 := by
    rw [c2, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
  have r3 : (germain.card : ℝ) = q - 2 := by
    rw [c3, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
  have r4 : (both.card : ℝ) = q - 3 := by
    rw [c4, Nat.cast_sub (by omega : 3 ≤ q), Nat.cast_ofNat]
  have hQ : (5 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (q : ℝ) = u + 2 := ⟨(q : ℝ) - 2, by ring⟩
  rw [hu] at hQ
  have hu0 : u ≠ 0 := ne_of_gt (by linarith)
  simp only [twinFraction, baseFraction, r1, r2, r3, r4]
  rw [hu]
  constructor
  · rw [div_div_eq_mul_div]
    linear_combination (u * u⁻¹ + 1) * mul_inv_cancel₀ hu0
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
