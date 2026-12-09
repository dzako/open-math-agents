import OMAReductions.R_Erdos945_erdos_945_R1_H1_R2

-- Step Erdos945.erdos_945.R1.H1.R2.H1: hypothesis H1 of reduction Erdos945.erdos_945.R1.H1.R2
-- Credit: @koolkao
-- H1 := ∀ n L : ℕ, 64 ≤ L →     ((Ioc n (n + L)).filter fun q =>       ∃ p : ℕ, p.Prime ∧ p ≤ L / 8 ∧ p * p ∣ q).card ≤ 7 * L / 8
-- Union bound over the primes p ≤ L / 8: each hits at most L / p^2 + 1 positions, and
-- ∑ 1/p^2 ≤ 1/4 + 1/9 + ∑_{m ≥ 5} 1/(m(m-1)) ≤ 11/18, with at most L / 8 primes: 53 L / 72 ≤ ⌊7 L / 8⌋.

open Finset

namespace E945

/-- Multiples of `d` in `(n, n + L]`. -/
lemma card_dvd_le (n L d : ℕ) (hd : 0 < d) :
    ((Ioc n (n + L)).filter (fun q => d ∣ q)).card ≤ L / d + 1 := by
  have hsplit : (Ioc n (n + L)).filter (fun q => d ∣ q) =
      ((Ioc 0 (n + L)).filter (fun q => d ∣ q)) \ ((Ioc 0 n).filter (fun q => d ∣ q)) := by
    ext q
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    by_cases hq : d ∣ q <;> simp only [hq, and_true, and_false, not_false_eq_true] <;> omega
  have hsub : (Ioc 0 n).filter (fun q => d ∣ q) ⊆ (Ioc 0 (n + L)).filter (fun q => d ∣ q) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  rw [hsplit, card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]
  have h1 := Nat.lt_mul_div_succ n hd
  have h2 := Nat.lt_mul_div_succ L hd
  have h3 : (n + L) / d < n / d + L / d + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    nlinarith
  generalize (n + L) / d = a at h3 ⊢
  generalize n / d = b at h3 ⊢
  generalize L / d = c at h3 ⊢
  omega

/-- `∑_{m=5}^{M} 1/m^2 ≤ 1/4 - 1/M` for `M ≥ 4`. -/
lemma tail_sum (M : ℕ) (hM : 4 ≤ M) :
    ∑ m ∈ Icc 5 M, (1 : ℚ) / ((m : ℚ) * m) ≤ 1 / 4 - 1 / M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hM' : (4 : ℚ) ≤ M := by exact_mod_cast hM
    have key : (1 : ℚ) / (((M + 1 : ℕ) : ℚ) * ((M + 1 : ℕ) : ℚ)) ≤ 1 / M - 1 / ((M + 1 : ℕ) : ℚ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

end E945

open E945 in
theorem OMA.solution : OMA.R_Erdos945_erdos_945_R1_H1_R2.H1 := by
  classical
  intro n L hL
  set M := L / 8 with hMdef
  have hM8 : 8 ≤ M := by omega
  have h8M : 8 * M ≤ L := by omega
  let P := (Icc 2 M).filter Nat.Prime
  -- union bound
  have hsub : ((Ioc n (n + L)).filter fun q => ∃ p : ℕ, p.Prime ∧ p ≤ M ∧ p * p ∣ q) ⊆
      P.biUnion (fun p => (Ioc n (n + L)).filter (fun q => p * p ∣ q)) := by
    intro q hq
    rw [mem_filter] at hq
    obtain ⟨hqI, p, hp, hpM, hpq⟩ := hq
    rw [mem_biUnion]
    exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpM⟩, hp⟩, mem_filter.mpr ⟨hqI, hpq⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hterm : ∑ p ∈ P, ((Ioc n (n + L)).filter (fun q => p * p ∣ q)).card ≤
      ∑ p ∈ P, (L / (p * p) + 1) :=
    sum_le_sum fun p hp => card_dvd_le n L (p * p)
      (Nat.mul_pos (by have := (mem_filter.mp hp).2.two_le; omega)
        (by have := (mem_filter.mp hp).2.two_le; omega))
  -- the numerical bound, in ℚ
  have hP : P ⊆ insert 2 (insert 3 (Icc 5 M)) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    rw [mem_Icc] at hpI
    simp only [mem_insert, mem_Icc]
    by_cases h4 : p = 4
    · subst h4; norm_num at hpp
    · omega
  have hPcard : (P.card : ℚ) ≤ M := by
    have : P.card ≤ M := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hrec : ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * p) ≤ 11 / 18 := by
    calc ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * p)
        ≤ ∑ p ∈ insert 2 (insert 3 (Icc 5 M)), (1 : ℚ) / ((p : ℚ) * p) :=
          sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)
      _ = 1 / 4 + (1 / 9 + ∑ p ∈ Icc 5 M, (1 : ℚ) / ((p : ℚ) * p)) := by
          rw [sum_insert (by simp), sum_insert (by simp)]
          norm_num
      _ ≤ 1 / 4 + (1 / 9 + (1 / 4 - 1 / M)) := by
          gcongr
          exact tail_sum M (by omega)
      _ ≤ 11 / 18 := by
          have : (0 : ℚ) ≤ 1 / M := by positivity
          linarith
  have hfloor : ∀ p ∈ P, ((L / (p * p) : ℕ) : ℚ) ≤ (L : ℚ) * (1 / ((p : ℚ) * p)) := by
    intro p _
    rw [mul_one_div]
    exact_mod_cast Nat.cast_div_le
  have hQ : ((∑ p ∈ P, (L / (p * p) + 1) : ℕ) : ℚ) ≤ (L : ℚ) * (11 / 18) + M := by
    push_cast
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have := sum_le_sum hfloor
    rw [← mul_sum] at this
    have hL0 : (0 : ℚ) ≤ L := by positivity
    nlinarith
  have h7 : (7 * (L : ℚ) - 7) ≤ 8 * ((7 * L / 8 : ℕ) : ℚ) := by
    have : 7 * L ≤ 8 * (7 * L / 8) + 7 := by omega
    have : (7 * L : ℚ) ≤ 8 * ((7 * L / 8 : ℕ) : ℚ) + 7 := by exact_mod_cast this
    linarith
  have hM8Q : 8 * (M : ℚ) ≤ L := by exact_mod_cast h8M
  have hLQ : (64 : ℚ) ≤ L := by exact_mod_cast hL
  have hfin : ((∑ p ∈ P, (L / (p * p) + 1) : ℕ) : ℚ) ≤ ((7 * L / 8 : ℕ) : ℚ) := by
    linarith
  have hfin' : ∑ p ∈ P, (L / (p * p) + 1) ≤ 7 * L / 8 := by exact_mod_cast hfin
  exact (hcard.trans hterm).trans hfin'
