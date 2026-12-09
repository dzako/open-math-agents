import OMAReductions.R_oeis_a327859_R1
import Mathlib

-- Step oeis-a327859.R1.H1: a(n) does not divide n for every non-squarefree n <= 447.

namespace OMA.A327859H1

open OMA.S_oeis_a327859

/-!
Plan. For `n ≤ 447` the arithmetic derivative is below `2310 = 2 * 3 * 5 * 7 * 11`, so `primExp` only reads the
first five primes and equals the fuel-free `pe [2, 3, 5, 7, 11]` (`primExp_eq`). The arithmetic derivative is
computed by `adc` (trial division `pb` for the primes, repeated division `vp` for the exponents; `adc_eq`).
The kernel then checks, for every `n` from 1 to 447, that `n` passes a squarefree test or `a n` does not divide `n`.
-/

theorem expAux_arg_zero (f k : ℕ) : expAux f k 0 = 1 := by
  cases f <;> simp [expAux]

theorem expAux_fuel : ∀ f k n g, n ≤ f → n ≤ g → expAux f k n = expAux g k n := by
  intro f
  induction f with
  | zero =>
    intro k n g h1 _
    have : n = 0 := by omega
    rw [this, expAux_arg_zero, expAux_arg_zero]
  | succ f ih =>
    intro k n g h1 h2
    by_cases hn : n = 0
    · rw [hn, expAux_arg_zero, expAux_arg_zero]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hp := (Nat.prime_nth_prime k).two_le
      have hlt : n / Nat.nth Nat.Prime k < n := Nat.div_lt_self (by omega) (by omega)
      rw [expAux, expAux, if_neg hn, if_neg hn, ih (k + 1) _ g' (by omega) (by omega)]

/-- The same digit reading over an explicit list of primes. -/
def pe : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, n => if n = 0 then 1 else p ^ (n % p) * pe ps (n / p)

theorem lift (f k p : ℕ) (ps : List ℕ) (B : ℕ) (hp : Nat.nth Nat.Prime k = p)
    (ih : ∀ m, m < B → expAux f (k + 1) m = pe ps m) (m : ℕ) (hm : m < p * B) :
    expAux (f + 1) k m = pe (p :: ps) m := by
  rw [expAux, pe, hp]
  by_cases h0 : m = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, ih (m / p) (Nat.div_lt_of_lt_mul hm)]

theorem primExp_eq (n : ℕ) (hn : n < 2310) : primExp n = pe [2, 3, 5, 7, 11] n := by
  have b5 : ∀ f m, m < 1 → expAux f 5 m = pe [] m := by
    intro f m hm
    have : m = 0 := by omega
    rw [this, expAux_arg_zero, pe]
  have b4 : ∀ f m, m < 11 * 1 → expAux (f + 1) 4 m = pe [11] m :=
    fun f => lift f 4 11 [] 1 Nat.nth_prime_four_eq_eleven (b5 f)
  have b3 : ∀ f m, m < 7 * (11 * 1) → expAux (f + 1 + 1) 3 m = pe [7, 11] m :=
    fun f => lift (f + 1) 3 7 [11] _ Nat.nth_prime_three_eq_seven (b4 f)
  have b2 : ∀ f m, m < 5 * (7 * (11 * 1)) → expAux (f + 1 + 1 + 1) 2 m = pe [5, 7, 11] m :=
    fun f => lift (f + 1 + 1) 2 5 [7, 11] _ Nat.nth_prime_two_eq_five (b3 f)
  have b1 : ∀ f m, m < 3 * (5 * (7 * (11 * 1))) → expAux (f + 1 + 1 + 1 + 1) 1 m = pe [3, 5, 7, 11] m :=
    fun f => lift (f + 1 + 1 + 1) 1 3 [5, 7, 11] _ Nat.nth_prime_one_eq_three (b2 f)
  have b0 : ∀ f m, m < 2 * (3 * (5 * (7 * (11 * 1)))) →
      expAux (f + 1 + 1 + 1 + 1 + 1) 0 m = pe [2, 3, 5, 7, 11] m :=
    fun f => lift (f + 1 + 1 + 1 + 1) 0 2 [3, 5, 7, 11] _ Nat.nth_prime_zero_eq_two (b1 f)
  unfold primExp
  rw [expAux_fuel n 0 n (n + 1 + 1 + 1 + 1 + 1) le_rfl (by omega)]
  exact b0 n n (by omega)

/-- Trial division up to 71; decides primality below `72 * 72`. -/
def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 72).all fun m => decide (m < 2) || decide (p < m * m) || decide (p % m ≠ 0)

theorem pb_iff (p : ℕ) (hp : p < 5184) : pb p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold pb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm72 : m < 72 := by nlinarith
    rcases h m hm72 with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · exact Or.inl (Or.inl h1)
    · by_cases h3 : p < m * m
      · exact Or.inl (Or.inr h3)
      · exact Or.inr fun hmod =>
          h m (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

/-- Exponent of `p` in `n`, by repeated division. -/
def vp : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, p, n => if n % p = 0 then vp f p (n / p) + 1 else 0

theorem vp_eq : ∀ f p n, p.Prime → n ≠ 0 → n ≤ f → vp f p n = n.factorization p := by
  intro f
  induction f with
  | zero => intro p n _ h1 h2; omega
  | succ f ih =>
    intro p n hp hn hf
    rw [vp]
    by_cases hd : n % p = 0
    · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hp2 := hp.two_le
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
      have hq0 : n / p ≠ 0 := by
        intro h0
        rw [h0, Nat.mul_zero] at hmul
        exact hn hmul.symm
      have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have h1 : (n / p).factorization p = n.factorization p - 1 := by
        rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hp.factorization_self]
      have h2 : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hdvd
      rw [if_pos hd, ih p (n / p) hp hq0 (by omega), h1]
      omega
    · rw [if_neg hd]
      exact (Nat.factorization_eq_zero_of_not_dvd fun h => hd (Nat.mod_eq_zero_of_dvd h)).symm

/-- The arithmetic derivative as a sum over `p = 1, ..., k`. -/
def adc (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => adc n k + (if pb (k + 1) = true ∧ n % (k + 1) = 0 then n / (k + 1) * vp n (k + 1) n else 0)

theorem adc_sum (n : ℕ) (hn : n ≠ 0) : ∀ k, k < 5184 →
    adc n k = ∑ p ∈ Finset.Icc 1 k, if p.Prime ∧ p ∣ n then n / p * n.factorization p else 0 := by
  intro k
  induction k with
  | zero => intro _; simp [adc]
  | succ k ih =>
    intro hk
    rw [adc, ih (by omega), Finset.sum_Icc_succ_top (by omega)]
    congr 1
    by_cases hc : (k + 1).Prime ∧ (k + 1) ∣ n
    · rw [if_pos hc, if_pos ⟨(pb_iff _ hk).mpr hc.1, Nat.mod_eq_zero_of_dvd hc.2⟩,
        vp_eq n (k + 1) n hc.1 hn le_rfl]
    · rw [if_neg hc, if_neg fun h => hc ⟨(pb_iff _ hk).mp h.1, Nat.dvd_of_mod_eq_zero h.2⟩]

theorem adc_eq (n : ℕ) (hn : n ≠ 0) (hlt : n < 5184) : adc n n = arithDeriv n := by
  rw [adc_sum n hn n hlt, ← Finset.sum_filter]
  unfold arithDeriv
  congr 1
  ext p
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2, hn⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨⟨h1.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2⟩, h1, h2⟩

/-- No square `d * d` with `2 ≤ d < 22` divides `n`. -/
def sqf (n : ℕ) : Bool := (List.range 22).all fun d => decide (d < 2) || decide (n % (d * d) ≠ 0)

theorem sqf_spec (n : ℕ) (hn : 0 < n) (hlt : n < 484) (h : sqf n = true) : Squarefree n := by
  intro x hx
  unfold sqf at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have hle : x * x ≤ n := Nat.le_of_dvd hn hx
  have hx22 : x < 22 := by nlinarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at hx
    exact absurd (Nat.eq_zero_of_zero_dvd hx) (by omega)
  rcases h x hx22 with h | h
  · exact Nat.isUnit_iff.mpr (by omega)
  · exact absurd (Nat.mod_eq_zero_of_dvd hx) h

def chk (n : ℕ) : Bool :=
  decide (adc n n < 2310) && (sqf n || decide (n % pe [2, 3, 5, 7, 11] (adc n n) ≠ 0))

def allok (lo len : ℕ) : Bool := (List.range len).all fun i => chk (lo + i)

theorem blk (lo len : ℕ) (h : allok lo len = true) (n : ℕ) (h1 : lo ≤ n) (h2 : n < lo + len) :
    chk n = true := by
  have h3 := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at h3

def c0 : PLift (allok 1 150 = true) := ⟨by decide +kernel⟩
def c1 : PLift (allok 151 150 = true) := ⟨by decide +kernel⟩
def c2 : PLift (allok 301 147 = true) := ⟨by decide +kernel⟩

theorem fin : ∀ n : ℕ, 0 < n → n ≤ 447 → ¬ Squarefree n → ¬ (a n ∣ n) := by
  intro n h1 h2 hsq hdvd
  have hc : chk n = true := by
    have hcase : (1 ≤ n ∧ n < 151) ∨ (151 ≤ n ∧ n < 301) ∨ (301 ≤ n ∧ n < 448) := by omega
    rcases hcase with h | h | h
    · exact blk 1 150 c0.down n (by omega) (by omega)
    · exact blk 151 150 c1.down n (by omega) (by omega)
    · exact blk 301 147 c2.down n (by omega) (by omega)
  unfold chk at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlt, hs | hmod⟩ := hc
  · exact hsq (sqf_spec n h1 (by omega) hs)
  · unfold a at hdvd
    rw [← adc_eq n (by omega) (by omega), primExp_eq _ hlt] at hdvd
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.A327859H1

theorem OMA.solution : OMA.R_oeis_a327859_R1.H1 := OMA.A327859H1.fin
