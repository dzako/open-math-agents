import OMAReductions.R_oeis_a034878_R1_H1_R1_H1_R1
import Mathlib

/-! A positive `n` with `n (n + 1)` free of primes above `19` is `2 ^ a * 3 ^ b * ... * 19 ^ h`. The kernel
runs over all such exponent tuples with product at most `11859210` (pruning a branch once its partial product
is too large), and for each product `m` either finds `m` in the table or finds a divisor `r > 1` of `m + 1`
with no prime factor up to `19` (what is left of `m + 1` after dividing out the primes up to `19`), so that
`m + 1` has a prime factor above `19`. -/

/-- The table of `H2`. -/
def a034878_T : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 51, 54, 55, 56, 63, 64, 65, 75, 76, 77, 80, 84, 90, 95, 98, 99, 104, 119, 120, 125, 132, 135, 143, 152, 153, 168, 169, 170, 175, 189, 195, 208, 209, 220, 224, 242, 255, 272, 285, 288, 323, 324, 342, 350, 351, 360, 363, 374, 384, 399, 440, 441, 455, 475, 494, 512, 539, 560, 594, 624, 675, 714, 728, 832, 935, 968, 1000, 1088, 1155, 1215, 1224, 1274, 1330, 1444, 1520, 1539, 1700, 1715, 1728, 2057, 2079, 2375, 2400, 2430, 2431, 2499, 2600, 2925, 3024, 3135, 3249, 4095, 4199, 4224, 4374, 4913, 5775, 5831, 5928, 5984, 6174, 6655, 6859, 9800, 10240, 10647, 10829, 12375, 12635, 13376, 14079, 14364, 14399, 23408, 27455, 28560, 28899, 31212, 37179, 43680, 89375, 104975, 123200, 165375, 194480, 228095, 336140, 601425, 633555, 709631, 5909760, 11859210]

theorem a034878_small (q : ℕ) (hq : q.Prime) (h : q ≤ 19) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
  interval_cases q <;> first | omega | (exfalso; norm_num at hq)

/-- A positive number with no prime factor above `19` is a product of powers of the primes up to `19`. -/
theorem a034878_form (m : ℕ) (hm : 0 < m) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 19) :
    ∃ a b c d e f g h : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, by simp [h1]⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk
        omega
      · exact h0
    have h2k : 2 * k ≤ m.minFac * k := Nat.mul_le_mul_right k hp.two_le
    have hlt : k < m := by
      calc k < 2 * k := by omega
        _ ≤ m.minFac * k := h2k
        _ = m := hk.symm
    have hks : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 19 := fun p pp hpk =>
      hs p pp (by rw [hk]; exact dvd_mul_of_dvd_right hpk _)
    obtain ⟨a, b, c, d, e, f, g, h, hkf⟩ := ih k hlt hk0 hks
    have h19 := hs _ hp (Nat.minFac_dvd m)
    rcases a034878_small _ hp h19 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at hk
    · exact ⟨a + 1, b, c, d, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b + 1, c, d, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c + 1, d, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d + 1, e, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e + 1, f, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e, f + 1, g, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e, f, g + 1, h, by rw [hk, hkf]; ring⟩
    · exact ⟨a, b, c, d, e, f, g, h + 1, by rw [hk, hkf]; ring⟩

/-- What is left of `x` after dividing out `p`, at most `f` times. -/
def a034878_dv (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % p == 0 then a034878_dv p f (x / p) else x

/-- What is left of `x` after dividing out the primes up to `19`. -/
def a034878_strip (x : ℕ) : ℕ :=
  a034878_dv 19 30 (a034878_dv 17 30 (a034878_dv 13 30 (a034878_dv 11 30
    (a034878_dv 7 30 (a034878_dv 5 30 (a034878_dv 3 30 (a034878_dv 2 30 x)))))))

/-- A witness that `x` has a prime factor above `19`. -/
def a034878_wit (x : ℕ) : Bool :=
  let r := a034878_strip x
  r != 1 && x % r == 0 && r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0 && r % 11 != 0 &&
    r % 13 != 0 && r % 17 != 0 && r % 19 != 0

theorem a034878_wit_sound (x : ℕ) (h : a034878_wit x = true) (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 19) :
    False := by
  simp only [a034878_wit, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  generalize a034878_strip x = r at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩ := h
  have hq := Nat.minFac_prime h1
  have hqr : r.minFac ∣ r := Nat.minFac_dvd r
  have hqx : r.minFac ∣ x := dvd_trans hqr (Nat.dvd_of_mod_eq_zero h2)
  have hle := hs _ hq hqx
  rcases a034878_small _ hq hle with e | e | e | e | e | e | e | e <;> rw [e] at hqr <;> omega

/-- The check for one product `m`: too large, or `m + 1` has a prime factor above `19`, or `m` is listed. -/
def a034878_leaf (m : ℕ) : Bool :=
  decide (11859210 < m) || a034878_wit (m + 1) || decide (m ∈ a034878_T)

theorem a034878_leaf_sound (m : ℕ) (hl : a034878_leaf m = true) (hm : m ≤ 11859210)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m + 1 → p ≤ 19) : m ∈ a034878_T := by
  simp only [a034878_leaf, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with (h | h) | h
  · omega
  · exact (a034878_wit_sound (m + 1) h hs).elim
  · exact h
def a034878_chk : Bool :=
  (List.range 24).all fun a =>
    decide (11859210 < 2 ^ a) ||
    (List.range 15).all fun b =>
      decide (11859210 < 2 ^ a * 3 ^ b) ||
      (List.range 11).all fun c =>
        decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c) ||
        (List.range 9).all fun d =>
          decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ||
          (List.range 7).all fun e =>
            decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) ||
            (List.range 7).all fun f =>
              decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f) ||
              (List.range 6).all fun g =>
                decide (11859210 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g) ||
                (List.range 6).all fun h =>
                  a034878_leaf (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h)

theorem a034878_chk_ok : a034878_chk = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H1_R1.H2 := by
  intro n hn hN hs
  have hs0 : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 19 := fun p pp h => hs p pp (dvd_mul_of_dvd_left h _)
  have hs1 : ∀ p : ℕ, p.Prime → p ∣ n + 1 → p ≤ 19 := fun p pp h => hs p pp (dvd_mul_of_dvd_right h _)
  obtain ⟨a, b, c, d, e, f, g, h, hf⟩ := a034878_form n hn hs0
  have hc := a034878_chk_ok
  simp only [a034878_chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc
  have q1 : 2 ^ a ≤ n := Nat.le_of_dvd hn ⟨3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q2 : 2 ^ a * 3 ^ b ≤ n := Nat.le_of_dvd hn ⟨5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q3 : 2 ^ a * 3 ^ b * 5 ^ c ≤ n := Nat.le_of_dvd hn ⟨7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q4 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ n := Nat.le_of_dvd hn ⟨11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q5 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e ≤ n := Nat.le_of_dvd hn ⟨13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q6 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f ≤ n := Nat.le_of_dvd hn ⟨17 ^ g * 19 ^ h, by subst hf; ring⟩
  have q7 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g ≤ n := Nat.le_of_dvd hn ⟨19 ^ h, by subst hf; ring⟩
  have q8 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h ≤ n := Nat.le_of_dvd hn ⟨1, by subst hf; ring⟩
  have r0 : 2 ^ a ≤ n := Nat.le_of_dvd hn ⟨3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x0 : a < 24 := by
    by_contra hx
    have h1 : 2 ^ 24 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ 24 ≤ 11859210 := le_trans h1 (le_trans r0 hN)
    norm_num at h2
  have r1 : 3 ^ b ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x1 : b < 15 := by
    by_contra hx
    have h1 : 3 ^ 15 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (3 : ℕ) ^ 15 ≤ 11859210 := le_trans h1 (le_trans r1 hN)
    norm_num at h2
  have r2 : 5 ^ c ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x2 : c < 11 := by
    by_contra hx
    have h1 : 5 ^ 11 ≤ 5 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (5 : ℕ) ^ 11 ≤ 11859210 := le_trans h1 (le_trans r2 hN)
    norm_num at h2
  have r3 : 7 ^ d ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x3 : d < 9 := by
    by_contra hx
    have h1 : 7 ^ 9 ≤ 7 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (7 : ℕ) ^ 9 ≤ 11859210 := le_trans h1 (le_trans r3 hN)
    norm_num at h2
  have r4 : 11 ^ e ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 13 ^ f * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x4 : e < 7 := by
    by_contra hx
    have h1 : 11 ^ 7 ≤ 11 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (11 : ℕ) ^ 7 ≤ 11859210 := le_trans h1 (le_trans r4 hN)
    norm_num at h2
  have r5 : 13 ^ f ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 17 ^ g * 19 ^ h, by subst hf; ring⟩
  have x5 : f < 7 := by
    by_contra hx
    have h1 : 13 ^ 7 ≤ 13 ^ f := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (13 : ℕ) ^ 7 ≤ 11859210 := le_trans h1 (le_trans r5 hN)
    norm_num at h2
  have r6 : 17 ^ g ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 19 ^ h, by subst hf; ring⟩
  have x6 : g < 6 := by
    by_contra hx
    have h1 : 17 ^ 6 ≤ 17 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (17 : ℕ) ^ 6 ≤ 11859210 := le_trans h1 (le_trans r6 hN)
    norm_num at h2
  have r7 : 19 ^ h ≤ n := Nat.le_of_dvd hn ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g, by subst hf; ring⟩
  have x7 : h < 6 := by
    by_contra hx
    have h1 : 19 ^ 6 ≤ 19 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (19 : ℕ) ^ 6 ≤ 11859210 := le_trans h1 (le_trans r7 hN)
    norm_num at h2
  rcases hc a x0 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q1 hN)) (lt_irrefl _)
  rcases hc b x1 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q2 hN)) (lt_irrefl _)
  rcases hc c x2 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q3 hN)) (lt_irrefl _)
  rcases hc d x3 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q4 hN)) (lt_irrefl _)
  rcases hc e x4 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q5 hN)) (lt_irrefl _)
  rcases hc f x5 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q6 hN)) (lt_irrefl _)
  rcases hc g x6 with hx | hc
  · exact absurd (lt_of_lt_of_le hx (le_trans q7 hN)) (lt_irrefl _)
  have hl := hc h x7
  rw [← hf] at hl
  exact a034878_leaf_sound n hl hN hs1
