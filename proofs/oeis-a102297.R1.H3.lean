import OMAReductions.R_oeis_a102297_R1

/-!
Adapted from catalan-lean4, Copyright 2026 Yao Xu, Apache License 2.0.
https://github.com/cadamcat/catalan-lean4/tree/4bf1f742eb341decbdfc59ec56e1616f4d13e33b
See LICENSE in this repository. Only the indicated Catalan modules are used.
Changes for this proof include joining the modules into one file, replacing
imports, removing diagnostic commands and module options, and supplying
the final OMA interface. Original proofs are credited to Yao Xu.
-/

-- Source module Catalan.Cassels.Defs
section
open scoped BigOperators

namespace Catalan

/-- The geometric-sum factor in `x ^ n - 1`, used in Cassels' divisibility
argument. -/
def casselsCyclo (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x ^ i

/-- The rational coefficient `binom(p/q, k)` in Cassels' expansion. -/
def casselsCoeff (p q k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) /
    ((q : ℚ) ^ k * (k.factorial : ℚ))

/-- The truncation index `floor(p/q) + 1`. -/
def casselsIndex (p q : ℕ) : ℕ := p / q + 1

/-- The denominator exponent `k + v_q(k!)` used in the identity proved
in `Catalan.Cassels.Denominator`. -/
def casselsDenExp (q k : ℕ) : ℕ := k + padicValNat q k.factorial

/-- The integer denominator-clearing scale used by the Cassels error term. -/
def casselsScale (p q : ℕ) : ℤ :=
  (q : ℤ) ^ casselsDenExp q (casselsIndex p q)

/-- Cassels' real function `((1+t)^p - t^p)^(1/q)`, with Real.rpow. -/
noncomputable def casselsF (p q : ℕ) (t : ℝ) : ℝ :=
  Real.rpow ((1 + t) ^ p - t ^ p) (1 / (q : ℝ))

/-- The finite Taylor polynomial in Cassels' expansion. -/
noncomputable def casselsTaylor (p q m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (casselsCoeff p q k : ℝ) * t ^ k

/-- The rational error used in the final Cassels contradiction. -/
def casselsError (p q : ℕ) (a y : ℤ) : ℚ :=
  (a : ℚ) ^ (casselsIndex p q * q - p) * (y : ℚ) -
    ∑ k ∈ Finset.range (casselsIndex p q + 1),
      casselsCoeff p q k * (a : ℚ) ^ (q * (casselsIndex p q - k))

end Catalan

end

-- Source module Catalan.Cassels.Valuation
section
namespace Catalan

/-- If the odd prime `p` divides `x - 1`, the geometric-sum factor has
exactly one factor of `p`. This includes `x = 1` and negative integers. -/
theorem cassels_cyclo_exact_valuation (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x : ℤ) (hx : (p : ℤ) ∣ x - 1) :
    padicValInt p (casselsCyclo p x) = 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro hpx
    apply hpZ.not_dvd_one
    simpa only [sub_sub_cancel] using dvd_sub hpx hx
  have hm : emultiplicity (p : ℤ) (casselsCyclo p x) = 1 := by
    simpa [casselsCyclo] using
      (emultiplicity_geom_sum₂_eq_one hpZ (hp.odd_of_ne_two hp2) hx hpx)
  have hs : casselsCyclo p x ≠ 0 := by
    intro hzero
    simp [hzero] at hm
  rw [padicValInt.of_ne_one_ne_zero hp.ne_one hs]
  exact multiplicity_eq_of_emultiplicity_eq_some hm


end Catalan

end

-- Source module Catalan.Cassels.PowerFactors
section
namespace Catalan

/-- An integer whose absolute value is an odd power is itself that power,
after choosing the sign of the root. -/
lemma int_eq_odd_pow_of_natAbs_eq_pow (n : ℕ) (hn : Odd n)
    (z : ℤ) (r : ℕ) (h : z.natAbs = r ^ n) :
    ∃ a : ℤ, z = a ^ n := by
  have habs : |z| = (r : ℤ) ^ n := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℤ)) h
  by_cases hz : 0 ≤ z
  · exact ⟨r, by simpa only [abs_of_nonneg hz] using habs⟩
  · refine ⟨-(r : ℤ), ?_⟩
    rw [hn.neg_pow]
    rw [abs_of_neg (lt_of_not_ge hz)] at habs
    omega

/-- Cassels' coprime-factor step: both coprime integer factors of an odd
perfect power are perfect powers. -/
lemma cassels_coprime_power_factors (n : ℕ) (hn : Odd n)
    (A B C : ℤ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hg : Int.gcd A B = 1) (h : A * B = C ^ n) :
    ∃ a b : ℤ, A = a ^ n ∧ B = b ^ n := by
  have hnat : A.natAbs * B.natAbs = C.natAbs ^ n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hgNat : IsUnit (GCDMonoid.gcd A.natAbs B.natAbs) := by
    change IsUnit (Nat.gcd A.natAbs B.natAbs)
    change Int.gcd A B = 1 at hg
    rw [show Nat.gcd A.natAbs B.natAbs = 1 from hg]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hgNat hnat
  have hgNat' : IsUnit (GCDMonoid.gcd B.natAbs A.natAbs) := by
    simpa only [gcd_comm] using hgNat
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgNat' (by
    simpa only [Nat.mul_comm] using hnat)
  obtain ⟨a', ha'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn A a ha
  obtain ⟨b', hb'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn B b hb
  exact ⟨a', b', ha', hb'⟩


end Catalan

end

-- Source module Catalan.Cassels.Elementary
section
open scoped BigOperators

namespace Catalan

lemma int_pow_sub_one_factor (n : ℕ) (x : ℤ) :
    x ^ n - 1 = (x - 1) * casselsCyclo n x := by
  exact (mul_geom_sum x n).symm

lemma cassels_cyclo_sub_dvd (n : ℕ) (x : ℤ) :
    x - 1 ∣ casselsCyclo n x - (n : ℤ) := by
  induction n with
  | zero =>
      simp only [casselsCyclo, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_zero]
      exact dvd_zero _
  | succ n ih =>
      have he : casselsCyclo (n + 1) x - ((n + 1 : ℕ) : ℤ) =
          (casselsCyclo n x - (n : ℤ)) + (x ^ n - 1) := by
        simp only [casselsCyclo, Finset.sum_range_succ, Nat.cast_add,
          Nat.cast_one]
        ring
      rw [he]
      exact dvd_add ih (sub_one_dvd_pow_sub_one x n)

lemma gcd_x_sub_one_cyclotomic (p : ℕ) (hp : p.Prime) (x : ℤ) :
    Int.gcd (x - 1) (casselsCyclo p x) = 1 ∨
      Int.gcd (x - 1) (casselsCyclo p x) = p := by
  let g : ℕ := Int.gcd (x - 1) (casselsCyclo p x)
  have hgx : (g : ℤ) ∣ x - 1 := Int.gcd_dvd_left _ _
  have hgs : (g : ℤ) ∣ casselsCyclo p x := Int.gcd_dvd_right _ _
  have hgd : (g : ℤ) ∣ casselsCyclo p x - (p : ℤ) :=
    dvd_trans hgx (cassels_cyclo_sub_dvd p x)
  have hgp : (g : ℤ) ∣ (p : ℤ) := by
    have ht := dvd_sub hgs hgd
    have he : casselsCyclo p x - (casselsCyclo p x - (p : ℤ)) = p := by ring
    rwa [he] at ht
  have hgpN : g ∣ p := by exact_mod_cast hgp
  exact (Nat.dvd_prime hp).mp hgpN

lemma cassels_emultiplicity_eq (p : ℕ) (hp : p.Prime)
    (a : ℤ) (ha : a ≠ 0) :
    emultiplicity (p : ℤ) a = (padicValInt p a : ℕ∞) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Int.emultiplicity_natAbs p a]
  exact (padicValNat_eq_emultiplicity (p := p)
    (Int.natAbs_ne_zero.mpr ha)).symm

lemma cassels_padicValInt_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) :
    padicValInt p (a ^ n) = n * padicValInt p a := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [padicValInt, Int.natAbs_pow] using
    (padicValNat.pow (p := p) a.natAbs n)

lemma cassels_padicValInt_mul (p : ℕ) (hp : p.Prime)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b := by
  letI : Fact p.Prime := ⟨hp⟩
  exact padicValInt.mul ha hb

lemma cassels_prime_dvd_of_dvd_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := by
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

lemma cassels_bad_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (x y : ℤ) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hpy : ¬ (p : ℤ) ∣ y) :
    ∃ a : ℤ, a ≠ 0 ∧ x - 1 = a ^ q := by
  have hprod : (x - 1) * casselsCyclo p x = y ^ q := by
    rw [← int_pow_sub_one_factor p x]
    linarith
  have hA : x - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hB : casselsCyclo p x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hg : Int.gcd (x - 1) (casselsCyclo p x) = 1 := by
    rcases gcd_x_sub_one_cyclotomic p hp x with hg | hg
    · exact hg
    · exfalso
      have hpA : (p : ℤ) ∣ x - 1 := by
        have ht := Int.gcd_dvd_left (x - 1) (casselsCyclo p x)
        rwa [hg] at ht
      have hpPow : (p : ℤ) ∣ y ^ q := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hpA _
      exact hpy (cassels_prime_dvd_of_dvd_pow p hp y q hpPow)
  obtain ⟨a, b, ha, hb⟩ := cassels_coprime_power_factors q
    (hq.odd_of_ne_two hq2) (x - 1) (casselsCyclo p x) y hA hB hg hprod
  refine ⟨a, ?_, ha⟩
  intro ha0
  rw [ha0, zero_pow hq.ne_zero] at ha
  exact hA ha

lemma cassels_solution_symm (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (x y : ℤ) (h : x ^ p = y ^ q + 1) :
    (-y) ^ q = (-x) ^ p + 1 := by
  rw [hq.neg_pow, hp.neg_pow]
  linarith

lemma cassels_consecutive_gap (n : ℕ) (z : ℤ) (hz : 1 ≤ z) :
    (n : ℤ) ≤ (z + 1) ^ n - z ^ n := by
  have hpow : ∀ k : ℕ, (1 : ℤ) ≤ z ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, le_refl]
    | succ k ih =>
        rw [pow_succ]
        have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ z by omega)
        nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ z + 1 by omega)
      have hnz : 0 ≤ (n : ℤ) * z :=
        mul_nonneg (Nat.cast_nonneg n) (by omega)
      have hzpow := hpow n
      rw [pow_succ, pow_succ, Nat.cast_succ]
      nlinarith

lemma cassels_equal_exponents_false (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ p + 1) : False := by
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpos : ∀ X Y : ℤ, 1 ≤ Y → X ^ p = Y ^ p + 1 → False := by
    intro X Y hY H
    have hYX : Y < X := ho.pow_lt_pow.mp (by omega)
    have hmon : (Y + 1) ^ p ≤ X ^ p := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap p Y hY
    omega
  by_cases hypos : 0 < y
  · exact hpos x y (by omega) h
  · have hyn : y < 0 := by omega
    have hyp : y ^ p < 0 := ho.pow_neg hyn
    have hxp : x ^ p ≤ 0 := by omega
    have hxn : x < 0 := by
      have ht : x ≤ 0 := ho.pow_nonpos_iff.mp hxp
      omega
    exact hpos (-y) (-x) (by omega)
      (cassels_solution_symm p p ho ho x y h)



end Catalan

end

-- Source module Catalan.Cassels.BetweenPowers
section
namespace Catalan

private lemma pow_lt_pow_rev {p q : ℕ} (hqp : q < p) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) : a ^ p < a ^ q := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hqp)
  have hr0 : r ≠ 0 := by omega
  have hrr : a ^ r < 1 := pow_lt_one₀ (le_of_lt ha0) ha1 hr0
  have hmul := mul_lt_mul_of_pos_left hrr (pow_pos ha0 q)
  rw [hr, pow_add]
  simpa only [mul_one] using hmul

private lemma real_pos_between {p q : ℕ} (hqp : q < p) (hq0 : 0 < q)
    {B : ℝ} (hB : 1 < B) :
    (B ^ q - 1) ^ p < (B ^ p - 1) ^ q := by
  let t : ℝ := B⁻¹
  have hB0 : 0 < B := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    exact inv_pos.mpr hB0
  have ht1 : t < 1 := by
    dsimp [t]
    exact inv_lt_one_of_one_lt₀ hB
  have htp : t ^ p < t ^ q := pow_lt_pow_rev hqp ht0 ht1
  have h1q : 0 < 1 - t ^ q := by
    have hq1 : t ^ q < 1 :=
      pow_lt_one₀ (le_of_lt ht0) ht1 (Nat.ne_of_gt hq0)
    linarith
  have hbase : 1 - t ^ q < 1 - t ^ p := by linarith [htp]
  have hpow1 : (1 - t ^ q) ^ p < (1 - t ^ q) ^ q := by
    have hbase1 : 1 - t ^ q < 1 := sub_lt_self 1 (pow_pos ht0 q)
    exact pow_lt_pow_rev hqp h1q hbase1
  have hpow2 : (1 - t ^ q) ^ q < (1 - t ^ p) ^ q := by
    exact pow_lt_pow_left₀ hbase (le_of_lt h1q) (Nat.ne_of_gt hq0)
  have hnorm : (1 - t ^ q) ^ p < (1 - t ^ p) ^ q := lt_trans hpow1 hpow2
  have hscale : 0 < B ^ (p * q) := pow_pos hB0 _
  have hleft : (B ^ q - 1) ^ p / B ^ (p * q) = (1 - t ^ q) ^ p := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hB0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hB0]
  have hright : (B ^ p - 1) ^ q / B ^ (p * q) = (1 - t ^ p) ^ q := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hB0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hB0]
  have hnorm' : (B ^ q - 1) ^ p / B ^ (p * q) <
      (B ^ p - 1) ^ q / B ^ (p * q) := by
    rw [hleft, hright]
    exact hnorm
  exact (div_lt_div_iff_of_pos_right hscale).mp hnorm'

private lemma real_neg_between {p q : ℕ} (hqp : q < p)
    {C : ℝ} (hC : 1 ≤ C) :
    (C ^ p + 1) ^ q < (C ^ q + 1) ^ p := by
  let t : ℝ := C⁻¹
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    exact inv_pos.mpr hC0
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (inv_le_one₀ hC0).mpr hC
  have htp : t ^ p ≤ t ^ q :=
    pow_le_pow_of_le_one (le_of_lt ht0) ht1 (Nat.le_of_lt hqp)
  have hbase : 1 + t ^ p ≤ 1 + t ^ q := by linarith
  have hpowle : (1 + t ^ p) ^ q ≤ (1 + t ^ q) ^ q :=
    pow_le_pow_left₀ (by positivity) hbase q
  have hbasepos : 1 < 1 + t ^ q := by
    have : 0 < t ^ q := pow_pos ht0 q
    linarith
  have hpowlt : (1 + t ^ q) ^ q < (1 + t ^ q) ^ p :=
    pow_lt_pow_right₀ hbasepos hqp
  have hnorm : (1 + t ^ p) ^ q < (1 + t ^ q) ^ p :=
    lt_of_le_of_lt hpowle hpowlt
  have hscale : 0 < C ^ (p * q) := pow_pos hC0 _
  have hleft : (C ^ p + 1) ^ q / C ^ (p * q) = (1 + t ^ p) ^ q := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hC0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hC0]
  have hright : (C ^ q + 1) ^ p / C ^ (p * q) = (1 + t ^ q) ^ p := by
    dsimp [t]
    rw [inv_pow]
    field_simp [ne_of_gt hC0]
    rw [div_pow, ← pow_mul, Nat.mul_comm]
    field_simp [ne_of_gt hC0]
  have hnorm' : (C ^ p + 1) ^ q / C ^ (p * q) <
      (C ^ q + 1) ^ p / C ^ (p * q) := by
    rw [hleft, hright]
    exact hnorm
  exact (div_lt_div_iff_of_pos_right hscale).mp hnorm'

lemma cassels_between_powers (p q : ℕ) (hp : Odd p) (hq : Odd q)
    (hq3 : 3 ≤ q) (hqp : q < p) (b : ℤ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (b ^ q - 1) ^ p < (b ^ p - 1) ^ q + 1 ∧
      (b ^ p - 1) ^ q + 1 < (b ^ q) ^ p := by
  have hq0 : 0 < q := by omega
  have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  by_cases hbpos : 2 ≤ b
  · have hB : (1 : ℝ) < (b : ℝ) := by
      exact_mod_cast (show (1 : ℤ) < b by omega)
    have hreal := real_pos_between hqp hq0 hB
    have hmid : (b ^ q - 1) ^ p < (b ^ p - 1) ^ q := by
      exact_mod_cast hreal
    have hp0 : 0 < p := by omega
    have hpow : (2 : ℤ) ≤ b ^ p := by
      calc
        (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ b ^ p := pow_le_pow_left₀ (by norm_num) hbpos p
    have hz : 1 ≤ b ^ p - 1 := by omega
    have hgap := cassels_consecutive_gap q (b ^ p - 1) hz
    have hgap' : (q : ℤ) ≤ (b ^ p) ^ q - (b ^ p - 1) ^ q := by
      simpa only [sub_add_cancel] using hgap
    have hupper : (b ^ p - 1) ^ q + 1 < (b ^ p) ^ q := by
      linarith
    constructor
    · linarith
    · have heq : (b ^ p) ^ q = (b ^ q) ^ p := by
        calc
          (b ^ p) ^ q = b ^ (p * q) := (pow_mul b p q).symm
          _ = b ^ (q * p) := by rw [Nat.mul_comm]
          _ = (b ^ q) ^ p := pow_mul b q p
      rw [heq] at hupper
      exact hupper
  · have hbneg : b ≤ -1 := by omega
    let c : ℤ := -b
    have hc : 1 ≤ c := by
      dsimp [c]
      omega
    have hC : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hreal := real_neg_between hqp hC
    have hmid : (c ^ p + 1) ^ q < (c ^ q + 1) ^ p := by
      exact_mod_cast hreal
    have hcp : 1 ≤ c ^ p := one_le_pow₀ hc
    have hgap := cassels_consecutive_gap q (c ^ p) hcp
    have hgap' : (q : ℤ) ≤ (c ^ p + 1) ^ q - (c ^ p) ^ q := by
      simpa only [add_comm] using hgap
    have hupperc : (c ^ p) ^ q + 1 < (c ^ p + 1) ^ q := by
      linarith
    have hbq : b ^ q = - c ^ q := by
      dsimp [c]
      rw [hq.neg_pow]
      simp
    have hbp : b ^ p = - c ^ p := by
      dsimp [c]
      rw [hp.neg_pow]
      simp
    have hleft : (b ^ q - 1) ^ p = - (c ^ q + 1) ^ p := by
      rw [hbq]
      have he : -c ^ q - 1 = -(c ^ q + 1) := by ring
      rw [he, hp.neg_pow]
    have hmiddle : (b ^ p - 1) ^ q + 1 = -(c ^ p + 1) ^ q + 1 := by
      rw [hbp]
      have he : -c ^ p - 1 = -(c ^ p + 1) := by ring
      rw [he, hq.neg_pow]
    have hright : (b ^ q) ^ p = -(c ^ q) ^ p := by
      rw [hbq, hp.neg_pow]
    constructor
    · rw [hleft, hmiddle]
      linarith
    · rw [hmiddle, hright]
      have hpoweq : (c ^ q) ^ p = (c ^ p) ^ q := by
        calc
          (c ^ q) ^ p = c ^ (q * p) := (pow_mul c q p).symm
          _ = c ^ (p * q) := by rw [Nat.mul_comm]
          _ = (c ^ p) ^ q := pow_mul c p q
      rw [hpoweq]
      linarith


end Catalan

end

-- Source module Catalan.Cassels.EasyDivisibility
section
namespace Catalan

lemma cassels_easy_q_dvd_x (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ∣ x := by
  by_contra hqx
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have hs := cassels_solution_symm p q hop hoq x y h
  have hn : ¬ (q : ℤ) ∣ -x := by simpa only [dvd_neg] using hqx
  obtain ⟨a, ha0, ha⟩ := cassels_bad_factor q p hq hp hp2
    (-y) (-x) (neg_ne_zero.mpr hx) hs hn
  let b : ℤ := -a
  have hb0 : b ≠ 0 := neg_ne_zero.mpr ha0
  have hbpow : y + 1 = b ^ p := by
    dsimp [b]
    rw [hop.neg_pow]
    linarith
  have hb1 : b ≠ 1 := by
    intro hb
    rw [hb, one_pow] at hbpow
    exact hy (by linarith)
  have hq3 : 3 ≤ q := by have ht := hq.two_le; omega
  have hbnd := cassels_between_powers p q hop hoq hq3 hqp b hb0 hb1
  have hyb : y = b ^ p - 1 := by linarith
  have hlo : (b ^ q - 1) ^ p < x ^ p := by
    rw [h, hyb]
    exact hbnd.1
  have hhi : x ^ p < (b ^ q) ^ p := by
    rw [h, hyb]
    exact hbnd.2
  have hlo' := hop.pow_lt_pow.mp hlo
  have hhi' := hop.pow_lt_pow.mp hhi
  omega



end Catalan

end

-- Source module Catalan.Cassels.Relations
section
namespace Catalan

lemma cassels_partial_q_relations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hqx : (q : ℤ) ∣ x) :
    ∃ b u : ℤ, b ≠ 0 ∧ 0 < u ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧
      casselsCyclo q (-y) = (q : ℤ) * u ^ p ∧
      x = (q : ℤ) * b * u := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqA : (q : ℤ) ∣ y + 1 := by
    have hqpow : (q : ℤ) ∣ x ^ p := dvd_pow hqx hp.ne_zero
    have hF := Int.prime_dvd_pow_self_sub hq y
    have he : x ^ p - (y ^ q - y) = y + 1 := by rw [h]; ring
    simpa only [he] using dvd_sub hqpow hF
  have hnegA : -y - 1 = -(y + 1) := by ring
  have hqnegA : (q : ℤ) ∣ -y - 1 := by
    rw [hnegA]
    exact dvd_neg.mpr hqA
  have hprod : (y + 1) * casselsCyclo q (-y) = x ^ p := by
    have hf := int_pow_sub_one_factor q (-y)
    rw [hqo.neg_pow, hnegA] at hf
    rw [h]
    linear_combination hf
  have hA : y + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero p hx) hprod.symm
  have hSpos : 0 < casselsCyclo q (-y) := by
    exact hqo.geom_sum_pos
  have hS : casselsCyclo q (-y) ≠ 0 := ne_of_gt hSpos
  have hv := cassels_cyclo_exact_valuation q hq hq2 (-y) hqnegA
  have hqS : (q : ℤ) ∣ casselsCyclo q (-y) := by
    simpa only [hv, pow_one] using (padicValInt_dvd (p := q) (casselsCyclo q (-y)))
  obtain ⟨D, hD⟩ := hqS
  have hnqD : ¬ (q : ℤ) ∣ D := by
    intro hdiv
    have hsq : (q : ℤ) ^ 2 ∣ casselsCyclo q (-y) := by
      rw [hD, pow_two]
      exact mul_dvd_mul_left (q : ℤ) hdiv
    have hval := (padicValInt_dvd_iff_of_ne_one hq.ne_one 2
      (casselsCyclo q (-y))).mp hsq
    simp only [hS, hv, false_or] at hval
    omega
  have hD0 : D ≠ 0 := by
    intro h0
    apply hS
    simp only [hD, h0, mul_zero]
  obtain ⟨c, hc⟩ := hqx
  have hpstep : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  have hqpowstep : (q : ℤ) ^ p = (q : ℤ) * (q : ℤ) ^ (p - 1) := by
    nth_rw 1 [hpstep]
    rw [pow_succ']
  have hprod' : (y + 1) * D = (q : ℤ) ^ (p - 1) * c ^ p := by
    apply mul_left_cancel₀ hqZ.ne_zero
    calc
      (q : ℤ) * ((y + 1) * D) = (y + 1) * casselsCyclo q (-y) := by rw [hD]; ring
      _ = x ^ p := hprod
      _ = (q : ℤ) ^ p * c ^ p := by rw [hc, mul_pow]
      _ = (q : ℤ) * ((q : ℤ) ^ (p - 1) * c ^ p) := by
        rw [hqpowstep]
        ring
  have hqpA : (q : ℤ) ^ (p - 1) ∣ y + 1 := by
    apply hqZ.pow_dvd_of_dvd_mul_right (p - 1) hnqD
    rw [hprod']
    exact dvd_mul_right _ _
  obtain ⟨E, hE⟩ := hqpA
  have hE0 : E ≠ 0 := by
    intro h0
    apply hA
    simp only [hE, h0, mul_zero]
  have hED : E * D = c ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero (p - 1) hqZ.ne_zero)
    calc
      (q : ℤ) ^ (p - 1) * (E * D) = (y + 1) * D := by rw [hE]; ring
      _ = (q : ℤ) ^ (p - 1) * c ^ p := hprod'
  have hAS : y + 1 ∣ casselsCyclo q (-y) - (q : ℤ) := by
    simpa only [hnegA, neg_dvd] using cassels_cyclo_sub_dvd q (-y)
  have hg : Int.gcd E D = 1 := by
    let g : ℕ := Int.gcd E D
    have hgE : (g : ℤ) ∣ E := Int.gcd_dvd_left E D
    have hgD : (g : ℤ) ∣ D := Int.gcd_dvd_right E D
    have hgA : (g : ℤ) ∣ y + 1 := by
      rw [hE]
      exact dvd_mul_of_dvd_right hgE _
    have hgS : (g : ℤ) ∣ casselsCyclo q (-y) := by
      rw [hD]
      exact dvd_mul_of_dvd_right hgD _
    have hgd : (g : ℤ) ∣ casselsCyclo q (-y) - (q : ℤ) := dvd_trans hgA hAS
    have hgq : (g : ℤ) ∣ (q : ℤ) := by
      have he : casselsCyclo q (-y) - (casselsCyclo q (-y) - (q : ℤ)) = q := by ring
      simpa only [he] using dvd_sub hgS hgd
    have hgqN : g ∣ q := by exact_mod_cast hgq
    rcases (Nat.dvd_prime hq).mp hgqN with hg1 | hgq
    · exact hg1
    · exfalso
      apply hnqD
      simpa only [hgq] using hgD
  obtain ⟨b, u, hb, hu⟩ := cassels_coprime_power_factors p hpo E D c hE0 hD0 hg hED
  have hb0 : b ≠ 0 := by
    intro h0
    apply hE0
    simp only [hb, h0, zero_pow hp.ne_zero]
  have hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p := by rw [hE, hb]
  have hSu : casselsCyclo q (-y) = (q : ℤ) * u ^ p := by rw [hD, hu]
  have hu0 : 0 < u := by
    apply hpo.pow_pos_iff.mp
    have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    rw [hSu] at hSpos
    exact (mul_pos_iff_of_pos_left hqpos).mp hSpos
  have hxu : x = (q : ℤ) * b * u := by
    apply hpo.pow_injective
    calc
      x ^ p = (y + 1) * casselsCyclo q (-y) := hprod.symm
      _ = ((q : ℤ) ^ (p - 1) * b ^ p) * ((q : ℤ) * u ^ p) := by rw [hyb, hSu]
      _ = ((q : ℤ) * b * u) ^ p := by
        rw [mul_pow, mul_pow, hqpowstep]
        ring
  exact ⟨b, u, hb0, hu0, hyb, hSu, hxu⟩


end Catalan

end

-- Source module Catalan.Cassels.Modular
section
namespace Catalan

/-- In the field with q elements, a p-th root of unity is trivial when
p is prime and larger than q. -/
lemma cassels_prime_root_mod (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (u : ℤ) (hup : (q : ℤ) ∣ u ^ p - 1) :
    (q : ℤ) ∣ u - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (u : ZMod q) ^ p = 1 := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ p - 1) q).mpr hup
  have hu0 : (u : ZMod q) ≠ 0 := by
    intro h0
    simp [h0, hp.ne_zero] at hz
  have hordp : orderOf (u : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hz
  have hordq : orderOf (u : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hu0
  have hord1 : orderOf (u : ZMod q) = 1 := by
    rcases (Nat.dvd_prime hp).mp hordp with h1 | heq
    · exact h1
    · rw [heq] at hordq
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hordq
      omega
  have hu1 : (u : ZMod q) = 1 := orderOf_eq_one_iff.mp hord1
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 1) q).mp
  simp only [Int.cast_sub, Int.cast_one, hu1, sub_self]


end Catalan

end

-- Source module Catalan.Cassels.LowerBound
section
namespace Catalan

lemma cassels_lower_bound_from_relations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) (x y b u : ℤ)
    (hb : b ≠ 0) (hu : 0 < u)
    (hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p)
    (hsu : casselsCyclo q (-y) = (q : ℤ) * u ^ p)
    (hxu : x = (q : ℤ) * b * u) :
    (q : ℤ) ^ (p - 1) + q ≤ |x| := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp4 : 4 ≤ p := by omega
  have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hbabs : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have hbpow : (1 : ℤ) ≤ |b| ^ p := one_le_pow₀ hbabs
  have hyabs : |y + 1| = (q : ℤ) ^ (p - 1) * |b| ^ p := by
    rw [hyb, abs_mul, abs_pow, abs_pow, abs_of_pos hqpos]
  have hqpow : (q : ℤ) ^ (p - 1) ≤ |y + 1| := by
    rw [hyabs]
    nlinarith [pow_pos hqpos (p - 1)]
  have hqsq : (q : ℤ) ^ 2 ≤ |y + 1| :=
    (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (by omega : 2 ≤ p - 1)).trans hqpow
  have hyadd : |y + 1| ≤ |y| + 1 := by simpa only [abs_one] using abs_add_le y 1
  have hY : (q : ℤ) + 2 ≤ |y| := by
    nlinarith [sq_nonneg ((q : ℤ) - 2)]
  have hnegA : -y - 1 = -(y + 1) := by ring
  have hu1 : 1 < u := by
    by_contra hle
    have hueq : u = 1 := by omega
    have hf := int_pow_sub_one_factor q (-y)
    rw [hsu, hueq, one_pow, mul_one] at hf
    have heq : (-y) ^ q = (-y - 1) * (q : ℤ) + 1 := by linarith
    have hupper : |y| ^ q ≤ (q : ℤ) * (|y| + 1) + 1 := by
      calc
        |y| ^ q = |(-y) ^ q| := by rw [abs_pow, abs_neg]
        _ = |(-y - 1) * (q : ℤ) + 1| := congrArg abs heq
        _ ≤ |(-y - 1) * (q : ℤ)| + |1| := abs_add_le _ _
        _ = (q : ℤ) * |y + 1| + 1 := by
          rw [abs_mul, hnegA, abs_neg, abs_of_pos hqpos, abs_one]
          ring
        _ ≤ (q : ℤ) * (|y| + 1) + 1 := by gcongr
    have hlower : |y| ^ 2 ≤ |y| ^ q :=
      pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ |y|) hq.two_le
    nlinarith [mul_nonneg (abs_nonneg y) (show 0 ≤ |y| - (q : ℤ) - 2 by omega)]
  have hqpowA : (q : ℤ) ^ (p - 1) ∣ -y - 1 := by
    rw [hnegA, dvd_neg, hyb]
    exact dvd_mul_right _ _
  have hd : (q : ℤ) ^ (p - 1) ∣ (q : ℤ) * (u ^ p - 1) := by
    have he : casselsCyclo q (-y) - (q : ℤ) = (q : ℤ) * (u ^ p - 1) := by
      rw [hsu]
      ring
    simpa only [he] using dvd_trans hqpowA (cassels_cyclo_sub_dvd q (-y))
  have hpstep : p - 1 = (p - 2) + 1 := by omega
  have hqpowstep : (q : ℤ) ^ (p - 1) = (q : ℤ) * (q : ℤ) ^ (p - 2) := by
    rw [hpstep, pow_succ']
  have hd' : (q : ℤ) ^ (p - 2) ∣ u ^ p - 1 := by
    rwa [hqpowstep, mul_dvd_mul_iff_left hqZ.ne_zero] at hd
  have hqup : (q : ℤ) ∣ u ^ p - 1 :=
    dvd_trans (dvd_pow_self (q : ℤ) (by omega : p - 2 ≠ 0)) hd'
  have hqu : (q : ℤ) ∣ u - 1 := cassels_prime_root_mod p q hp hq hqp u hqup
  have hnqS : ¬ (q : ℤ) ∣ casselsCyclo p u := by
    intro hqS
    have hqdiff : (q : ℤ) ∣ casselsCyclo p u - (p : ℤ) :=
      dvd_trans hqu (cassels_cyclo_sub_dvd p u)
    have hqpdvd : (q : ℤ) ∣ (p : ℤ) := by
      have he : casselsCyclo p u - (casselsCyclo p u - (p : ℤ)) = p := by ring
      simpa only [he] using dvd_sub hqS hqdiff
    have hqpdvdN : q ∣ p := by exact_mod_cast hqpdvd
    rcases (Nat.dvd_prime hp).mp hqpdvdN with he | he
    · exact hq.ne_one he
    · omega
  have hdU : (q : ℤ) ^ (p - 2) ∣ u - 1 := by
    apply hqZ.pow_dvd_of_dvd_mul_right (p - 2) hnqS
    rw [← int_pow_sub_one_factor p u]
    exact hd'
  have hlu : (q : ℤ) ^ (p - 2) + 1 ≤ u := by
    have := Int.le_of_dvd (by omega : 0 < u - 1) hdU
    omega
  have hxabs : |x| = (q : ℤ) * |b| * u := by
    rw [hxu, abs_mul, abs_mul, abs_of_pos hqpos, abs_of_pos hu]
  calc
    (q : ℤ) ^ (p - 1) + q = (q : ℤ) * ((q : ℤ) ^ (p - 2) + 1) := by
      rw [hqpowstep]
      ring
    _ ≤ (q : ℤ) * u := mul_le_mul_of_nonneg_left hlu hqpos.le
    _ = (q : ℤ) * 1 * u := by ring
    _ ≤ (q : ℤ) * |b| * u := by gcongr
    _ = |x| := hxabs.symm


end Catalan

end

-- Source module Catalan.Cassels.CoefficientBounds
section
open scoped BigOperators

namespace Catalan

lemma casselsCoeff_real_eq (p q k : ℕ) (hq0 : 0 < q) :
    (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ) := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq0)
  have hfactor : ∀ i : ℕ,
      (p : ℚ) - (i : ℚ) * (q : ℚ) =
        (q : ℚ) * ((p : ℚ) / (q : ℚ) - (i : ℚ)) := by
    intro i
    field_simp
  have hprod :
      (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) =
        (q : ℚ) ^ k *
          (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))) := by
    rw [show (∏ i ∈ Finset.range k, ((p : ℚ) - (i : ℚ) * (q : ℚ))) =
        ∏ i ∈ Finset.range k,
          ((q : ℚ) * ((p : ℚ) / (q : ℚ) - (i : ℚ))) by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hfactor i]]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp [Finset.card_range]
  have hrat : casselsCoeff p q k =
      (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))) /
        (k.factorial : ℚ) := by
    unfold casselsCoeff
    rw [hprod]
    field_simp
  rw [hrat]
  rw [Rat.cast_div_of_ne_zero]
  · simp
  · exact_mod_cast (Rat.den_ne_zero
      (∏ i ∈ Finset.range k, ((p : ℚ) / (q : ℚ) - (i : ℚ))))
  · simpa using (Nat.factorial_ne_zero k)

lemma cassels_coeff_cutoff_aux (alpha : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ alpha) (hhi : alpha ≤ (m : ℝ)) :
    |(∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) /
        ((m + 1).factorial : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hfacpos : 0 < (m.factorial : ℝ) := by positivity
  have hfac_succ : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    norm_num
  have hprod_nonneg :
      0 ≤ ∏ i ∈ Finset.range m, (alpha - (i : ℝ)) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hi_le_pred : i ≤ m - 1 := Nat.le_pred_of_lt hi_lt
    have hi_le_alpha : (i : ℝ) ≤ alpha := by
      calc
        (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le_pred
        _ = (m : ℝ) - 1 := by norm_num [Nat.cast_sub hm]
        _ ≤ alpha := hlo
    exact sub_nonneg.mpr hi_le_alpha
  have hprod_le :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) ≤
        ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hi_le_pred : i ≤ m - 1 := Nat.le_pred_of_lt hi_lt
      have hi_le_alpha : (i : ℝ) ≤ alpha := by
        calc
          (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hi_le_pred
          _ = (m : ℝ) - 1 := by norm_num [Nat.cast_sub hm]
          _ ≤ alpha := hlo
      exact sub_nonneg.mpr hi_le_alpha
    · intro i hi
      exact sub_le_sub_right hhi _
  have hprod_factorial :
      ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) = (m.factorial : ℝ) := by
    have hterm : ∀ i ∈ Finset.range m,
        ((m : ℝ) - (i : ℝ)) = ((m - i : ℕ) : ℝ) := by
      intro i hi
      have hi_le : i ≤ m := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [Nat.cast_sub hi_le]
    rw [show (∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ))) =
        ∏ i ∈ Finset.range m, ((m - i : ℕ) : ℝ) by
      apply Finset.prod_congr rfl
      intro i hi
      exact hterm i hi]
    have hnat : ∏ i ∈ Finset.range m, (m - i) = m.factorial := by
      rw [← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose]
      simp
    exact_mod_cast hnat
  have hprod_le_fac :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) ≤ (m.factorial : ℝ) := by
    rw [← hprod_factorial]
    exact hprod_le
  have hlast_abs : |alpha - (m : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsplit :
      (∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) =
        (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) * (alpha - (m : ℝ)) := by
    rw [Finset.prod_range_succ]
  have hdenpos : 0 < ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    positivity
  have hnum :
      (∏ i ∈ Finset.range m, (alpha - (i : ℝ))) * |alpha - (m : ℝ)| ≤
        (m.factorial : ℝ) * 1 := by
    exact mul_le_mul hprod_le_fac hlast_abs (abs_nonneg _) hfacpos.le
  calc
    |(∏ i ∈ Finset.range (m + 1), (alpha - (i : ℝ))) /
        ((m + 1).factorial : ℝ)| =
        ((∏ i ∈ Finset.range m, (alpha - (i : ℝ))) *
          |alpha - (m : ℝ)|) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
      rw [abs_div, hsplit, abs_mul, abs_of_nonneg hprod_nonneg, hfac_succ,
        abs_of_pos hdenpos]
    _ ≤ ((m.factorial : ℝ) * 1) /
          (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
      exact div_le_div_of_nonneg_right hnum hdenpos.le
    _ = 1 / ((m : ℝ) + 1) := by
      field_simp

lemma cassels_coeff_cutoff_bound (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ)) :
    |(casselsCoeff p q (m + 1) : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  rw [casselsCoeff_real_eq p q (m + 1) hq0]
  exact cassels_coeff_cutoff_aux ((p : ℝ) / (q : ℝ)) m hm hlo hhi

end Catalan

end

-- Source module Catalan.Cassels.TaylorBound
section
open scoped BigOperators Topology
open Set

namespace Catalan

lemma hasDerivAt_shifted_rpow_product (α : ℝ) (k : ℕ) (s : ℝ)
    (hs : 0 < 1 + s) :
    HasDerivAt
      (fun x : ℝ => (∏ i ∈ Finset.range k, (α - (i : ℝ))) *
        Real.rpow (1 + x) (α - (k : ℝ)))
      ((∏ i ∈ Finset.range (k + 1), (α - (i : ℝ))) *
        Real.rpow (1 + s) (α - ((k + 1 : ℕ) : ℝ))) s := by
  have h := (((hasDerivAt_id s).const_add 1).rpow_const
    (p := α - (k : ℝ)) (Or.inl (ne_of_gt hs))).const_mul
      (∏ i ∈ Finset.range k, (α - (i : ℝ)))
  simpa only [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
    sub_add_eq_sub_sub, Real.rpow_eq_pow, id_eq, one_mul, mul_assoc] using h

lemma iteratedDerivWithin_shifted_rpow (α : ℝ) (k : ℕ) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hpos : ∀ x ∈ S, 0 < 1 + x)
    (s : ℝ) (hs : s ∈ S) :
    iteratedDerivWithin k (fun x : ℝ => Real.rpow (1 + x) α) S s =
      (∏ i ∈ Finset.range k, (α - (i : ℝ))) *
        Real.rpow (1 + s) (α - (k : ℝ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (fun x hx => ih x hx) (ih s hs)]
    exact (hasDerivAt_shifted_rpow_product α k s (hpos s hs)).hasDerivWithinAt.derivWithin
      (hS s hs)

lemma contDiffOn_shifted_rpow (α : ℝ) (n : WithTop ℕ∞) (S : Set ℝ)
    (hpos : ∀ x ∈ S, 0 < 1 + x) :
    ContDiffOn ℝ n (fun x : ℝ => Real.rpow (1 + x) α) S := by
  exact (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne
    (fun x hx => ne_of_gt (hpos x hx))

lemma taylorWithinEval_eq_casselsTaylor_of_coeff (p q m : ℕ)
    (hformula : ∀ k : ℕ, (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ))
    (S : Set ℝ) (hS : UniqueDiffOn ℝ S)
    (hpos : ∀ x ∈ S, 0 < 1 + x) (hzero : (0 : ℝ) ∈ S) (t : ℝ) :
    taylorWithinEval (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ)))
      m S 0 t = casselsTaylor p q m t := by
  rw [taylor_within_apply, casselsTaylor]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_shifted_rpow _ _ S hS hpos 0 hzero, hformula k]
  simp only [sub_zero, add_zero, Real.rpow_eq_pow, Real.one_rpow, mul_one, smul_eq_mul]
  ring

lemma cassels_rpow_le_inv_sq (x b γ : ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbx : b ≤ x)
    (hglo : -2 ≤ γ) (hghi : γ ≤ 0) :
    Real.rpow x γ ≤ 1 / b ^ 2 := by
  calc
    Real.rpow x γ ≤ b ^ γ := Real.rpow_le_rpow_of_nonpos hb hbx hghi
    _ ≤ b ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 hglo
    _ = 1 / b ^ 2 := by norm_num [Real.rpow_neg hb.le, one_div]

lemma cassels_power_taylor_bound_of_coeff
    (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ))
    (hformula : ∀ k : ℕ, (casselsCoeff p q k : ℝ) =
      (∏ i ∈ Finset.range k, ((p : ℝ) / (q : ℝ) - (i : ℝ))) /
        (k.factorial : ℝ))
    (hcoeff : |(casselsCoeff p q (m + 1) : ℝ)| ≤ 1 / ((m : ℝ) + 1))
    (t : ℝ) (ht : |t| < 1) :
    |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
  clear hq0
  by_cases ht0 : t = 0
  · subst t
    have htaylor0 : casselsTaylor p q m 0 = 1 := by
      rw [casselsTaylor, Finset.sum_eq_single 0]
      · simp [hformula 0]
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    simp [htaylor0]
  have h0t : (0 : ℝ) ≠ t := Ne.symm ht0
  have hb : 0 < 1 - |t| := sub_pos.mpr ht
  have hS : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc h0t
  have hlower : ∀ x ∈ uIcc (0 : ℝ) t, -|t| ≤ x := by
    intro x hx
    exact (le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hx.1
  have hpos : ∀ x ∈ uIcc (0 : ℝ) t, 0 < 1 + x := by
    intro x hx
    have hxlo := hlower x hx
    linarith
  have hf : ContDiffOn ℝ (m + 1)
      (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ))) (uIcc 0 t) :=
    contDiffOn_shifted_rpow _ _ _ hpos
  have hd : DifferentiableOn ℝ
      (iteratedDerivWithin m
        (fun x : ℝ => Real.rpow (1 + x) ((p : ℝ) / (q : ℝ))) (uIcc 0 t))
      (uIcc 0 t) := by
    apply hf.differentiableOn_iteratedDerivWithin _ hS
    norm_cast
    omega
  obtain ⟨x, hx, hrem⟩ := taylor_mean_remainder_lagrange h0t hf.of_succ
    (hd.mono Ioo_subset_Icc_self)
  have hxS : x ∈ uIcc (0 : ℝ) t := ⟨hx.1.le, hx.2.le⟩
  rw [taylorWithinEval_eq_casselsTaylor_of_coeff p q m hformula _ hS hpos
    left_mem_uIcc t, iteratedDerivWithin_shifted_rpow _ _ _ hS hpos x hxS] at hrem
  simp only [sub_zero] at hrem
  have hrem' : Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t =
      (casselsCoeff p q (m + 1) : ℝ) *
        Real.rpow (1 + x) ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) *
        t ^ (m + 1) := by
    rw [hrem, hformula (m + 1)]
    ring
  have hrpow : Real.rpow (1 + x)
      ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ 1 / (1 - |t|) ^ 2 := by
    apply cassels_rpow_le_inv_sq _ _ _ hb
    · linarith [abs_nonneg t]
    · linarith [hlower x hxS]
    · push_cast
      linarith
    · push_cast
      linarith
  have hrpow0 : 0 ≤ Real.rpow (1 + x)
      ((p : ℝ) / (q : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (hpos x hxS).le _
  rw [hrem', abs_mul, abs_mul, abs_of_nonneg hrpow0, abs_pow]
  calc
    _ ≤ (1 / ((m : ℝ) + 1)) * (1 / (1 - |t|) ^ 2) * |t| ^ (m + 1) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg t) _)
      exact mul_le_mul hcoeff hrpow hrpow0 (by positivity)
    _ = |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end Catalan

end

-- Source module Catalan.Cassels.RootCorrection
section
namespace Catalan

lemma cassels_rpow_sub_le {r L A B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hL : 0 < L) (hA : L ≤ A) (hB : L ≤ B) :
    |Real.rpow B r - Real.rpow A r| ≤
      (r * Real.rpow L (r - 1)) * |B - A| := by
  have hd : ∀ x ∈ Set.Ici L,
      HasDerivWithinAt (fun x : ℝ => Real.rpow x r)
        (r * Real.rpow x (r - 1)) (Set.Ici L) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hL.trans_le hx)))).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ici L,
      ‖r * Real.rpow x (r - 1)‖ ≤ r * Real.rpow L (r - 1) := by
    intro x hx
    simp only [Real.rpow_eq_pow]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hr0 (Real.rpow_nonneg (hL.le.trans hx) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hL hx (sub_nonpos.mpr hr1)) hr0
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici L) hA hB

lemma cassels_root_inputs_lower (p : ℕ) (hpodd : Odd p)
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    0 < (1 - |t|) ^ p ∧
      (1 - |t|) ^ p ≤ (1 + t) ^ p ∧
      (1 - |t|) ^ p ≤ (1 + t) ^ p - t ^ p := by
  have hb : 0 < 1 - |t| := by linarith
  have hb1 : 1 - |t| ≤ 1 := by linarith [abs_nonneg t]
  have hba : 1 - |t| ≤ 1 + t := by linarith [neg_abs_le t]
  have hA : (1 - |t|) ^ p ≤ (1 + t) ^ p := pow_le_pow_left₀ hb.le hba p
  refine ⟨pow_pos hb p, hA, ?_⟩
  by_cases ht0 : 0 ≤ t
  · have hp0 : p ≠ 0 := by rcases hpodd with ⟨k, hk⟩; omega
    have hbin := pow_add_pow_le (x := (1 : ℝ)) (y := t) (n := p)
      zero_le_one ht0 hp0
    have hbp : (1 - |t|) ^ p ≤ 1 := pow_le_one₀ hb.le hb1
    simp only [one_pow] at hbin
    linarith
  · have htp : t ^ p ≤ 0 := hpodd.pow_nonpos (le_of_not_ge ht0)
    linarith

lemma cassels_power_absorption (p m : ℕ) (hmp : m + 1 ≤ p)
    (α u b : ℝ) (hu : 0 ≤ u) (hb : 0 < b) (hb1 : b ≤ 1) (hub : u ≤ b)
    (hlo : (m : ℝ) - 1 ≤ α) :
    u ^ p * Real.rpow b (α - (p : ℝ)) ≤ u ^ (m + 1) / b ^ 2 := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hmp
  have hcast : (p : ℝ) = (m : ℝ) + 1 + (N : ℝ) := by exact_mod_cast hN
  calc
    u ^ p * b ^ (α - (p : ℝ)) =
        (u ^ (m + 1) * u ^ N) * b ^ (α - (p : ℝ)) := by
      rw [hN, pow_add]
    _ ≤ (u ^ (m + 1) * b ^ N) * b ^ (α - (p : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hub N) (pow_nonneg hu _))
        (Real.rpow_nonneg hb.le _)
    _ = u ^ (m + 1) * b ^ (α - (m : ℝ) - 1) := by
      rw [mul_assoc, ← Real.rpow_natCast b N, ← Real.rpow_add hb]
      congr 2
      linarith
    _ ≤ u ^ (m + 1) * b ^ (-2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)) (pow_nonneg hu _)
    _ = u ^ (m + 1) / b ^ 2 := by
      rw [Real.rpow_neg hb.le, Real.rpow_ofNat]
      rfl

lemma cassels_root_correction_bound
    (p q m : ℕ) (hpodd : Odd p) (hq0 : 0 < q) (hmp : m + 1 ≤ p)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤
      |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hr0 : 0 ≤ (1 : ℝ) / q := le_of_lt (one_div_pos.mpr hq)
  have hr1 : (1 : ℝ) / q ≤ 1 := (div_le_one hq).mpr hq1
  have hb : 0 < 1 - |t| := by linarith
  have ha : 0 < 1 + t := by linarith [neg_abs_le t]
  obtain ⟨hL, hA, hB⟩ := cassels_root_inputs_lower p hpodd t ht
  have hroot := cassels_rpow_sub_le hr0 hr1 hL hA hB
  have hAr : Real.rpow ((1 + t) ^ p) ((1 : ℝ) / q) =
      Real.rpow (1 + t) ((p : ℝ) / q) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have hLr : Real.rpow ((1 - |t|) ^ p) ((1 : ℝ) / q - 1) =
      Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ)) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    ring
  have hdiff : |((1 + t) ^ p - t ^ p) - (1 + t) ^ p| = |t| ^ p := by
    rw [sub_sub_cancel_left, abs_neg, abs_pow]
  rw [hAr, hLr, hdiff] at hroot
  have habs := cassels_power_absorption p m hmp ((p : ℝ) / q) |t| (1 - |t|)
    (abs_nonneg t) hb (by linarith [abs_nonneg t]) (by linarith) hlo
  unfold casselsF
  calc
    |Real.rpow ((1 + t) ^ p - t ^ p) ((1 : ℝ) / q) -
        Real.rpow (1 + t) ((p : ℝ) / q)|
      ≤ ((1 : ℝ) / q * Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ))) * |t| ^ p := hroot
    _ = ((1 : ℝ) / q) *
        (|t| ^ p * Real.rpow (1 - |t|) ((p : ℝ) / q - (p : ℝ))) := by ring
    _ ≤ ((1 : ℝ) / q) * (|t| ^ (m + 1) / (1 - |t|) ^ 2) :=
      mul_le_mul_of_nonneg_left habs hr0
    _ = |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

end Catalan

end

-- Source module Catalan.Cassels.RemainderArithmetic
section
namespace Catalan

/-- The arithmetic bounds needed by the two analytic estimates. -/
lemma cassels_index_bounds (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) :
    3 ≤ q ∧ Odd p ∧ 2 ≤ casselsIndex p q ∧ casselsIndex p q + 1 ≤ p ∧
      (casselsIndex p q : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ) ∧
      (p : ℝ) / (q : ℝ) < (casselsIndex p q : ℝ) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hd : 1 ≤ p / q := Nat.div_pos (Nat.le_of_lt hqp) hq.pos
  have hmul : q * (p / q) ≤ p := Nat.mul_div_le p q
  have h3d : 3 * (p / q) ≤ q * (p / q) :=
    Nat.mul_le_mul_right (p / q) hq3
  have hm : 2 ≤ casselsIndex p q := by unfold casselsIndex; omega
  have hmp : casselsIndex p q + 1 ≤ p := by unfold casselsIndex; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlo : (casselsIndex p q : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hqR).mpr
    have hmulR : (q : ℝ) * (p / q : ℕ) ≤ (p : ℝ) := by exact_mod_cast hmul
    simp only [casselsIndex, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    nlinarith
  have hupper : p < (p / q + 1) * q := by
    have hmod := Nat.mod_lt p hq.pos
    have hdecomp := Nat.mod_add_div p q
    nlinarith
  have hhi : (p : ℝ) / (q : ℝ) < (casselsIndex p q : ℝ) := by
    apply (div_lt_iff₀ hqR).mpr
    exact_mod_cast hupper
  exact ⟨hq3, hp.odd_of_ne_two hp2, hm, hmp, hlo, hhi⟩

/-- Combine the two estimates using q≥3 and m+1≥3. -/
lemma cassels_remainder_of_bounds (p q m : ℕ) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (t : ℝ) (ht : |t| < 1)
    (hTaylor : |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) -
        casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2))
    (hRoot : |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤
      |t| ^ (m + 1) / ((q : ℝ) * (1 - |t|) ^ 2)) :
    |casselsF p q t - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (1 - |t|) ^ 2 := by
  let R : ℝ := |t| ^ (m + 1) / (1 - |t|) ^ 2
  have hR : 0 ≤ R := div_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hmR : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show 3 ≤ m + 1 by omega)
  have hRoot' : |casselsF p q t - Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))| ≤ R / 3 := by
    apply hRoot.trans
    change _ ≤ (|t| ^ (m + 1) / (1 - |t|) ^ 2) / 3
    rw [div_div, mul_comm ((1 - |t|) ^ 2) 3]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))
      (mul_le_mul_of_nonneg_right hqR (sq_nonneg _))
  have hTaylor' : |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤ R / 3 := by
    apply hTaylor.trans
    change _ ≤ (|t| ^ (m + 1) / (1 - |t|) ^ 2) / 3
    rw [div_div, mul_comm ((1 - |t|) ^ 2) 3]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))
      (mul_le_mul_of_nonneg_right hmR (sq_nonneg _))
  have htri := abs_sub_le (casselsF p q t)
    (Real.rpow (1 + t) ((p : ℝ) / (q : ℝ))) (casselsTaylor p q m t)
  change _ ≤ R
  linarith


end Catalan

end

-- Source module Catalan.Cassels.Remainder
section
open scoped BigOperators

namespace Catalan

/-- The finite Taylor estimate with its coefficient premises discharged. -/
lemma cassels_power_taylor_bound
    (p q m : ℕ) (hq0 : 0 < q) (hm : 1 ≤ m)
    (hlo : (m : ℝ) - 1 ≤ (p : ℝ) / (q : ℝ))
    (hhi : (p : ℝ) / (q : ℝ) ≤ (m : ℝ))
    (t : ℝ) (ht : |t| < 1) :
    |Real.rpow (1 + t) ((p : ℝ) / (q : ℝ)) - casselsTaylor p q m t| ≤
      |t| ^ (m + 1) / (((m : ℝ) + 1) * (1 - |t|) ^ 2) := by
  exact cassels_power_taylor_bound_of_coeff p q m hq0 hm hlo hhi
    (fun k => casselsCoeff_real_eq p q k hq0)
    (cassels_coeff_cutoff_bound p q m hq0 hm hlo hhi) t ht

/-- The uniform Cassels remainder bound, with the original signature.
Both signs of t and both endpoints of the closed half interval are included. -/
lemma cassels_remainder_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (t : ℝ) (ht : |t| ≤ (1 : ℝ) / 2) :
    |casselsF p q t - casselsTaylor p q (casselsIndex p q) t| ≤
      |t| ^ (casselsIndex p q + 1) / (1 - |t|) ^ 2 := by
  obtain ⟨hq3, hpodd, hm2, hmp, hlo, hhi⟩ :=
    cassels_index_bounds p q hp hq hp2 hq2 hqp
  have ht1 : |t| < 1 := lt_of_le_of_lt ht (by norm_num)
  exact cassels_remainder_of_bounds p q (casselsIndex p q) hq3 hm2 t ht1
    (cassels_power_taylor_bound p q (casselsIndex p q) hq.pos (by omega)
      hlo hhi.le t ht1)
    (cassels_root_correction_bound p q (casselsIndex p q) hpodd hq.pos
      hmp hlo t ht)


end Catalan

end

-- Source module Catalan.Cassels.ErrorBound
section
open scoped BigOperators

namespace Catalan

lemma cassels_index_mul_gt (p q : ℕ) (hq : 0 < q) :
    p < casselsIndex p q * q := by
  have hmod := Nat.mod_lt p hq
  have hdecomp := Nat.mod_add_div p q
  unfold casselsIndex
  nlinarith

lemma cassels_scaled_power (a : ℝ) (ha : a ≠ 0) (q m k : ℕ) (hk : k ≤ m) :
    a ^ (m * q) * (1 / a ^ q) ^ k = a ^ (q * (m - k)) := by
  have he : q * (m - k) + q * k = m * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm]
  rw [one_div, inv_pow, ← pow_mul, ← he, pow_add]
  exact mul_inv_cancel_right₀ (pow_ne_zero _ ha) _

lemma cassels_error_real_identity (p q : ℕ) (a y : ℤ)
    (ha : (a : ℝ) ≠ 0) (hmq : p ≤ casselsIndex p q * q)
    (hF : casselsF p q (1 / (a : ℝ) ^ q) = (y : ℝ) / (a : ℝ) ^ p) :
    (casselsError p q a y : ℝ) =
      (a : ℝ) ^ (casselsIndex p q * q) *
        (casselsF p q (1 / (a : ℝ) ^ q) -
          casselsTaylor p q (casselsIndex p q) (1 / (a : ℝ) ^ q)) := by
  unfold casselsError casselsTaylor
  push_cast
  rw [hF, mul_sub, Finset.mul_sum]
  congr 1
  · have he := Nat.sub_add_cancel hmq
    conv_rhs => rw [← he, pow_add]
    field_simp
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ casselsIndex p q := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← mul_assoc, mul_comm ((a : ℝ) ^ _) (casselsCoeff p q k : ℝ), mul_assoc,
      cassels_scaled_power (a : ℝ) ha q (casselsIndex p q) k hk']

lemma cassels_root_identification (p q : ℕ) (hpodd : Odd p) (hqodd : Odd q)
    (hq0 : q ≠ 0) (x y a : ℝ) (ha : a ≠ 0)
    (hxa : x - 1 = a ^ q) (h : x ^ p = y ^ q + 1)
    (ht : |1 / a ^ q| ≤ (1 : ℝ) / 2) :
    casselsF p q (1 / a ^ q) = y / a ^ p := by
  have hx : 1 + 1 / a ^ q = x / a ^ q := by
    apply (eq_div_iff (pow_ne_zero _ ha)).mpr
    field_simp
    linarith
  have he : (y / a ^ p) ^ q = (1 + 1 / a ^ q) ^ p - (1 / a ^ q) ^ p := by
    rw [hx]
    simp only [div_pow, one_pow, ← pow_mul, Nat.mul_comm p q]
    rw [← sub_div]
    congr 1
    linarith
  obtain ⟨hL, _, hB⟩ := cassels_root_inputs_lower p hpodd (1 / a ^ q) ht
  have hy : 0 < y / a ^ p := hqodd.pow_pos_iff.mp (he ▸ hL.trans_le hB)
  unfold casselsF
  rw [← he, one_div]
  exact Real.pow_rpow_inv_natCast hy.le hq0

lemma cassels_abs_power_lower (a : ℝ) (q : ℕ) (ha : 2 ≤ |a|) (hq : 3 ≤ q) :
    8 ≤ |a| ^ q := by
  have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
  have h2 : (2 : ℝ) ^ q ≤ |a| ^ q := pow_le_pow_left₀ (by norm_num) ha q
  norm_num at h1
  exact h1.trans h2

lemma cassels_abs_x_bounds (a x : ℝ) (q : ℕ) (hx : x - 1 = a ^ q) :
    |a| ^ q - 1 ≤ |x| ∧ |x| ≤ |a| ^ q + 1 := by
  have h1 := abs_sub x 1
  have h2 := abs_add_le (x - 1) 1
  rw [hx, abs_pow, abs_one] at h1
  rw [sub_add_cancel, hx, abs_pow, abs_one] at h2
  exact ⟨by linarith, h2⟩

lemma cassels_geometric_scaled_bound (A : ℝ) (m : ℕ) (hA : 8 ≤ A) :
    A ^ m * ((1 / A) ^ (m + 1) / (1 - 1 / A) ^ 2) = A / (A - 1) ^ 2 := by
  have hA0 : A ≠ 0 := by linarith
  have hA1 : A - 1 ≠ 0 := by linarith
  rw [pow_succ, mul_div_assoc, ← mul_assoc]
  have hc : A ^ m * (1 / A) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel hA0, one_pow]
  rw [hc, one_mul]
  field_simp

lemma cassels_geometric_comparison (A X : ℝ) (hA : 8 ≤ A)
    (hXlo : A - 1 ≤ X) (hXhi : X ≤ A + 1) :
    A / (A - 1) ^ 2 ≤ 1 / (X - 3) := by
  have hA1 : 0 < A - 1 := by linarith
  have hA2 : 0 < A - 2 := by linarith
  have hX3 : 0 < X - 3 := by linarith
  calc
    A / (A - 1) ^ 2 ≤ 1 / (A - 2) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hA1) hA2).mpr
      nlinarith
    _ ≤ 1 / (X - 3) := by
      exact one_div_le_one_div_of_le hX3 (by linarith)

lemma cassels_error_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y a : ℤ) (ha : 2 ≤ |a|) (hxa : x - 1 = a ^ q)
    (h : x ^ p = y ^ q + 1) :
    |casselsError p q a y| ≤ 1 / (((|x| : ℤ) : ℚ) - 3) := by
  have haR : (2 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at haR
    norm_num at haR
  have hxaR : (x : ℝ) - 1 = (a : ℝ) ^ q := by exact_mod_cast hxa
  have hR : (x : ℝ) ^ p = (y : ℝ) ^ q + 1 := by exact_mod_cast h
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let A : ℝ := |(a : ℝ)| ^ q
  have hA : 8 ≤ A := cassels_abs_power_lower (a : ℝ) q haR hq3
  have hA0 : 0 < A := by linarith
  have htA : |1 / (a : ℝ) ^ q| = 1 / A := by
    simp only [abs_div, abs_one, abs_pow, A]
  have ht : |1 / (a : ℝ) ^ q| ≤ (1 : ℝ) / 2 := by
    rw [htA]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hF := cassels_root_identification p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) hq.ne_zero (x : ℝ) (y : ℝ) (a : ℝ) ha0 hxaR hR ht
  have hE := cassels_error_real_identity p q a y ha0
    (cassels_index_mul_gt p q hq.pos).le hF
  have hrem := cassels_remainder_bound p q hp hq hp2 hq2 hqp
    (1 / (a : ℝ) ^ q) ht
  have hscale : |(a : ℝ) ^ (casselsIndex p q * q)| = A ^ casselsIndex p q := by
    rw [abs_pow, Nat.mul_comm, pow_mul]
  have hbound : |(casselsError p q a y : ℝ)| ≤
      A / (A - 1) ^ 2 := by
    rw [hE, abs_mul, hscale]
    calc
      _ ≤ A ^ casselsIndex p q *
          (|1 / (a : ℝ) ^ q| ^ (casselsIndex p q + 1) /
            (1 - |1 / (a : ℝ) ^ q|) ^ 2) :=
        mul_le_mul_of_nonneg_left hrem (pow_nonneg hA0.le _)
      _ = A / (A - 1) ^ 2 := by
        rw [htA]
        exact cassels_geometric_scaled_bound A (casselsIndex p q) hA
  obtain ⟨hXlo, hXhi⟩ := cassels_abs_x_bounds (a : ℝ) (x : ℝ) q hxaR
  have hfinal := hbound.trans (cassels_geometric_comparison A |(x : ℝ)| hA hXlo hXhi)
  exact_mod_cast hfinal


end Catalan

end

-- Source module Catalan.Cassels.DenominatorDefs
section
open scoped BigOperators

namespace Catalan

/-- The signed numerator product of the generalized binomial coefficient. -/
def casselsNumProd (p q k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, ((p : ℤ) - (i : ℤ) * (q : ℤ))

/-- The factorial after removing its full `q`-power. -/
def casselsFactorialCore (q k : ℕ) : ℕ :=
  k.factorial / q ^ padicValNat q k.factorial

/-- The candidate integral numerator; exactness is proved separately. -/
def casselsCoeffNum (p q k : ℕ) : ℤ :=
  casselsNumProd p q k / (casselsFactorialCore q k : ℤ)

end Catalan

end

-- Source module Catalan.Cassels.FactorialCore
section
open scoped BigOperators

namespace Catalan

theorem cassels_factorial_core_spec
    (q k : ℕ) (hq : q.Prime) :
    0 < casselsFactorialCore q k ∧
    k.factorial = q ^ padicValNat q k.factorial * casselsFactorialCore q k ∧
    (¬ q ∣ casselsFactorialCore q k) ∧
    q.Coprime (casselsFactorialCore q k) := by
  let n : ℕ := k.factorial
  let e : ℕ := padicValNat q n
  let u : ℕ := n / q ^ e
  have hn : 0 < n := by
    dsimp [n]
    exact Nat.factorial_pos k
  have hpow : q ^ e ∣ n := by
    exact (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hn.ne').2 le_rfl
  have hdecomp : n = q ^ e * u := by
    dsimp [u]
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hpow).symm
  have hu : 0 < u := by
    by_contra h
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos h
    rw [hu0, mul_zero] at hdecomp
    exact hn.ne' hdecomp
  have hnot : ¬ q ∣ u := by
    intro hqu
    have hmul : q ^ e * q ∣ q ^ e * u := Nat.mul_dvd_mul_left _ hqu
    have hs : q ^ (e + 1) ∣ n := by
      rw [pow_succ, hdecomp]
      exact hmul
    have hle : e + 1 ≤ padicValNat q n :=
      (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hn.ne').1 hs
    exact (Nat.not_succ_le_self e) hle
  have hcop : q.Coprime u := hq.coprime_iff_not_dvd.2 hnot
  simpa only [casselsFactorialCore, n, e, u] using ⟨hu, hdecomp, hnot, hcop⟩

theorem cassels_numProd_not_dvd
    (p q k : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ (q : ℤ) ∣ casselsNumProd p q k := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  unfold casselsNumProd
  apply hqZ.not_dvd_finsetProd
  intro i hi hdiv
  apply hqp
  have hqi : (q : ℤ) ∣ (i : ℤ) * (q : ℤ) := by
    exact dvd_mul_of_dvd_right (dvd_refl (q : ℤ)) _
  have hadd : (q : ℤ) ∣ ((p : ℤ) - (i : ℤ) * (q : ℤ)) + (i : ℤ) * (q : ℤ) :=
    dvd_add hdiv hqi
  have hpZ : (q : ℤ) ∣ (p : ℤ) := by simpa using hadd
  simpa using (Int.natCast_dvd.mp hpZ)


end Catalan

end

-- Source module Catalan.Cassels.FactorialTransfer
section
open scoped BigOperators

namespace Catalan

/-- A divisor of `k!` coprime to `q` divides the signed numerator product. -/
lemma cassels_factorial_divisor_dvd_numProd (p q d k : Nat) (hd : 0 < d)
    (hdk : d ∣ k.factorial) (hqd : q.Coprime d) :
    (d : Int) ∣ casselsNumProd p q k := by
  obtain ⟨s, hs⟩ := Int.mod_coprime hqd
  let r : Int := (p : Int) * s
  have hpr : (p : Int) ≡ (q : Int) * r [ZMOD (d : Int)] := by
    simpa [r, mul_assoc, mul_comm, mul_left_comm] using (hs.mul_left (p : Int)).symm
  have hprod : casselsNumProd p q k ≡
      ∏ i ∈ Finset.range k, (-(q : Int)) * (-r + (i : Int)) [ZMOD (d : Int)] := by
    unfold casselsNumProd
    apply Int.ModEq.prod
    intro i hi
    convert hpr.sub_right ((i : Int) * (q : Int)) using 1
    ring
  have hdf : (d : Int) ∣ (k.factorial : Int) := by
    exact_mod_cast hdk
  have hfac : (d : Int) ∣ ∏ i ∈ Finset.range k, (-r + (i : Int)) :=
    hdf.trans (Nat.factorial_coe_dvd_prod k (-r))
  have hscaled : (d : Int) ∣
      ∏ i ∈ Finset.range k, (-(q : Int)) * (-r + (i : Int)) := by
    rw [Finset.prod_mul_distrib]
    exact dvd_mul_of_dvd_right hfac _
  exact hprod.dvd_iff.mpr hscaled

end Catalan

end

-- Source module Catalan.Cassels.CoefficientReconstruction
section
open scoped BigOperators

namespace Catalan

/-- Casting the signed integer product recovers the rational numerator. -/
lemma casselsCoeff_eq_numProd (p q k : ℕ) :
    casselsCoeff p q k = (casselsNumProd p q k : ℚ) /
      ((q : ℚ) ^ k * (k.factorial : ℚ)) := by
  simp only [casselsCoeff, casselsNumProd, Int.cast_prod, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]

/-- Rational reconstruction once the factorial decomposition and exact
integer numerator division have been established. -/
lemma cassels_coeff_eq_of_factorization (p q k u : ℕ) (B : ℤ)
    (hq : q ≠ 0) (hu : u ≠ 0)
    (hfac : k.factorial = q ^ padicValNat q k.factorial * u)
    (hnum : casselsNumProd p q k = (u : ℤ) * B) :
    casselsCoeff p q k = (B : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hfacQ : (k.factorial : ℚ) =
      (q : ℚ) ^ padicValNat q k.factorial * (u : ℚ) := by
    exact_mod_cast hfac
  have hnumQ : (casselsNumProd p q k : ℚ) = (u : ℚ) * (B : ℚ) := by
    exact_mod_cast hnum
  rw [casselsCoeff_eq_numProd, hnumQ, hfacQ, casselsDenExp, pow_add]
  field_simp


end Catalan

end

-- Source module Catalan.Cassels.Denominator
section
namespace Catalan

/-- The prime-to-`q` part of the factorial divides the signed product, so
the candidate integral numerator is an exact quotient. -/
lemma cassels_coeffNum_mul_core (p q k : ℕ) (hq : q.Prime) :
    casselsNumProd p q k =
      (casselsFactorialCore q k : ℤ) * casselsCoeffNum p q k := by
  obtain ⟨hpos, hfac, _, hcop⟩ := cassels_factorial_core_spec q k hq
  have hcoreDvd : casselsFactorialCore q k ∣ k.factorial := by
    exact ⟨q ^ padicValNat q k.factorial, by simpa only [Nat.mul_comm] using hfac⟩
  have hdvd := cassels_factorial_divisor_dvd_numProd
    p q (casselsFactorialCore q k) k hpos hcoreDvd hcop
  unfold casselsCoeffNum
  simpa only [Int.mul_comm] using (Int.ediv_mul_cancel hdvd).symm

/-- The exact denominator identity does not require `q ∤ p`. -/
lemma cassels_coeff_eq_coeffNum (p q k : ℕ) (hq : q.Prime) :
    casselsCoeff p q k =
      (casselsCoeffNum p q k : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  obtain ⟨hpos, hfac, _, _⟩ := cassels_factorial_core_spec q k hq
  exact cassels_coeff_eq_of_factorization p q k (casselsFactorialCore q k)
    (casselsCoeffNum p q k) hq.ne_zero hpos.ne' hfac
    (cassels_coeffNum_mul_core p q k hq)

/-- Divisibility of the chosen numerator would imply divisibility of the
original product, contradicting the factorwise prime argument. -/
lemma cassels_coeffNum_not_dvd (p q k : ℕ)
    (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ¬ (q : ℤ) ∣ casselsCoeffNum p q k := by
  intro hdiv
  apply cassels_numProd_not_dvd p q k hq hqp
  rw [cassels_coeffNum_mul_core p q k hq]
  exact dvd_mul_of_dvd_right hdiv _

/-- Cassels' coefficient denominator lemma with the original signature. The
numerator function is given explicitly by integer division. -/
lemma cassels_coeff_denominator (p q : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    ∃ B : ℕ → ℤ, (∀ k, ¬ (q : ℤ) ∣ B k) ∧
      ∀ k, casselsCoeff p q k = (B k : ℚ) / (q : ℚ) ^ casselsDenExp q k := by
  exact ⟨casselsCoeffNum p q, fun k => cassels_coeffNum_not_dvd p q k hq hqp,
    fun k => cassels_coeff_eq_coeffNum p q k hq⟩

/-- The immediate valuation consequence of the coefficient-denominator lemma. -/
lemma cassels_coeff_padicValRat (p q : ℕ) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (k : ℕ) :
    padicValRat q (casselsCoeff p q k) = -(casselsDenExp q k : ℤ) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨B, hBunit, hB⟩ := cassels_coeff_denominator p q hq hqp
  have hb0 : B k ≠ 0 := by
    intro hb
    apply hBunit k
    rw [hb]
    exact dvd_zero _
  have hbQ : (B k : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [hB k, padicValRat.div hbQ (pow_ne_zero _ hqQ),
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (hBunit k),
    padicValRat.pow, padicValRat.self hq.one_lt, mul_one]
  simp only [Nat.cast_zero, zero_sub]


end Catalan

end

-- Source module Catalan.Cassels.ErrorIntegral
section
open scoped BigOperators

namespace Catalan

lemma cassels_denexp_strictMono (q : ℕ) (hq : q.Prime) :
    StrictMono (casselsDenExp q) := by
  let : Fact q.Prime := ⟨hq⟩
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [casselsDenExp, Nat.factorial_succ,
    padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  omega

lemma cassels_denexp_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p) :
    casselsDenExp q (casselsIndex p q) ≤ p - 2 := by
  let : Fact q.Prime := ⟨hq⟩
  let m := casselsIndex p q
  have hq3 : 3 ≤ q := by have ht := hq.two_le; omega
  have hp5 : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  have hm0 : m ≠ 0 := Nat.succ_ne_zero (p / q)
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q hm0
  have hdiv := Nat.div_add_mod p q
  have hmq : m * q ≤ p + q := by
    dsimp [m, casselsIndex]
    have := Nat.div_mul_le_self p q
    nlinarith
  have hp1 : p - 1 + 1 = p := by omega
  have hp2' : p - 2 + 2 = p := by omega
  have hq1 : q - 1 + 1 = q := by omega
  have hq2' : q - 2 + 2 = q := by omega
  have hproduct : 3 ≤ (p - 2) * (q - 2) := by
    have h1 : 3 ≤ p - 2 := by omega
    have h2 : 1 ≤ q - 2 := by omega
    calc
      3 = 3 * 1 := by norm_num
      _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul h1 h2
  have hcomp : p + q ≤ (p - 1) * (q - 1) := by
    have he : (p - 1) * (q - 1) + 3 = p + q + (p - 2) * (q - 2) := by
      calc
        _ = ((p - 2) + 1) * ((q - 2) + 1) + 3 := by
          rw [show p - 1 = (p - 2) + 1 by omega,
            show q - 1 = (q - 2) + 1 by omega]
        _ = ((p - 2) + 2) + ((q - 2) + 2) + (p - 2) * (q - 2) := by ring
        _ = _ := by rw [hp2', hq2']
    omega
  have hmul : (q - 1) * casselsDenExp q m < (q - 1) * (p - 1) := by
    have he : (q - 1) * casselsDenExp q m + m =
        m * q + (q - 1) * padicValNat q m.factorial := by
      dsimp [casselsDenExp]
      calc
        _ = m * ((q - 1) + 1) + (q - 1) * padicValNat q m.factorial := by ring
        _ = _ := by rw [hq1]
    have hfirst : (q - 1) * casselsDenExp q m < m * q := by
      apply Nat.lt_of_add_lt_add_right (n := m)
      rw [he]
      exact Nat.add_lt_add_left hv _
    exact hfirst.trans_le (by simpa only [Nat.mul_comm] using hmq.trans hcomp)
  have hlt : casselsDenExp q m < p - 1 := by
    by_contra hn
    have hn' : p - 1 ≤ casselsDenExp q m := by omega
    have ht := Nat.mul_le_mul_left (q - 1) hn'
    omega
  change casselsDenExp q m ≤ p - 2
  omega

lemma cassels_error_integral_nonzero (p q : ℕ) (hq : q.Prime)
    (hqp : ¬ q ∣ p) (a y : ℤ) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) =
      (casselsScale p q : ℚ) * casselsError p q a y := by
  classical
  obtain ⟨B, hBunit, hB⟩ := cassels_coeff_denominator p q hq hqp
  let m := casselsIndex p q
  let E := casselsDenExp q m
  let D : ℤ := (q : ℤ) ^ E
  let c : ℕ → ℤ := fun k => (q : ℤ) ^ (E - casselsDenExp q k) * B k
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hmono := cassels_denexp_strictMono q hq
  have hclear : ∀ k, k ≤ m → (c k : ℚ) = (D : ℚ) * casselsCoeff p q k := by
    intro k hk
    have hEk : casselsDenExp q k ≤ E := hmono.monotone hk
    have he : E - casselsDenExp q k + casselsDenExp q k = E := by omega
    have hpow : (q : ℚ) ^ E =
        (q : ℚ) ^ (E - casselsDenExp q k) * (q : ℚ) ^ casselsDenExp q k := by
      rw [← pow_add, he]
    dsimp [c, D]
    push_cast
    rw [hB k, hpow]
    field_simp [hq0] <;> ring
  have hcdiv : ∀ k, k < m → (q : ℤ) ∣ c k := by
    intro k hk
    have hEk : casselsDenExp q k < E := hmono hk
    have hdelta := Nat.sub_pos_of_lt hEk
    obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdelta)
    dsimp [c]
    rw [he, pow_succ]
    refine ⟨(q : ℤ) ^ j * B k, ?_⟩
    ring
  have hcmm : c m = B m := by
    simp only [c, E, Nat.sub_self, pow_zero, one_mul]
  have hmpos : 0 < m := Nat.succ_pos (p / q)
  have hE0 : E ≠ 0 := by
    apply Nat.ne_of_gt
    exact Nat.add_pos_left hmpos _
  have hDdiv : (q : ℤ) ∣ D := dvd_pow_self (q : ℤ) hE0
  let L : ℤ := ∑ k ∈ Finset.range m, c k * a ^ (q * (m - k))
  let N : ℤ := D * a ^ (m * q - p) * y -
    ∑ k ∈ Finset.range (m + 1), c k * a ^ (q * (m - k))
  have hLdiv : (q : ℤ) ∣ L := by
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_left (hcdiv k (Finset.mem_range.mp hk)) _
  have hfirst : (q : ℤ) ∣ D * a ^ (m * q - p) * y :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hDdiv _) _
  have hNform : N = D * a ^ (m * q - p) * y - (L + B m) := by
    dsimp [N, L]
    rw [Finset.sum_range_succ, hcmm]
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
  have hN0 : N ≠ 0 := by
    intro h0
    have he : D * a ^ (m * q - p) * y - L = B m := by
      rw [hNform] at h0
      linarith
    have ht := dvd_sub hfirst hLdiv
    rw [he] at ht
    exact hBunit m ht
  refine ⟨N, hN0, ?_⟩
  have hsum :
      (∑ k ∈ Finset.range (m + 1), (c k : ℚ) * (a : ℚ) ^ (q * (m - k))) =
      (D : ℚ) * ∑ k ∈ Finset.range (m + 1),
        casselsCoeff p q k * (a : ℚ) ^ (q * (m - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hclear k (by have ht := Finset.mem_range.mp hk; omega)]
    ring
  change (N : ℚ) = (D : ℚ) * casselsError p q a y
  dsimp [N, casselsError]
  push_cast
  change (D : ℚ) * (a : ℚ) ^ (m * q - p) * (y : ℚ) -
      (∑ k ∈ Finset.range (m + 1), (c k : ℚ) * (a : ℚ) ^ (q * (m - k))) =
    (D : ℚ) * ((a : ℚ) ^ (m * q - p) * (y : ℚ) -
      ∑ k ∈ Finset.range (m + 1), casselsCoeff p q k * (a : ℚ) ^ (q * (m - k)))
  rw [hsum]
  ring



end Catalan

end

-- Source module Catalan.Cassels.Divisibility
section
namespace Catalan

lemma cassels_lower_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ (p - 1) + q ≤ |x| := by
  obtain ⟨b, u, hb, hu, hyb, hsu, hxu⟩ :=
    cassels_partial_q_relations p q hp hq hp2 hq2 x y hx hy h hqx
  exact cassels_lower_bound_from_relations p q hp hq hp2 hq2 hqp
    x y b u hb hu hyb hsu hxu

lemma cassels_scaled_error_small (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y a : ℤ) (ha : 2 ≤ |a|) (hxa : x - 1 = a ^ q)
    (h : x ^ p = y ^ q + 1)
    (hlarge : (q : ℤ) ^ (p - 1) + q ≤ |x|) :
    |(casselsScale p q : ℚ) * casselsError p q a y| < 1 := by
  have hq3N : 3 ≤ q := by have ht := hq.two_le; omega
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3N
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
  have hQpos : (0 : ℚ) < (q : ℚ) ^ (p - 1) := pow_pos hqpos _
  have hlargeQ : (q : ℚ) ^ (p - 1) + (q : ℚ) ≤ ((|x| : ℤ) : ℚ) := by
    exact_mod_cast hlarge
  have hden : (q : ℚ) ^ (p - 1) ≤ ((|x| : ℤ) : ℚ) - 3 := by linarith
  have herr := cassels_error_bound p q hp hq hp2 hq2 hqp x y a ha hxa h
  have herr' : |casselsError p q a y| ≤ 1 / (q : ℚ) ^ (p - 1) :=
    le_trans herr (one_div_le_one_div_of_le hQpos hden)
  have hE := cassels_denexp_bound p q hp hq hp2 hq2 hqp
  let E := casselsDenExp q (casselsIndex p q)
  have hscale : (casselsScale p q : ℚ) = (q : ℚ) ^ E := by
    simp only [casselsScale, Int.cast_pow, Int.cast_natCast, E]
  have hDpos : (0 : ℚ) ≤ (casselsScale p q : ℚ) := by
    rw [hscale]
    exact pow_nonneg hqpos.le _
  have hDle : (casselsScale p q : ℚ) ≤ (q : ℚ) ^ (p - 2) := by
    rw [hscale]
    have he : E + (p - 2 - E) = p - 2 := by dsimp [E]; omega
    have hone : (1 : ℚ) ≤ (q : ℚ) ^ (p - 2 - E) := by
      have hbase : (1 : ℚ) ≤ (q : ℚ) := by linarith
      induction (p - 2 - E) with
      | zero => simp only [pow_zero, le_refl]
      | succ n ih =>
          rw [pow_succ]
          have hm := mul_le_mul_of_nonneg_right ih hqpos.le
          nlinarith
    have ht := mul_le_mul_of_nonneg_left hone (pow_nonneg hqpos.le E)
    rw [mul_one, ← pow_add, he] at ht
    exact ht
  calc
    |(casselsScale p q : ℚ) * casselsError p q a y| =
        (casselsScale p q : ℚ) * |casselsError p q a y| := by
          rw [abs_mul, abs_of_nonneg hDpos]
    _ ≤ (q : ℚ) ^ (p - 2) * (1 / (q : ℚ) ^ (p - 1)) :=
      mul_le_mul hDle herr' (abs_nonneg _) (pow_nonneg hqpos.le _)
    _ = 1 / (q : ℚ) := by
      have he : p - 1 = (p - 2) + 1 := by have ht := hp.two_le; omega
      rw [he, pow_succ]
      field_simp [hq0] <;> ring
    _ ≤ (1 : ℚ) / 3 := one_div_le_one_div_of_le (by norm_num) hq3
    _ < 1 := by norm_num

lemma cassels_ordered_p_dvd_y (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q < p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (p : ℤ) ∣ y := by
  by_contra hpy
  have hqx := cassels_easy_q_dvd_x p q hp hq hp2 hq2 hqp x y hx hy h
  have hlarge := cassels_lower_bound p q hp hq hp2 hq2 hqp x y hx hy h hqx
  obtain ⟨a, ha0, hxa⟩ := cassels_bad_factor p q hp hq hq2 x y hy h hpy
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have ha1 : a ≠ 1 := by
    intro ha
    rw [ha, one_pow] at hxa
    have hx2 : x = 2 := by linarith
    have hqdiv2 : q ∣ 2 := by
      rw [hx2] at hqx
      exact_mod_cast hqx
    rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv2 with hq1 | hqeq
    · exact hq.ne_one hq1
    · exact hq2 hqeq
  have ham1 : a ≠ -1 := by
    intro ha
    rw [ha, hoq.neg_pow, one_pow] at hxa
    exact hx (by linarith)
  have ha : 2 ≤ |a| := by
    by_contra hn
    have hab : |a| < 2 := by omega
    have ht := abs_lt.mp hab
    omega
  have hqnp : ¬ q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hq1 | hqeq
    · exact hq.ne_one hq1
    · omega
  obtain ⟨N, hN0, hN⟩ := cassels_error_integral_nonzero p q hq hqnp a y
  have hsmall := cassels_scaled_error_small p q hp hq hp2 hq2 hqp
    x y a ha hxa h hlarge
  rw [← hN] at hsmall
  have hNZ : |N| < (1 : ℤ) := by exact_mod_cast hsmall
  have ht := abs_lt.mp hNZ
  exact hN0 (by omega)

theorem cassels_p_dvd_y (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (p : ℤ) ∣ y := by
  rcases lt_trichotomy q p with hqp | hqp | hpq
  · exact cassels_ordered_p_dvd_y p q hp hq hp2 hq2 hqp x y hx hy h
  · subst q
    exact (cassels_equal_exponents_false p hp hp2 x y hx hy h).elim
  · have hs := cassels_solution_symm p q (hp.odd_of_ne_two hp2)
      (hq.odd_of_ne_two hq2) x y h
    have hd := cassels_easy_q_dvd_x q p hq hp hq2 hp2 hpq
      (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
    simpa only [dvd_neg] using hd

theorem cassels_q_dvd_x (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ∣ x := by
  have hs := cassels_solution_symm p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) x y h
  have hd := cassels_p_dvd_y q p hq hp hq2 hp2
    (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
  simpa only [dvd_neg] using hd



end Catalan

end

-- Source module Catalan.Cassels.Factorization
section
namespace Catalan

/-- The integer factorization interface following Cassels' two divisibilities. -/
theorem cassels_factorization (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    ∃ (a b : ℤ) (u v : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ 0 < u ∧ 0 < v ∧
      x - 1 = (p : ℤ) ^ (q - 1) * a ^ q ∧ y = p * a * u ∧
      (x ^ p - 1) = (x - 1) * (p * u ^ q) ∧
      y + 1 = (q : ℤ) ^ (p - 1) * b ^ p ∧ x = q * b * v ∧
      (y ^ q + 1) = (y + 1) * (q * v ^ p) := by
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨b, v, hb, hv, hyb, hSq, hxb⟩ :=
    cassels_partial_q_relations p q hp hq hp2 hq2 x y hx hy h
      (cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h)
  have hs := cassels_solution_symm p q hop hoq x y h
  have hpd : (p : ℤ) ∣ -y := dvd_neg.mpr
    (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)
  obtain ⟨c, u, hc, hu, hxc, hSp, hyc⟩ :=
    cassels_partial_q_relations q p hq hp hq2 hp2 (-y) (-x)
      (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs hpd
  have hxa : x - 1 = (p : ℤ) ^ (q - 1) * (-c) ^ q := by
    rw [hoq.neg_pow]
    linear_combination -hxc
  have hya : y = (p : ℤ) * (-c) * u := by
    linear_combination -hyc
  have hSp' : casselsCyclo p x = (p : ℤ) * u ^ q := by
    simpa only [neg_neg] using hSp
  have hfactorq : y ^ q + 1 = (y + 1) * casselsCyclo q (-y) := by
    have hf := int_pow_sub_one_factor q (-y)
    rw [hoq.neg_pow] at hf
    linear_combination -hf
  refine ⟨-c, b, u, v, neg_ne_zero.mpr hc, hb, hu, hv, hxa, hya, ?_, hyb, hxb, ?_⟩
  · rw [int_pow_sub_one_factor, hSp']
  · rw [hfactorq, hSq]


end Catalan

end

-- Source module Catalan.Cassels.Hyyro
section
namespace Catalan

/-- The factor relation and divisibility give a ≡ -1 mod r by Fermat. -/
lemma hyyro_factor_congruence (r : ℕ) (hr : r.Prime) (s z a : ℤ)
    (hz : (r : ℤ) ∣ z) (h : z - 1 = s ^ (r - 1) * a ^ r) :
    (r : ℤ) ∣ a + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hz0 : (z : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z r).mpr hz
  have he : -(1 : ZMod r) = (s : ZMod r) ^ (r - 1) * (a : ZMod r) ^ r := by
    have hh := congrArg (fun t : ℤ => (t : ZMod r)) h
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_pow, hz0, zero_sub] using hh
  have hs0 : (s : ZMod r) ≠ 0 := by
    intro hs
    rw [hs, zero_pow (by have := hr.one_lt; omega), zero_mul] at he
    exact one_ne_zero (neg_eq_zero.mp he)
  rw [ZMod.pow_card_sub_one_eq_one hs0, one_mul, ZMod.pow_card] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 1) r).mp
  rw [Int.cast_add, Int.cast_one, ← he, neg_add_cancel]

/-- An integer-power estimate used in the negative case. -/
lemma hyyro_two_pow_le_three (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℤ) ^ n ≤ 3 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc
      (2 : ℤ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
      _ ≤ 3 ^ (n - 1) * 3 := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (n - 1)]
      _ = 3 ^ (n + 1 - 1) := by rw [← pow_succ]; congr 1; omega

/-- Exclude a = -1 in the negative case without taking real roots. -/
lemma hyyro_small_negative_impossible (p q : ℕ) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hop : Odd p) (hoq : Odd q) (x y b : ℤ)
    (hx : x < 0) (hy : y < 0) (hb : b < 0)
    (h : x ^ p = y ^ q + 1)
    (hx1 : 1 - x = (p : ℤ) ^ (q - 1))
    (hyb : y + 1 = (q : ℤ) ^ (p - 1) * b ^ p)
    (hbd : (p : ℤ) ∣ b - 1) : False := by
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hbp : (p : ℤ) - 1 ≤ -b := by
    have hd : (p : ℤ) ∣ 1 - b := by simpa only [neg_sub] using dvd_neg.mpr hbd
    have hh := Int.le_of_dvd (by omega : 0 < 1 - b) hd
    omega
  have hlow : (p : ℤ) ^ p ≤ (q : ℤ) ^ (p - 1) * (-b) ^ p := by
    calc
      (p : ℤ) ^ p ≤ (2 * ((p : ℤ) - 1)) ^ p :=
        pow_le_pow_left₀ (by omega) (by omega) _
      _ = (2 : ℤ) ^ p * ((p : ℤ) - 1) ^ p := mul_pow _ _ _
      _ ≤ (3 : ℤ) ^ (p - 1) * ((p : ℤ) - 1) ^ p := by
        exact mul_le_mul_of_nonneg_right (hyyro_two_pow_le_three p hp3)
          (pow_nonneg (by omega) _)
      _ ≤ (q : ℤ) ^ (p - 1) * (-b) ^ p := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by norm_num) hqZ _
        · exact pow_le_pow_left₀ (by omega) hbp _
        · exact pow_nonneg (by omega) _
        · positivity
  have hylarge : (p : ℤ) ^ p < -y := by
    rw [hop.neg_pow] at hlow
    have hprod : (q : ℤ) ^ (p - 1) * -(b ^ p) = -(y + 1) := by nlinarith [hyb]
    rw [hprod] at hlow
    omega
  have hpow : (-y) ^ q = (-x) ^ p + 1 := by
    rw [hoq.neg_pow, hop.neg_pow]
    omega
  have hyupper : (-y) ^ q < ((p : ℤ) ^ p) ^ q := by
    calc
      (-y) ^ q = (-x) ^ p + 1 := hpow
      _ ≤ (-x + 1) ^ p := by
        simpa only [one_pow] using pow_add_pow_le (by omega : 0 ≤ -x) (by norm_num : (0 : ℤ) ≤ 1) (by omega : p ≠ 0)
      _ = ((p : ℤ) ^ (q - 1)) ^ p := by congr 1; omega
      _ < ((p : ℤ) ^ p) ^ q := by
        rw [← pow_mul, ← pow_mul]
        apply pow_lt_pow_right₀ (by omega : (1 : ℤ) < p)
        have he : (q - 1) * p + p = p * q := by
          calc
            (q - 1) * p + p = ((q - 1) + 1) * p := by ring
            _ = p * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_comm]
        omega
  have hyupper' : -y < (p : ℤ) ^ p :=
    (pow_lt_pow_iff_left₀ (by omega) (by positivity) (by omega : q ≠ 0)).mp hyupper
  omega

/-- Hyyrö's bound, including the negative-integer case (Bilu 2005, Prop. 5.3). -/
theorem hyyro_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (p : ℤ) ^ (q - 1) * ((q : ℤ) - 1) ^ q + 1 ≤ |x| := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hoq : Odd q := hq.odd_of_ne_two hq2
  have hpPow : 0 < (p : ℤ) ^ (q - 1) := pow_pos (by omega) _
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hxa, hya, _, hyb, hxb, _⟩ :=
    cassels_factorization p q hp hq hp2 hq2 x y hx hy h
  have had : (q : ℤ) ∣ a + 1 := hyyro_factor_congruence q hq p x a
    (cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h) hxa
  have hbd : (p : ℤ) ∣ b - 1 := by
    have hf : -y - 1 = (q : ℤ) ^ (p - 1) * (-b) ^ p := by
      rw [hop.neg_pow]
      linear_combination -hyb
    have hd := hyyro_factor_congruence p hp q (-y) (-b)
      (dvd_neg.mpr (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)) hf
    have he : -(-b + 1) = b - 1 := by ring
    simpa only [he] using dvd_neg.mpr hd
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have haneg : a < 0 := by
      apply hoq.pow_neg_iff.mp
      nlinarith
    have hyneg : y < 0 := by
      apply hoq.pow_neg_iff.mp
      have hxp : x ^ p < 0 := hop.pow_neg_iff.mpr hxneg
      omega
    have hbneg : b < 0 := by
      have hqv : 0 < (q : ℤ) * v := mul_pos (by omega) hv
      have he : x = ((q : ℤ) * v) * b := by nlinarith [hxb]
      nlinarith
    have hane : a ≠ -1 := by
      intro he
      have hx1 : 1 - x = (p : ℤ) ^ (q - 1) := by
        rw [he, hoq.neg_one_pow, mul_neg_one] at hxa
        omega
      exact hyyro_small_negative_impossible p q hp3 hq3 hop hoq x y b
        hxneg hyneg hbneg h hx1 hyb hbd
    have haq : (q : ℤ) + 1 ≤ -a := by
      have hd : (q : ℤ) ∣ -(a + 1) := dvd_neg.mpr had
      have hh := Int.le_of_dvd (by omega : 0 < -(a + 1)) hd
      omega
    have hgap : ((q : ℤ) - 1) ^ q + 1 ≤ (-a) ^ q := by
      have hh := pow_lt_pow_left₀ (by omega : (q : ℤ) - 1 < -a)
        (by omega : 0 ≤ (q : ℤ) - 1) hq.ne_zero
      omega
    have hpp : (2 : ℤ) ≤ (p : ℤ) ^ (q - 1) := by
      have hh := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ p)
        (by omega : 1 ≤ q - 1)
      simp only [pow_one] at hh
      omega
    have hxa' : 1 - x = (p : ℤ) ^ (q - 1) * (-a) ^ q := by
      rw [hoq.neg_pow]
      linear_combination -hxa
    rw [abs_of_neg hxneg]
    nlinarith [mul_le_mul_of_nonneg_left hgap hpPow.le]
  · have hapos : 0 < a := by
      have hpow : 0 ≤ a ^ q := by nlinarith
      have ha0 : 0 ≤ a := by
        by_contra hn
        have hh := hoq.pow_neg_iff.mpr (show a < 0 by omega)
        omega
      omega
    have haq : (q : ℤ) - 1 ≤ a := by
      have hh := Int.le_of_dvd (by omega : 0 < a + 1) had
      omega
    have hpow := pow_le_pow_left₀ (by omega : 0 ≤ (q : ℤ) - 1) haq q
    rw [abs_of_pos hxpos]
    nlinarith [mul_le_mul_of_nonneg_left hpow hpPow.le]

end Catalan

end

theorem OMA.solution : OMA.R_oeis_a102297_R1.H3 := by
  intro p q hp hq p2 q2 x y hx hy eq
  have sw : (-y)^q = (-x)^p + 1 := by
    rw [(hq.odd_of_ne_two q2).neg_pow,(hp.odd_of_ne_two p2).neg_pow]
    omega
  have b := Catalan.hyyro_bound q p hq hp q2 p2 (-y) (-x)
    (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) sw
  rw [abs_neg] at b
  refine ⟨?_, Catalan.cassels_q_dvd_x p q hp hq p2 q2 x y hx hy eq,
    Catalan.cassels_p_dvd_y p q hp hq p2 q2 x y hx hy eq,
    Catalan.hyyro_bound p q hp hq p2 q2 x y hx hy eq, b⟩
  rintro rfl
  exact Catalan.cassels_equal_exponents_false p hp p2 x y hx hy eq
