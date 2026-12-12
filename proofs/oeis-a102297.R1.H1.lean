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

-- Source module Catalan.Classical.KoChao.Factors
section
namespace Catalan.KoChao

lemma square_base_oriented_factors
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxodd : Odd x)
    (h : x ^ 2 = y ^ q + 1) :
    ∃ z a b : ℤ, (z = x ∨ z = -x) ∧ a ≠ 0 ∧ b ≠ 0 ∧ Odd b ∧
      z - 1 = 2 ^ (q - 1) * a ^ q ∧ z + 1 = 2 * b ^ q ∧
      IsCoprime (b ^ 2) (2 * a)
 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have horient : ∃ z k : ℤ, (z = x ∨ z = -x) ∧ z = 4 * k + 1 := by
    obtain ⟨t, ht⟩ := hxodd
    rcases Int.even_or_odd t with he | ho
    · obtain ⟨s, hs⟩ := he
      exact ⟨x, s, Or.inl rfl, by omega⟩
    · obtain ⟨s, hs⟩ := ho
      exact ⟨-x, -s - 1, Or.inr rfl, by omega⟩
  obtain ⟨z, k, hzx, hzk⟩ := horient
  have hzs : z ^ 2 = y ^ q + 1 := by
    rcases hzx with hz | hz <;> simpa only [hz, neg_sq] using h
  let B : ℤ := 2 * k + 1
  have hBodd : Odd B := ⟨k, rfl⟩
  have hcop2 : IsCoprime (2 : ℤ) B := Int.isCoprime_two_left.mpr hBodd
  have hcopHalf : IsCoprime (z - 1) B := by
    obtain ⟨r, s, hrs⟩ := hcop2
    refine ⟨-r, 2 * r + s, ?_⟩
    dsimp only [B] at hrs ⊢
    rw [hzk]
    nlinarith only [hrs]
  have hcop : IsCoprime (2 * (z - 1)) B := hcop2.mul_left hcopHalf
  have hprod : (2 * (z - 1)) * B = y ^ q := by
    dsimp only [B]
    rw [hzk] at hzs ⊢
    nlinarith only [hzs]
  have hprod0 : (2 * (z - 1)) * B ≠ 0 := by
    rw [hprod]
    exact pow_ne_zero q hy
  have hA0 : 2 * (z - 1) ≠ 0 := left_ne_zero_of_mul hprod0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hprod0
  obtain ⟨c, b, hc, hb⟩ := cassels_coprime_power_factors q hqodd
    (2 * (z - 1)) B y hA0 hB0 (Int.isCoprime_iff_gcd_eq_one.mp hcop) hprod
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hc
    exact hA0 hc
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hb
    exact hB0 hb
  have hbodd : Odd b := by
    apply (Int.odd_pow' hq.ne_zero).mp
    rw [← hb]
    exact hBodd
  have hc2 : (2 : ℤ) ∣ c := by
    apply Int.prime_two.dvd_of_dvd_pow
    rw [← hc]
    exact dvd_mul_right 2 (z - 1)
  obtain ⟨a, hca⟩ := hc2
  have ha0 : a ≠ 0 := by
    intro he
    exact hc0 (by simpa only [he, mul_zero] using hca)
  have hpow2 : (2 : ℤ) ^ q = 2 * (2 : ℤ) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq.one_le, pow_succ']
  have hzminus : z - 1 = 2 ^ (q - 1) * a ^ q := by
    have hh := hc
    rw [hca, mul_pow, hpow2] at hh
    nlinarith only [hh]
  have hzplus : z + 1 = 2 * b ^ q := by
    rw [← hb]
    dsimp only [B]
    omega
  have hcb : IsCoprime c b := by
    apply (IsCoprime.pow_iff hq.pos hq.pos).mp
    rw [← hc, ← hb]
    exact hcop
  have hb2a : IsCoprime b (2 * a) := by
    rw [← hca]
    exact hcb.symm
  exact ⟨z, a, b, hzx, ha0, hb0, hbodd, hzminus, hzplus, hb2a.pow_left⟩

end Catalan.KoChao

end

-- Source module Catalan.Classical.Euler.Arithmetic
section
namespace Catalan.Euler

lemma sq_of_nonneg_coprime_product (a b c : ℤ) (ha : 0 ≤ a)
    (hab : IsCoprime a b) (h : a * b = c ^ 2) :
    ∃ r : ℤ, 0 ≤ r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime hab h
  · exact ⟨|r|, abs_nonneg r, by simpa only [sq_abs] using hr⟩
  · exact ⟨0, le_rfl, by nlinarith [sq_nonneg r]⟩

lemma sq_sub_sq_eq_one (a b : ℤ) (h : a ^ 2 - b ^ 2 = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 := by
  have hm : (a - b) * (a + b) = 1 := by nlinarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

lemma euler_factors (x y : ℤ) (h : x ^ 2 = y ^ 3 + 1) :
    (y + 1) * (y ^ 2 - y + 1) = x ^ 2 := by
  nlinarith

lemma euler_y_pos (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) : 0 < y := by
  have hpoly : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (2 * y - 1)]
  have hf := euler_factors x y h
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hyp : 0 < y + 1 := (mul_pos_iff_of_pos_right hpoly).mp (hf ▸ hx2)
  omega

lemma sq_eq_quadratic (y a : ℤ) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : y ^ 2 - y + 1 = a ^ 2) : y = 0 ∨ y = 1 := by
  by_contra! hn
  have hy2 : 2 ≤ y := by omega
  have hlow : (y - 1) ^ 2 < a ^ 2 := by nlinarith
  have hhigh : a ^ 2 < y ^ 2 := by nlinarith
  have haLower : y - 1 < a := by nlinarith
  have haUpper : a < y := by nlinarith
  omega

lemma euler_three_square_factors
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) (h3 : (3 : ℤ) ∣ y + 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ y + 1 = 3 * a ^ 2 ∧ y ^ 2 - y + 1 = 3 * b ^ 2 := by
  have hypos := euler_y_pos x y hx hy h
  obtain ⟨t, ht⟩ := h3
  have htpos : 0 < t := by omega
  have hquad : y ^ 2 - y + 1 = 3 * (3 * t ^ 2 - 3 * t + 1) := by
    have hy' : y = 3 * t - 1 := by omega
    rw [hy']
    ring
  have hf := euler_factors x y h
  rw [ht, hquad] at hf
  have h3x : (3 : ℤ) ∣ x := by
    apply (Int.prime_three.dvd_of_dvd_pow)
    exact ⟨t * (3 * (3 * t ^ 2 - 3 * t + 1)), by simpa only [mul_assoc] using hf.symm⟩
  obtain ⟨u, hu⟩ := h3x
  have hprod : t * (3 * t ^ 2 - 3 * t + 1) = u ^ 2 := by
    rw [hu] at hf
    nlinarith
  have hcop : IsCoprime t (3 * t ^ 2 - 3 * t + 1) :=
    ⟨3 - 3 * t, 1, by ring⟩
  have hB : 0 ≤ 3 * t ^ 2 - 3 * t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  obtain ⟨a, ha, hta⟩ := sq_of_nonneg_coprime_product t _ u htpos.le hcop hprod
  obtain ⟨b, hb, hbb⟩ := sq_of_nonneg_coprime_product _ t u hB hcop.symm (by rwa [mul_comm])
  refine ⟨a, b, ?_, hb, ?_, ?_⟩
  · nlinarith [hta]
  · rw [ht, hta]
  · rw [hquad, hbb]

lemma int_sq_ne_two (x : ℤ) : x ^ 2 ≠ 2 := by
  intro h
  have h4 : (x : ZMod 4) ^ 2 = 2 := by
    simpa only [Int.cast_pow, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 4)) h
  exact (by decide : ∀ z : ZMod 4, z ^ 2 ≠ 2) (x : ZMod 4) h4

lemma euler_three_dvd_y_add_one
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 2 = y ^ 3 + 1) :
    (3 : ℤ) ∣ y + 1 := by
  by_contra h3
  have hcop0 : IsCoprime (y + 1) (3 : ℤ) :=
    ((Int.prime_three.coprime_iff_not_dvd).mpr h3).symm
  obtain ⟨a, b, hab⟩ := hcop0
  have hcop : IsCoprime (y + 1) (y ^ 2 - y + 1) := by
    refine ⟨a - b * (y - 2), b, ?_⟩
    linear_combination hab
  have hpoly : 0 ≤ y ^ 2 - y + 1 := by nlinarith [sq_nonneg (2 * y - 1)]
  obtain ⟨r, hr, hsq⟩ := sq_of_nonneg_coprime_product _ _ x hpoly hcop.symm
    (by simpa only [mul_comm] using euler_factors x y h)
  rcases sq_eq_quadratic y r (euler_y_pos x y hx hy h).le hr hsq with h0 | h1
  · exact hy h0
  · apply int_sq_ne_two x
    simpa only [h1, one_pow, one_add_one_eq_two] using h

end Catalan.Euler

end

-- Source module Catalan.Classical.KoChao.PellDivisibility
section
namespace Catalan.KoChao

lemma square_base_positive_even
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : 0 < y ∧ Even y ∧ Odd x := by
  have ho : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hyPow : 0 ≤ y ^ q := by have := sq_pos_of_ne_zero hx; omega
  have hyNonneg : 0 ≤ y := ho.pow_le_pow.mp (by
    simpa only [zero_pow hq.ne_zero] using hyPow)
  have hypos : 0 < y := lt_of_le_of_ne hyNonneg (Ne.symm hy)
  have hX : 1 < |x| := by
    have hyPowOne : (1 : ℤ) ≤ y ^ q := one_le_pow₀ (by omega : (1 : ℤ) ≤ y)
    nlinarith [sq_abs x, abs_nonneg x]
  have hyEven : Even y := by
    by_contra hn
    have hnot : ¬ (2 : ℤ) ∣ y := fun hd => hn (even_iff_two_dvd.mpr hd)
    have hpos : |x| ^ 2 = y ^ q + 1 := by simpa only [sq_abs] using h
    have hneg : (-|x|) ^ 2 = y ^ q + 1 := by simpa only [neg_sq, sq_abs] using h
    obtain ⟨a, _, ha⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 |x| y hy hpos hnot
    obtain ⟨b, _, hb⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 (-|x|) y hy hneg hnot
    have hb' : |x| + 1 = (-b) ^ q := by rw [ho.neg_pow]; omega
    have haPos : 1 ≤ a := by
      have hpowPos : (0 : ℤ) ^ q < a ^ q := by rw [zero_pow hq.ne_zero]; omega
      have := ho.pow_lt_pow.mp hpowPos
      omega
    have hab : a < -b := ho.pow_lt_pow.mp (by omega)
    have hmon : (a + 1) ^ q ≤ (-b) ^ q := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap q a haPos
    have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    omega
  refine ⟨hypos, hyEven, ?_⟩
  have hxsq : Odd (x ^ 2) := by rw [h]; exact (hyEven.pow_of_ne_zero hq.ne_zero).add_one
  exact (Int.odd_pow' (by decide : 2 ≠ 0)).mp hxsq

lemma square_base_q_dvd_x
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (q : ℤ) ∣ x := by
  obtain ⟨hypos, hyEven, _⟩ := square_base_positive_even q hq hq2 x y hx hy h
  have ho : Odd q := hq.odd_of_ne_two hq2
  by_contra hqx
  let Q : ℤ := casselsCyclo q (-y)
  have hprod : (y + 1) * Q = x ^ 2 := by
    have hh := int_pow_sub_one_factor q (-y)
    rw [ho.neg_pow] at hh
    change -y ^ q - 1 = (-y - 1) * Q at hh
    nlinarith only [hh, h]
  have hgcd : Int.gcd (y + 1) Q = 1 := by
    rcases gcd_x_sub_one_cyclotomic q hq (-y) with hg | hg
    · have he : -y - 1 = -(y + 1) := by ring
      simpa only [he, Int.neg_gcd, Q] using hg
    · have hqA : (q : ℤ) ∣ y + 1 := by
        have hd := Int.gcd_dvd_left (-y - 1) (casselsCyclo q (-y))
        rw [hg] at hd
        have he : -y - 1 = -(y + 1) := by ring
        rwa [he, dvd_neg] at hd
      have hqpow : (q : ℤ) ∣ x ^ 2 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hqA Q
      exact (hqx (cassels_prime_dvd_of_dvd_pow q hq x 2 hqpow)).elim
  obtain ⟨r, hr0, hroot⟩ := Euler.sq_of_nonneg_coprime_product (y + 1) Q x
    (by omega) (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) hprod
  let D : ℕ := y.natAbs
  let u : ℕ := r.natAbs
  have hD : (D : ℤ) = y := by
    dsimp only [D]
    rw [Int.natCast_natAbs, abs_of_nonneg hypos.le]
  have hu : (u : ℤ) = r := by
    dsimp only [u]
    rw [Int.natCast_natAbs, abs_of_nonneg hr0]
  have hDpos : 0 < D := by exact_mod_cast (hD ▸ hypos : (0 : ℤ) < D)
  have hDeven : Even D := hyEven.natAbs
  have hDu : D + 1 = u ^ 2 := by
    have he : (D : ℤ) + 1 = (u : ℤ) ^ 2 := by rw [hD, hu]; exact hroot
    exact_mod_cast he
  have hu1 : 1 < u := by nlinarith only [hDu, hDpos]
  have hcop : u.Coprime D := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    have hd := Nat.dvd_sub
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u D) u) (Nat.gcd_dvd_right u D)
    have he : u * u = D + 1 := by nlinarith only [hDu]
    rwa [he, Nat.add_sub_cancel_left] at hd
  let k : ℕ := (q - 1) / 2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hkpos : 0 < k := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hqk : q = 2 * k + 1 := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hnat : x.natAbs ^ 2 = D ^ q + 1 := by
    have he : (x.natAbs : ℤ) ^ 2 = (D : ℤ) ^ q + 1 := by
      rw [Int.natCast_natAbs, sq_abs, hD]
      exact h
    exact_mod_cast he
  have hdiscr : u * u - 1 = D := by
    have he : u * u = D + 1 := by nlinarith only [hDu]
    omega
  have hpow : D ^ q = D * (D ^ k) * (D ^ k) := by
    rw [hqk, pow_succ, Nat.mul_comm 2 k, pow_mul]
    ring
  have hpell : x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1 := by
    rw [hdiscr]
    rw [pow_two, hpow] at hnat
    omega
  obtain ⟨n, _, hyn⟩ : ∃ n : ℕ,
      x.natAbs = Pell.xn hu1 n ∧ D ^ k = Pell.yn hu1 n := by
    apply Pell.eq_pell hu1
    change x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1
    exact hpell
  have htwo : 2 ∣ Pell.yn hu1 n := by
    rw [← hyn]
    exact even_iff_two_dvd.mp (hDeven.pow_of_ne_zero hkpos.ne')
  have hnEven : 2 ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((Pell.yn_modEq_two hu1 n).symm.trans (Nat.modEq_zero_iff_dvd.mpr htwo))
  have hdiv := (Pell.y_dvd_iff hu1 2 n).mpr hnEven
  have hy2 : Pell.yn hu1 2 = 2 * u := by
    simpa only [Pell.xn_one, Pell.yn_one, one_mul, two_mul] using Pell.yn_succ hu1 1
  rw [hy2, ← hyn] at hdiv
  have hudvd : u ∣ D ^ k := (dvd_mul_left u 2).trans hdiv
  have hueq : u = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) dvd_rfl hudvd
  omega

end Catalan.KoChao

end

-- Source module Catalan.Classical.KoChao.Homogeneous
section
open scoped BigOperators
namespace Catalan.KoChao

lemma gcd_sub_homogeneous_sum
    (q : ℕ) (hq : q.Prime) (A B : ℤ) (hcop : IsCoprime A B) :
    Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = 1 ∨
      Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = q := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hcop_sub_B : IsCoprime (A - B) B := by
    rw [show A - B = A + (-1) * B by ring]
    exact (IsCoprime.add_mul_right_left_iff (x := A) (y := B) (z := -1)).2 hcop
  have hg_sub : (Int.gcd (A - B) S : ℤ) ∣ A - B :=
    Int.gcd_dvd_left (A - B) S
  have hg_sum : (Int.gcd (A - B) S : ℤ) ∣ S :=
    Int.gcd_dvd_right (A - B) S
  have hg_B : IsCoprime (Int.gcd (A - B) S : ℤ) B := by
    obtain ⟨u, v, huv⟩ := hcop_sub_B
    obtain ⟨t, ht⟩ := hg_sub
    refine ⟨u * t, v, ?_⟩
    calc
      (u * t) * (Int.gcd (A - B) S : ℤ) + v * B =
          u * ((Int.gcd (A - B) S : ℤ) * t) + v * B := by ring
      _ = u * (A - B) + v * B := by rw [← ht]
      _ = 1 := huv
  have hg_Bpow : IsCoprime (Int.gcd (A - B) S : ℤ) (B ^ (q - 1)) :=
    hg_B.pow_right
  have hg_qpow : (Int.gcd (A - B) S : ℤ) ∣
      (q : ℤ) * B ^ (q - 1) := by
    apply (dvd_geom_sum₂_iff_of_dvd_sub hg_sub).mp
    exact hg_sum
  have hg_q : (Int.gcd (A - B) S : ℤ) ∣ (q : ℤ) := by
    apply hg_Bpow.dvd_of_dvd_mul_left
    simpa only [mul_comm] using hg_qpow
  have hg_nat : Int.gcd (A - B) S ∣ q :=
    Int.natCast_dvd_natCast.mp hg_q
  have hcases := (Nat.dvd_prime hq).mp hg_nat
  simpa only [S] using hcases

end Catalan.KoChao

end

-- Source module Catalan.Classical.KoChao.Inequalities
section
namespace Catalan.KoChao

lemma integer_square_gap (b c : ℤ) (h : b ^ 2 ≠ c ^ 2) :
    2 * |b| - 1 ≤ |b ^ 2 - c ^ 2| := by
  have hne : |b| ≠ |c| := by
    intro he
    apply h
    calc
      b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      _ = |c| ^ 2 := by rw [he]
      _ = c ^ 2 := sq_abs c
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 ≤ (|c| - |b| - 1) * (|c| + |b| + 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : b ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonpos (by omega : b ^ 2 - c ^ 2 ≤ 0)]
    nlinarith [sq_abs b, sq_abs c]
  · have hm : 0 ≤ (|b| - |c| - 1) * (|b| + |c| - 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : c ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonneg (by omega : 0 ≤ b ^ 2 - c ^ 2)]
    nlinarith [sq_abs b, sq_abs c]

lemma oriented_factor_abs_lt
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : |a| < |b| := by
  have h2 : (16 : ℤ) ≤ 2 ^ (q - 1) := by
    calc
      (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (q - 1) := by
        have hq4 : 4 ≤ q - 1 := by omega
        exact pow_le_pow_right₀ (by norm_num) hq4
  have haPow : 2 ^ (q - 1) * |a| ^ q = |z - 1| := by
    rw [hminus, abs_mul, abs_pow, abs_pow]
    norm_num
  have hbPow : 2 * |b| ^ q = |z + 1| := by
    rw [hplus, abs_mul, abs_pow]
    norm_num
  have hbpos : 0 < |b| ^ q := pow_pos (abs_pos.mpr hb) q
  have hz1 : 1 ≤ |z + 1| := by omega
  have htri : |z - 1| ≤ |z + 1| + 2 := by
    calc
      |z - 1| = |(z + 1) + (-2)| := by congr 1; ring
      _ ≤ |z + 1| + |(-2 : ℤ)| := abs_add_le _ _
      _ = |z + 1| + 2 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg a) q)
  have hpow : |a| ^ q < |b| ^ q := by nlinarith
  by_contra! hab
  have hpow' : |b| ^ q ≤ |a| ^ q := by gcongr
  omega

lemma oriented_difference_not_square
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : ¬ ∃ c : ℤ, b ^ 2 - 2 * a = c ^ 2 := by
  rintro ⟨c, hc⟩
  have hne : b ^ 2 ≠ c ^ 2 := by intro he; apply ha; omega
  have hgap := integer_square_gap b c hne
  have he : b ^ 2 - c ^ 2 = 2 * a := by omega
  rw [he, abs_mul] at hgap
  norm_num at hgap
  have hlt := oriented_factor_abs_lt q hq z a b hb hminus hplus
  omega

lemma oriented_square_identity
    (q : ℕ) (hq : 0 < q) (z a b : ℤ)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) :
    (b ^ 2) ^ q - (2 * a) ^ q = (b ^ q - 2) ^ 2 := by
  have h2pow : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q from hq), pow_succ]
    ring
  have h2a : (2 * a) ^ q = 4 * b ^ q - 4 := by
    rw [mul_pow, h2pow]
    nlinarith only [hminus, hplus]
  have hb2 : (b ^ 2) ^ q = (b ^ q) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h2a, hb2]
  ring

end Catalan.KoChao

end

-- Source module Catalan.Classical.KoChao.SecondCongruence
section
open scoped BigOperators
namespace Catalan.KoChao

lemma prime_dvd_or_square_of_pow_sub_pow_eq_sq
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (A B C : ℤ)
    (hcop : IsCoprime A B) (h : A ^ q - B ^ q = C ^ 2) :
    (q : ℤ) ∣ C ∨ ∃ r : ℤ, A - B = r ^ 2 := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hprod : (A - B) * S = C ^ 2 := by
    rw [mul_comm]
    exact (geom_sum₂_mul A B q).trans h
  rcases gcd_sub_homogeneous_sum q hq A B hcop with hg | hg
  · right
    have hnonneg : 0 ≤ A - B := by
      have hle : B ^ q ≤ A ^ q := by nlinarith only [h, sq_nonneg C]
      exact sub_nonneg.mpr ((hq.odd_of_ne_two hq2).pow_le_pow.mp hle)
    obtain ⟨r, _, hr⟩ := Euler.sq_of_nonneg_coprime_product (A - B) S C hnonneg
      (Int.isCoprime_iff_gcd_eq_one.mpr hg) hprod
    exact ⟨r, hr⟩
  · left
    have hqd : (q : ℤ) ∣ A - B := by
      have hd := Int.gcd_dvd_left (A - B) S
      change Int.gcd (A - B) S = q at hg
      rwa [hg] at hd
    apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    rw [← hprod]
    exact dvd_mul_of_dvd_left hqd S

lemma oriented_second_congruence
    (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (z a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) (hcop : IsCoprime (b ^ 2) (2 * a)) :
    (q : ℤ) ∣ z - 3 := by
  have halt := prime_dvd_or_square_of_pow_sub_pow_eq_sq q hq (by omega)
    (b ^ 2) (2 * a) (b ^ q - 2) hcop (oriented_square_identity q hq.pos z a b hminus hplus)
  rcases halt with hdvd | hsq
  · have he : z - 3 = 2 * (b ^ q - 2) := by linarith only [hplus]
    rw [he]
    exact dvd_mul_of_dvd_right hdvd 2
  · exact False.elim (oriented_difference_not_square q hq5 z a b ha hb hminus hplus hsq)

lemma prime_eq_three_of_two_congruences
    (q : ℕ) (hq : q.Prime) (z : ℤ) (hz : (q : ℤ) ∣ z)
    (hz3 : (q : ℤ) ∣ z - 3) : q = 3 := by
  have h3 : (q : ℤ) ∣ 3 := by
    have hd := dvd_sub hz hz3
    have he : z - (z - 3) = 3 := by ring
    rwa [he] at hd
  have hn : q ∣ 3 := by exact_mod_cast h3
  exact ((Nat.dvd_prime Nat.prime_three).mp hn).resolve_left hq.ne_one

end Catalan.KoChao

end

-- Source module Catalan.Classical.Euler.Defs
section
namespace Catalan.Euler

/-- Coefficients of (2+sqrt(3))^n, using Mathlib's Pell sequence. -/
def pellX (n : ℕ) : ℕ := Pell.xn (by decide : 1 < 2) n

/-- The sqrt(3) coefficient of (2+sqrt(3))^n. -/
def pellY (n : ℕ) : ℕ := Pell.yn (by decide : 1 < 2) n

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler.Sequence
section
namespace Catalan.Euler

private lemma pell_x_step (n : ℕ) : pellX (n + 1) = pellX n * 2 + 3 * pellY n := by
  exact Pell.xn_succ (by decide : 1 < 2) n

private lemma pell_y_step (n : ℕ) : pellY (n + 1) = pellX n + pellY n * 2 := by
  exact Pell.yn_succ (by decide : 1 < 2) n

lemma pell_identity (n : ℕ) :
    (pellX n : ℤ) ^ 2 - 3 * (pellY n : ℤ) ^ 2 = 1 := by
  have h := Pell.pell_eqz (by decide : 1 < 2) n
  change (pellX n : ℤ) * pellX n - 3 * pellY n * pellY n = 1 at h
  nlinarith only [h]

lemma pell_complete (x y : ℕ) (h : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    ∃ n : ℕ, x = pellX n ∧ y = pellY n := by
  have hnat : x * x = 3 * y * y + 1 := by
    have he : (x : ℤ) * x = 3 * y * y + 1 := by nlinarith only [h]
    exact_mod_cast he
  apply Pell.eq_pell (by decide : 1 < 2)
  change x * x - 3 * y * y = 1
  omega

lemma pell_x_double (n : ℕ) : pellX (2 * n) + 1 = 2 * pellX n ^ 2 := by
  have hadd := Pell.xn_add (by decide : 1 < 2) n n
  change pellX (n + n) = pellX n * pellX n + 3 * pellY n * pellY n at hadd
  have hnat : pellX n ^ 2 = 3 * pellY n ^ 2 + 1 := by
    have he : (pellX n : ℤ) ^ 2 = 3 * (pellY n : ℤ) ^ 2 + 1 := by
      nlinarith only [pell_identity n]
    exact_mod_cast he
  rw [← two_mul] at hadd
  nlinarith only [hadd, hnat]

lemma pell_y_double (n : ℕ) : pellY (2 * n) = 2 * pellX n * pellY n := by
  have hadd := Pell.yn_add (by decide : 1 < 2) n n
  change pellY (n + n) = pellX n * pellY n + pellY n * pellX n at hadd
  rw [← two_mul] at hadd
  nlinarith only [hadd]

lemma pell_x_odd (n : ℕ) : pellX (2 * n + 1) = (pellY n + pellY (n + 1)) ^ 2 + 1 := by
  have hnat : pellX n ^ 2 = 3 * pellY n ^ 2 + 1 := by
    have he : (pellX n : ℤ) ^ 2 = 3 * (pellY n : ℤ) ^ 2 + 1 := by
      nlinarith only [pell_identity n]
    exact_mod_cast he
  rw [pell_x_step, pell_y_step, pell_y_double]
  nlinarith only [pell_x_double n, hnat]

lemma pell_y_odd (n : ℕ) : pellY (2 * n + 1) + 1 = 2 * pellX n * pellY (n + 1) := by
  rw [pell_y_step (2 * n), pell_y_step n, pell_y_double]
  nlinarith only [pell_x_double n]

lemma pell_x_odd_iff (n : ℕ) : Odd (pellX n) ↔ Even n := by
  cases n with
  | zero => simp [pellX]
  | succ n =>
      have hy := Pell.yn_modEq_two (by decide : 1 < 2) n
      change pellY n % 2 = n % 2 at hy
      have hx := pell_x_step n
      simp only [Nat.odd_iff, Nat.even_iff]
      omega

lemma pell_y_odd_iff (n : ℕ) : Odd (pellY n) ↔ Odd n := by
  have h := Pell.yn_modEq_two (by decide : 1 < 2) n
  change pellY n % 2 = n % 2 at h
  simp only [Nat.odd_iff, h]

lemma pell_x_eq_one_iff (n : ℕ) : pellX n = 1 ↔ n = 0 := by
  change Pell.xn (by decide : 1 < 2) n = Pell.xn (by decide : 1 < 2) 0 ↔ n = 0
  exact (Pell.strictMono_x (by decide : 1 < 2)).injective.eq_iff

lemma pell_y_pos (n : ℕ) (hn : 0 < n) : 0 < pellY n := by
  exact Pell.strictMono_y (by decide : 1 < 2) hn

lemma pell_xy_coprime (n : ℕ) : Nat.Coprime (pellX n) (pellY n) := by
  exact Pell.xy_coprime (by decide : 1 < 2) n

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler.Bridge
section
namespace Catalan.Euler

lemma pell_complete_int (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 - 3 * y ^ 2 = 1) :
    ∃ n : ℕ, x = (pellX n : ℤ) ∧ y = (pellY n : ℤ) := by
  have hn : (x.natAbs : ℤ) ^ 2 - 3 * (y.natAbs : ℤ) ^ 2 = 1 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  obtain ⟨n, hxn, hyn⟩ := pell_complete x.natAbs y.natAbs hn
  refine ⟨n, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hx] using
      congrArg (fun a : ℕ => (a : ℤ)) hxn
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hy] using
      congrArg (fun a : ℕ => (a : ℤ)) hyn

lemma euler_solution_pell
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 2 = y ^ 3 + 1) :
    ∃ a n : ℕ, y + 1 = 3 * (a : ℤ) ^ 2 ∧ pellY n + 1 = 2 * a ^ 2 := by
  obtain ⟨a, b, ha, hb, hya, hquad⟩ := euler_three_square_factors x y hx hy h
    (euler_three_dvd_y_add_one x y hx hy h)
  have hy' : y = 3 * a ^ 2 - 1 := by linarith
  have hb' : b ^ 2 = 3 * a ^ 4 - 3 * a ^ 2 + 1 := by
    rw [hy'] at hquad
    nlinarith only [hquad]
  have hPell : (2 * b) ^ 2 - 3 * (2 * a ^ 2 - 1) ^ 2 = 1 := by
    nlinarith only [hb']
  have hYpos : 0 ≤ 2 * a ^ 2 - 1 := by
    have h1 : 1 ≤ a := ha
    nlinarith
  obtain ⟨n, hXn, hYn⟩ := pell_complete_int (2 * b) (2 * a ^ 2 - 1)
    (by positivity) hYpos hPell
  refine ⟨a.natAbs, n, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, sq_abs] using hya
  · have he : (pellY n : ℤ) + 1 = 2 * (a.natAbs : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
      linarith only [hYn]
    exact_mod_cast he

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler.NegativePell
section
namespace Catalan.Euler

lemma negative_pell_two_param (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 2 * x ^ 2 - y ^ 2 = 1) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 - 2 * b ^ 2 = 1 ∧
      (x = 2 * a ^ 2 - 1 + 2 * a * b ∨
       x = 2 * a ^ 2 - 1 - 2 * a * b) := by
  have hxpos : 0 < x := by nlinarith [sq_nonneg y]
  have hyodd : Odd y := by
    apply Int.odd_iff.mpr
    have hmod := congrArg (fun z : ℤ => z % 2) h
    have hcases : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hcases with heven | hodd
    · norm_num [pow_two, Int.sub_emod, Int.mul_emod, heven] at hmod
    · exact hodd
  obtain ⟨t, ht⟩ := hyodd
  have ht0 : 0 ≤ t := by omega
  have htriple : PythagoreanTriple t (t + 1) x := by
    change t * t + (t + 1) * (t + 1) = x * x
    rw [ht] at h
    nlinarith
  have hcop : Int.gcd t (t + 1) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    exact ⟨-1, 1, by ring⟩
  obtain ⟨m, n, hlegs, hsum, _, _⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨htriple, hcop⟩
  have hsum' : x = m ^ 2 + n ^ 2 := by
    rcases hsum with hsum | hsum
    · exact hsum
    · nlinarith [sq_nonneg m, sq_nonneg n]
  have hprod0 : 0 ≤ 2 * m * n := by
    rcases hlegs with hlegs | hlegs <;> omega
  have hprod : 2 * |m| * |n| = 2 * m * n := by
    calc
      2 * |m| * |n| = |2 * m * n| := by simp only [abs_mul]; norm_num
      _ = 2 * m * n := abs_of_nonneg hprod0
  have hsq : n ^ 2 ≤ m ^ 2 := by
    rcases hlegs with hlegs | hlegs <;> omega
  have habs : |n| ≤ |m| := sq_le_sq.mp hsq
  have hsumAbs : x = |m| ^ 2 + |n| ^ 2 := by simpa only [sq_abs] using hsum'
  rcases hlegs with hlegs | hlegs
  · have hdiff : 2 * |m| * |n| - (|m| ^ 2 - |n| ^ 2) = 1 := by
      rw [hprod, sq_abs, sq_abs]
      omega
    refine ⟨|m| + |n|, |m|, by positivity, abs_nonneg _, ?_, Or.inr ?_⟩
    · nlinarith
    · nlinarith
  · have hdiff : (|m| ^ 2 - |n| ^ 2) - 2 * |m| * |n| = 1 := by
      rw [hprod, sq_abs, sq_abs]
      omega
    refine ⟨|m| - |n|, |n|, sub_nonneg.mpr habs, abs_nonneg _, ?_, Or.inl ?_⟩
    · nlinarith
    · nlinarith

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler.QuarticTwo
section
namespace Catalan.Euler

lemma quartic_pell_two (x y : ℤ) (h : x ^ 4 - 2 * y ^ 2 = 1) :
    (x = 1 ∨ x = -1) ∧ y = 0 := by
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hxodd : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hx4even : Even (x ^ 4) := by
      have he := Even.mul_left hxe (x ^ 3)
      simpa only [← pow_succ] using he
    have hxp : x ^ 4 = 1 + 2 * y ^ 2 := by linarith
    have h2even : Even (2 * y ^ 2) := by
      exact Even.mul_right (show Even (2 : ℤ) by norm_num) (y ^ 2)
    have hx4odd : Odd (x ^ 4) := by
      rw [hxp]
      simpa only [add_comm] using h2even.add_one
    exact odd_not_even (x ^ 4) hx4odd hx4even
  obtain ⟨m, hm⟩ := hxodd
  let k : ℤ := m * (m + 1)
  have hk : 0 ≤ k := by
    dsimp [k]
    by_cases hm0 : 0 ≤ m
    · exact mul_nonneg hm0 (by omega)
    · have hmle : m ≤ 0 := by omega
      have hm1le : m + 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos hmle hm1le
  have hx2 : x ^ 2 = 1 + 4 * k := by
    dsimp [k]
    rw [hm]
    ring
  have hx4 : x ^ 4 = (1 + 4 * k) ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  have hsq : (4 * k) * (2 * k + 1) = y ^ 2 := by
    nlinarith [h, hx4]
  have hgcd : (4 * k).gcd (2 * k + 1) = 1 := by
    rw [Int.gcd_eq_one_iff]
    intro c hc1 hc2
    have hc_two : c ∣ 2 := by
      have htmp := dvd_sub (dvd_mul_of_dvd_right hc2 2) hc1
      have htmp' : c ∣ (2 * (2 * k + 1) - 4 * k) := htmp
      convert htmp' using 1
      ring
    have htmp := dvd_sub hc2 (dvd_mul_of_dvd_right hc_two k)
    have htmp' : c ∣ ((2 * k + 1) - k * 2) := htmp
    convert htmp' using 1
    ring
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hgcd hsq
  · have h4k : 4 * k = a ^ 2 := ha
    have hfac : (x - a) * (x + a) = 1 := by
      calc
        (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
        _ = 1 := by rw [hx2, h4k]; ring
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac) with hpos | hneg
    ·
      have hxval : x = 1 := by linarith [hpos.1, hpos.2]
      refine ⟨Or.inl hxval, ?_⟩
      rw [hxval] at h
      nlinarith
      
    · 
      have hxval : x = -1 := by linarith [hneg.1, hneg.2]
      refine ⟨Or.inr hxval, ?_⟩
      rw [hxval] at h
      nlinarith
  · have h4k_nonneg : 0 ≤ 4 * k := by positivity
    have ha0 : a = 0 := by nlinarith [ha, sq_nonneg a]
    have h4k : 4 * k = a ^ 2 := by nlinarith [ha, ha0]
    have hfac : (x - a) * (x + a) = 1 := by
      calc
        (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
        _ = 1 := by rw [hx2, h4k]; ring
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac) with hpos | hneg
    · 
      have hxval : x = 1 := by linarith [hpos.1, hpos.2]
      refine ⟨Or.inl hxval, ?_⟩
      rw [hxval] at h
      nlinarith
      
    · 
      have hxval : x = -1 := by linarith [hneg.1, hneg.2]
      refine ⟨Or.inr hxval, ?_⟩
      rw [hxval] at h
      nlinarith

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler.QuarticThree
section
namespace Catalan.Euler

lemma quartic_pell_three (x y : ℤ) (h : x ^ 4 - 3 * y ^ 2 = 1) :
    (x = 1 ∨ x = -1) ∧ y = 0
 := by
  have hxcast : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
    simp only [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hycast : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
    simp only [Int.natCast_natAbs, sq_abs]
  have hcomplete : (((x.natAbs ^ 2 : ℕ) : ℤ)) ^ 2 - 3 * (y.natAbs : ℤ) ^ 2 = 1 := by
    rw [hxcast, hycast]
    nlinarith only [h]
  obtain ⟨n, hnX, _⟩ := pell_complete (x.natAbs ^ 2) y.natAbs hcomplete
  have hX : (pellX n : ℤ) = x ^ 2 := by rw [← hnX, hxcast]
  have hnEven : Even n := by
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · obtain ⟨j, hj⟩ := ho
      have hh := hX
      rw [hj, pell_x_odd, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hh
      have hs := sq_sub_sq_eq_one x ((pellY j + pellY (j + 1) : ℕ) : ℤ)
        (by nlinarith only [hh])
      have hzero : pellY j + pellY (j + 1) = 0 := by exact_mod_cast hs.2
      have hpos := pell_y_pos (j + 1) (by omega)
      omega
  obtain ⟨k, hk⟩ := hnEven
  have hn2 : n = 2 * k := by omega
  have hdouble : (pellX (2 * k) : ℤ) + 1 = 2 * (pellX k : ℤ) ^ 2 := by
    exact_mod_cast pell_x_double k
  have hX2 : (pellX (2 * k) : ℤ) = x ^ 2 := by simpa only [hn2] using hX
  have hnegative : 2 * (pellX k : ℤ) ^ 2 - x ^ 2 = 1 := by
    nlinarith only [hdouble, hX2]
  have hkOdd : Odd (pellX k) := by
    have hmod : (2 : ZMod 4) * (pellX k : ZMod 4) ^ 2 - (x : ZMod 4) ^ 2 = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        using congrArg (fun z : ℤ => (z : ZMod 4)) hnegative
    have hfinite : ∀ a b : ZMod 4, 2 * a ^ 2 - b ^ 2 = 1 → a.val % 2 = 1 := by decide
    have hv := hfinite (pellX k : ZMod 4) (x : ZMod 4) hmod
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at hv
    exact Nat.odd_iff.mpr hv
  obtain ⟨m, hm⟩ := (pell_x_odd_iff k).mp hkOdd
  have hk2 : k = 2 * m := by omega
  have hdoublem : (pellX k : ℤ) + 1 = 2 * (pellX m : ℤ) ^ 2 := by
    rw [hk2]
    exact_mod_cast pell_x_double m
  obtain ⟨a, b, ha, _, hab, hforms⟩ :=
    negative_pell_two_param (pellX k : ℤ) |x| (Int.natCast_nonneg _) (abs_nonneg _)
      (by simpa only [sq_abs] using hnegative)
  have hasq : ∃ A : ℤ, 0 ≤ A ∧ a = A ^ 2 := by
    rcases hforms with hplus | hminus
    · have hcop : IsCoprime a (a + b) := by
        refine ⟨a + 2 * b, -2 * b, ?_⟩
        nlinarith only [hab]
      have hprod : a * (a + b) = (pellX m : ℤ) ^ 2 := by
        nlinarith only [hplus, hdoublem]
      exact sq_of_nonneg_coprime_product a (a + b) (pellX m : ℤ) ha hcop hprod
    · have hcop : IsCoprime a (a - b) := by
        refine ⟨a - 2 * b, 2 * b, ?_⟩
        nlinarith only [hab]
      have hprod : a * (a - b) = (pellX m : ℤ) ^ 2 := by
        nlinarith only [hminus, hdoublem]
      exact sq_of_nonneg_coprime_product a (a - b) (pellX m : ℤ) ha hcop hprod
  obtain ⟨A, _, haA⟩ := hasq
  have hquartic : A ^ 4 - 2 * b ^ 2 = 1 := by
    rw [haA] at hab
    nlinarith only [hab]
  obtain ⟨hA, hb0⟩ := quartic_pell_two A b hquartic
  have ha1 : a = 1 := by
    rcases hA with hA | hA <;> simp only [hA] at haA <;> norm_num at haA ⊢ <;> exact haA
  have hXk : (pellX k : ℤ) = 1 := by
    rcases hforms with hplus | hminus
    · simpa [ha1, hb0] using hplus
    · simpa [ha1, hb0] using hminus
  have hx2 : x ^ 2 = 1 := by nlinarith only [hnegative, hXk]
  have hxpm := (sq_sub_sq_eq_one x 0 (by simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hx2)).1
  refine ⟨hxpm, ?_⟩
  nlinarith only [h, hx2, sq_nonneg y]

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler.SquareIndex
section
namespace Catalan.Euler

lemma pell_y_plus_one_twice_square_of_x_square_trivial
    (htriv : ∀ n a : ℕ, pellX n = a ^ 2 → n = 0)
    (n a : ℕ) (h : pellY n + 1 = 2 * a ^ 2) : n = 1 := by
  have hsquare (u v w : ℕ) (hc : u.Coprime v) (he : u * v = w ^ 2) :
      ∃ t : ℕ, u = t ^ 2 := by
    apply exists_eq_pow_of_mul_eq_pow ?_ he
    change IsUnit (Nat.gcd u v)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  have hnodd : Odd n := (pell_y_odd_iff n).mp (by
    apply Nat.odd_iff.mpr
    omega)
  obtain ⟨m, hm⟩ := hnodd
  have hn : n = 2 * m + 1 := by omega
  subst n
  have hprod : pellX m * pellY (m + 1) = a ^ 2 := by
    have hy := pell_y_odd m
    nlinarith only [hy, h]
  have hstep : pellY (m + 1) = pellX m + 2 * pellY m := by
    simpa only [pellY, pellX, Nat.mul_comm] using Pell.yn_succ (by decide : 1 < 2) m
  by_cases hXm : Odd (pellX m)
  · have hcop : (pellX m).Coprime (pellY (m + 1)) := by
      rw [hstep, Nat.coprime_self_add_right]
      exact hXm.coprime_two_right.mul_right (pell_xy_coprime m)
    obtain ⟨b, hb⟩ := hsquare (pellX m) (pellY (m + 1)) a hcop hprod
    have hm0 := htriv m b hb
    omega
  · have hXeven : Even (pellX m) := (Nat.even_or_odd _).resolve_right hXm
    obtain ⟨u, hu⟩ := hXeven
    have hXu : pellX m = 2 * u := by omega
    have hYnext : pellY (m + 1) = 2 * (u + pellY m) := by
      rw [hstep, hXu]
      ring
    have h4 : a ^ 2 = 4 * (u * (u + pellY m)) := by
      rw [← hprod, hXu, hYnext]
      ring
    have hadvd : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by
      rw [h4]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
    obtain ⟨c, hc⟩ := hadvd
    have hhalf : u * (u + pellY m) = c ^ 2 := by
      rw [hc] at h4
      nlinarith only [h4]
    have hcopUY : u.Coprime (pellY m) := by
      apply Nat.Coprime.of_dvd_left _ (pell_xy_coprime m)
      rw [hXu]
      exact dvd_mul_left u 2
    have hcopHalf : (u + pellY m).Coprime u :=
      (Nat.coprime_self_add_right.mpr hcopUY).symm
    obtain ⟨d, hd⟩ := hsquare (u + pellY m) u c hcopHalf (by
      simpa only [Nat.mul_comm] using hhalf)
    have hYsquare : pellY (m + 1) = 2 * d ^ 2 := by rw [hYnext, hd]
    have hmNotEven : ¬ Even m := fun he => hXm ((pell_x_odd_iff m).mpr he)
    have hmOdd : Odd m := (Nat.even_or_odd m).resolve_left hmNotEven
    obtain ⟨k, hk⟩ := hmOdd
    have hind : m + 1 = 2 * (k + 1) := by omega
    rw [hind, pell_y_double] at hYsquare
    have hprodK : pellX (k + 1) * pellY (k + 1) = d ^ 2 := by
      nlinarith only [hYsquare]
    obtain ⟨e, he⟩ := hsquare (pellX (k + 1)) (pellY (k + 1)) d
      (pell_xy_coprime (k + 1)) hprodK
    have hk0 := htriv (k + 1) e he
    omega

end Catalan.Euler

end

-- Source module Catalan.Classical.Euler
section
namespace Catalan.Euler

lemma pell_x_square_index_zero (n a : ℕ) (h : pellX n = a ^ 2) : n = 0 := by
  have hp := pell_identity n
  rw [h, Nat.cast_pow] at hp
  have hquartic : (a : ℤ) ^ 4 - 3 * (pellY n : ℤ) ^ 2 = 1 := by
    nlinarith only [hp]
  obtain ⟨ha, _⟩ := quartic_pell_three (a : ℤ) (pellY n : ℤ) hquartic
  have ha1 : a = 1 := by
    rcases ha with ha | ha <;> omega
  apply (pell_x_eq_one_iff n).mp
  simpa only [ha1, one_pow] using h

lemma pell_y_plus_one_twice_square (n a : ℕ)
    (h : pellY n + 1 = 2 * a ^ 2) : n = 1 :=
  pell_y_plus_one_twice_square_of_x_square_trivial pell_x_square_index_zero n a h

end Catalan.Euler

namespace Catalan

theorem euler_square_cube (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) :
    (x = 3 ∨ x = -3) ∧ y = 2 := by
  obtain ⟨a, n, hya, hn⟩ := Euler.euler_solution_pell x y hx hy h
  have hn1 := Euler.pell_y_plus_one_twice_square n a hn
  have hY1 : Euler.pellY 1 = 1 := by norm_num [Euler.pellY, Pell.yn_succ]
  rw [hn1, hY1] at hn
  have ha : a ^ 2 = 1 := by omega
  have haZ : (a : ℤ) ^ 2 = 1 := by exact_mod_cast ha
  have hy2 : y = 2 := by rw [haZ] at hya; omega
  refine ⟨?_, hy2⟩
  have hx9 : x ^ 2 = (3 : ℤ) ^ 2 := by norm_num [hy2] at h ⊢; exact h
  exact eq_or_eq_neg_of_sq_eq_sq x 3 hx9

end Catalan

end

-- Source module Catalan.Classical.KoChao
section
namespace Catalan

theorem koChao_p_two (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (x = 3 ∨ x = -3) ∧ y = 2 ∧ q = 3 := by
  have hq3 : q = 3 := by
    by_contra hq3
    have hq5 : 5 ≤ q := by
      have hqge := hq.two_le
      have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
      omega
    have hqx := KoChao.square_base_q_dvd_x q hq hq2 x y hx hy h
    have hxodd := (KoChao.square_base_positive_even q hq hq2 x y hx hy h).2.2
    obtain ⟨z, a, b, hz, ha, hb, _, hminus, hplus, hcop⟩ :=
      KoChao.square_base_oriented_factors q hq hq2 x y hx hy hxodd h
    have hqz : (q : ℤ) ∣ z := by
      rcases hz with hz | hz
      · simpa only [hz] using hqx
      · simpa only [hz, dvd_neg] using hqx
    have hqz3 := KoChao.oriented_second_congruence q hq hq5 z a b ha hb hminus hplus hcop
    exact hq3 (KoChao.prime_eq_three_of_two_congruences q hq z hqz hqz3)
  have heuler := euler_square_cube x y hx hy (by simpa only [hq3] using h)
  exact ⟨heuler.1, heuler.2, hq3⟩

end Catalan

end

theorem OMA.solution : OMA.R_oeis_a102297_R1.H1 := Catalan.koChao_p_two
