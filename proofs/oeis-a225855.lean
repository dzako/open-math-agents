import OMAStatements.S_oeis_a225855
import Mathlib

namespace OMA.P_oeis_a225855

open Finset

private def weight (n : ℕ) : ℤ := (-1) ^ (Nat.digits 2 n).sum

private theorem digitSum_appendBit (d n : ℕ) (hd : d < 2) :
    (Nat.digits 2 (d + 2 * n)).sum = d + (Nat.digits 2 n).sum := by
  by_cases hn : d = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := hn
    simp
  · rw [Nat.digits_add 2 (by decide) d n hd (by omega), List.sum_cons]

private theorem weight_add_highBit (k n : ℕ) (hn : n < 2 ^ k) :
    weight (n + 2 ^ k) = -weight n := by
  have digitSum_highBit (k n : ℕ) (hn : n < 2 ^ k) :
      (Nat.digits 2 (n + 2 ^ k)).sum = (Nat.digits 2 n).sum + 1 := by
    induction k generalizing n with
    | zero =>
      have : n = 0 := by simpa using hn
      subst n
      decide
    | succ k ih =>
      have hmod := Nat.mod_lt n (by decide : 0 < 2)
      have hdiv : n / 2 < 2 ^ k := by
        rw [pow_succ'] at hn
        omega
      have hn₀ : n % 2 + 2 * (n / 2) = n := by omega
      have hn₁ : n + 2 ^ (k + 1) = n % 2 + 2 * (n / 2 + 2 ^ k) := by
        rw [pow_succ']
        omega
      rw [hn₁, digitSum_appendBit _ _ hmod, ih _ hdiv,
        ← Nat.add_assoc, ← digitSum_appendBit _ _ hmod, hn₀]
  rw [weight, digitSum_highBit k n hn, pow_succ, mul_neg_one]
  rfl

private theorem weight_shift (i n : ℕ) : weight (2 ^ i * n) = weight n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs (v : ℕ) : weight (2 * v) = weight v := by
      unfold weight
      rw [← zero_add (2 * v), digitSum_appendBit _ _ (by decide), zero_add]
    rw [pow_succ', mul_assoc, hs, ih]

-- Multiplication shifts an index by a single monomial for the new high bit.
private theorem binary_product {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (∑ j ∈ range (2 ^ k), (weight j : R) * x ^ j) =
      ∏ i ∈ range k, (1 - x ^ (2 ^ i)) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [pow_succ, mul_two, sum_range_add, prod_range_succ, ← ih, mul_sub, mul_one,
      sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.add_comm (2 ^ k) j, weight_add_highBit _ _ (mem_range.mp hj), Int.cast_neg, pow_add]
    ring

-- In a ring with x^p = 1, the binomial coefficients replace p - 1 powers of
-- x - 1 by a factor of p, while leaving one power of x - 1.
private theorem cyclotomic_factor {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (x : R) (hx : x ^ p = 1) :
    ∃ c : R, (x - 1) ^ p = (p : R) * (x - 1) * c := by
  let y := x - 1
  have hbin : (∑ j ∈ range (p + 1), y ^ j * (p.choose j : R)) = 1 := by
    simpa [y, hx] using (add_pow y (1 : R) p).symm
  have hdecomp :
      (∑ j ∈ range p, y ^ j * (p.choose j : R)) =
        (∑ j ∈ range (p - 1), y ^ (j + 1) * (p.choose (j + 1) : R)) + 1 := by
    have hp₀ := hp.pos
    have h : p - 1 + 1 = p := by omega
    simpa only [h, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] using
      (sum_range_succ' (fun j => y ^ j * (p.choose j : R)) (p - 1))
  let S := ∑ j ∈ range (p - 1), y ^ j * ((p.choose (j + 1) / p : ℕ) : R)
  have hmid :
      (∑ j ∈ range (p - 1), y ^ (j + 1) * (p.choose (j + 1) : R)) =
        (p : R) * y * S := by
    simp only [S, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hd := hp.dvd_choose_self (show j + 1 ≠ 0 by omega)
      (show j + 1 < p by have := mem_range.mp hj; omega)
    have h := Nat.mul_div_cancel' hd
    calc
      y ^ (j + 1) * (p.choose (j + 1) : R) =
          y ^ (j + 1) * ((p * (p.choose (j + 1) / p) : ℕ) : R) := by rw [h]
      _ = _ := by push_cast; rw [pow_succ]; ring
  rw [sum_range_succ, hdecomp, hmid, Nat.choose_self, Nat.cast_one, mul_one] at hbin
  exact ⟨-S, by change y ^ p = _; linear_combination hbin⟩

private theorem cyclotomic_power {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (x : R) (hx : x ^ p = 1) (t : ℕ) :
    ∃ c : R, (x - 1) ^ (t * (p - 1) + 1) = (p : R) ^ t * (x - 1) * c := by
  obtain ⟨c, hc⟩ := cyclotomic_factor hp x hx
  induction t with
  | zero => exact ⟨1, by simp⟩
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * c, ?_⟩
    have hp₀ : 0 < p := hp.pos
    calc
      (x - 1) ^ ((t + 1) * (p - 1) + 1) =
          (x - 1) ^ (t * (p - 1) + 1) * (x - 1) ^ (p - 1) := by
        rw [← pow_add]
        congr 1
        rw [Nat.add_mul]
        omega
      _ = (p : R) ^ t * r * (x - 1) ^ p := by
        rw [hr]
        calc
          (p : R) ^ t * (x - 1) * r * (x - 1) ^ (p - 1) =
              (p : R) ^ t * r * ((x - 1) * (x - 1) ^ (p - 1)) := by ring
          _ = _ := by rw [← pow_succ', show p - 1 + 1 = p by omega]
      _ = _ := by rw [hc, pow_succ]; ring

private theorem binary_dvd {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (x - 1) ^ k ∣ ∏ i ∈ range k, (1 - x ^ (2 ^ i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, prod_range_succ]
    apply mul_dvd_mul ih
    refine ⟨-(∑ j ∈ range (2 ^ k), x ^ j), ?_⟩
    rw [mul_neg, mul_geom_sum]
    ring

private theorem shift_range (p i k : ℕ) :
    (∑ j ∈ (range (2 ^ (i + k))).filter (fun j => 2 ^ i * p ∣ j), weight j) =
      ∑ j ∈ (range (2 ^ k)).filter (fun j => p ∣ j), weight j := by
  symm
  apply sum_bij (fun j _ => 2 ^ i * j)
  · intro j hj
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_, mul_dvd_mul_left _ hd⟩
    rw [mem_range, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (by positivity)
  · intro j hj l hl heq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) heq
  · intro j hj
    obtain ⟨hj, hdiv⟩ := mem_filter.mp hj
    obtain ⟨v, hv⟩ := hdiv
    refine ⟨p * v, mem_filter.mpr ⟨?_, dvd_mul_right p v⟩, ?_⟩
    · rw [mem_range, pow_add, hv, Nat.mul_assoc] at hj
      exact mem_range.mpr ((Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ i)).mp hj)
    · rw [hv, Nat.mul_assoc]
  · intro j hj
    exact (weight_shift i j).symm

private noncomputable def generator (R : Type*) [CommRing R] (p : ℕ) :
    AddMonoidAlgebra R (ZMod p) :=
  AddMonoidAlgebra.single 1 1

private theorem generator_pow {R : Type*} [CommRing R] (p k : ℕ) :
    generator R p ^ k = AddMonoidAlgebra.single (k : ZMod p) 1 := by
  simp [generator, nsmul_eq_mul]

private theorem generator_sum_coeff {R : Type*} [CommRing R] (p k : ℕ) :
    ((∑ j ∈ range (2 ^ k), (weight j : AddMonoidAlgebra R (ZMod p)) *
        generator R p ^ j).coeff 0) =
      ∑ j ∈ (range (2 ^ k)).filter (fun j => p ∣ j), (weight j : R) := by
  rw [Finset.sum_filter]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine sum_congr rfl fun j hj => ?_
  rw [generator_pow]
  simp [AddMonoidAlgebra.intCast_def, Finsupp.single_apply, ZMod.natCast_eq_zero_iff]

private theorem divisibility (i p : ℕ) (_hi : 0 < i) (hp : p.Prime) :
    (p : ℤ) ^ (2 ^ i) ∣ OMA.S_oeis_a225855.a (2 ^ i * p) := by
  let t := 2 ^ i
  let k := t * p - i
  have hi' : i + 1 ≤ t := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hk : t * (p - 1) + 1 ≤ k := by
    dsimp [k]
    rw [Nat.mul_sub, mul_one]
    have ht : t ≤ t * p := by simpa using Nat.mul_le_mul_left t hp.one_lt.le
    omega
  have hk' : i + k = t * p := by
    dsimp [k]
    have ht : t ≤ t * p := by simpa using Nat.mul_le_mul_left t hp.one_lt.le
    omega
  let R := ZMod (p ^ t)
  let A := AddMonoidAlgebra R (ZMod p)
  let x : A := generator R p
  have hx : x ^ p = 1 := by
    change generator R p ^ p = 1
    rw [generator_pow, ZMod.natCast_self, AddMonoidAlgebra.one_def]
  have hpt : (p : A) ^ t = 0 := by
    rw [← Nat.cast_pow, AddMonoidAlgebra.natCast_def]
    simp [R]
  obtain ⟨c, hc⟩ := cyclotomic_power hp x hx t
  rw [hpt, zero_mul, zero_mul] at hc
  have hzero : (x - 1) ^ k = 0 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hk
    rw [hv, pow_add, hc, zero_mul]
  obtain ⟨r, hr⟩ := binary_dvd x k
  rw [hzero, zero_mul] at hr
  have hsum : (∑ j ∈ range (2 ^ k), (weight j : A) * x ^ j) = 0 :=
    (binary_product x k).trans hr
  have hcoeff := congrArg (fun w : A => w.coeff 0) hsum
  change ((∑ j ∈ range (2 ^ k), (weight j : A) *
    generator R p ^ j).coeff 0) = (0 : A).coeff 0 at hcoeff
  rw [generator_sum_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hcast : ((OMA.S_oeis_a225855.a (t * p) : ℤ) : R) = 0 := by
    unfold OMA.S_oeis_a225855.a
    change ((∑ j ∈ (range (2 ^ (t * p))).filter (fun j => 2 ^ i * p ∣ j),
      weight j : ℤ) : R) = 0
    have hshift :=
      congrArg (fun b : ℕ => ∑ j ∈ (range (2 ^ b)).filter (fun j => 2 ^ i * p ∣ j),
        weight j) hk'.symm
    rw [hshift, shift_range, Int.cast_sum]
    exact hcoeff
  simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

end OMA.P_oeis_a225855

theorem OMA.solution : type_of% @OMA.S_oeis_a225855.main := by
  exact OMA.P_oeis_a225855.divisibility
