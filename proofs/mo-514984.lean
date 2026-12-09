import OMAStatements.S_mo_514984
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187411 by xor2k.

open OMA.S_mo_514984
open scoped BigOperators

namespace OMAMo514984

noncomputable def U : Poly := MvPolynomial.X 0
noncomputable def V : Poly := MvPolynomial.X 1
noncomputable def I : Ideal Poly := MvPolynomial.idealOfVars (Fin 2) ℚ
noncomputable def J : Ideal Poly := Ideal.span {U ^ 2}

lemma variable_mem (i : Fin 2) : (MvPolynomial.X i : Poly) ∈ I := by
  change MvPolynomial.X i ∈
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → Poly))
  exact Ideal.subset_span ⟨i, rfl⟩

lemma u_mem : U ∈ I := variable_mem 0
lemma v_mem : V ∈ I := variable_mem 1
lemma u_sq_mem : U ^ 2 ∈ J := Ideal.mem_span_singleton_self _

noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

lemma exponent_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent, Finsupp.add_apply, Finsupp.single_apply, show (1 : Fin 2) ≠ 0 by decide]

lemma exponent_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent, Finsupp.add_apply, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide]

lemma exponent_eq_iff (a b i j : ℕ) :
    exponent a b = exponent i j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    exact ⟨by
      simpa only [exponent_zero] using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h, by
      simpa only [exponent_one] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma coeff_subtract (p q : Poly) (d : Fin 2 →₀ ℕ) :
    (p - q).coeff d = p.coeff d - q.coeff d := by
  simpa only [MvPolynomial.lcoeff_apply] using map_sub (MvPolynomial.lcoeff ℚ d) p q

lemma coeff_of_pow_mem {p : Poly} {k : ℕ} (hp : p ∈ I ^ k)
    (i j : ℕ) (h : i + j < k) : p.coeff (exponent i j) = 0 := by
  apply (MvPolynomial.mem_pow_idealOfVars_iff' k p).mp hp
  simpa only [exponent, map_add, Finsupp.degree_single] using h

lemma coeff_of_square_mem {p : Poly} (hp : p ∈ J) (n : ℕ) :
    p.coeff (exponent 1 n) = 0 := by
  have hd : U ^ 2 ∣ p := Ideal.mem_span_singleton.mp hp
  obtain ⟨q, rfl⟩ := hd
  rw [U, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  apply if_neg
  intro h
  rw [Finsupp.single_le_iff, exponent_zero] at h
  omega

lemma coeff_of_sup_mem {p : Poly} {k n : ℕ} (hp : p ∈ I ^ k ⊔ J)
    (hn : 1 + n < k) : p.coeff (exponent 1 n) = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
  rw [MvPolynomial.coeff_add, coeff_of_pow_mem ha 1 n hn, coeff_of_square_mem hb, add_zero]

lemma coeff_pair (a b i j : ℕ) :
    (U ^ a * V ^ b).coeff (exponent i j) = if a = i ∧ b = j then 1 else 0 := by
  simp only [U, V, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    one_mul, MvPolynomial.coeff_monomial]
  change (if exponent a b = exponent i j then (1 : ℚ) else 0) = _
  have he := exponent_eq_iff a b i j
  by_cases h : a = i ∧ b = j
  · rw [if_pos (he.mpr h), if_pos h]
  · rw [if_neg (fun e => h (he.mp e)), if_neg h]

lemma coeff_u_pow (a i j : ℕ) :
    (U ^ a).coeff (exponent i j) = if a = i ∧ 0 = j then 1 else 0 := by
  simpa only [pow_zero, mul_one] using coeff_pair a 0 i j

lemma coeff_v_pow (a i j : ℕ) :
    (V ^ a).coeff (exponent i j) = if 0 = i ∧ a = j then 1 else 0 := by
  simpa only [pow_zero, one_mul] using coeff_pair 0 a i j

lemma coeff_mul_nat (p : Poly) (k : ℕ) (d : Fin 2 →₀ ℕ) :
    (p * (k : Poly)).coeff d = p.coeff d * (k : ℚ) := by
  have hc : MvPolynomial.C (k : ℚ) = (k : Poly) :=
    map_natCast (MvPolynomial.C : ℚ →+* Poly) k
  rw [← hc, mul_comm p, MvPolynomial.coeff_C_mul, mul_comm (k : ℚ)]

lemma coeff_binomial (m i : ℕ) (hi : i ≤ m) :
    ((U + V) ^ m).coeff (exponent i (m - i)) = (m.choose i : ℚ) := by
  have him : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem i him]
  · simp [coeff_mul_nat, coeff_pair]
  · intro j _ hj
    simp [coeff_mul_nat, coeff_pair, hj]

noncomputable def step (g : ℕ → ℚ) (m : ℕ) (x : Poly) : Poly :=
  U + nonlinear g m U + V + nonlinear g m V - nonlinear g m x

lemma nonlinear_mem (g : ℕ → ℚ) (m : ℕ) {x : Poly} (hx : x ∈ I) :
    nonlinear g m x ∈ I := by
  unfold nonlinear
  apply Submodule.sum_mem
  intro r _
  rw [pow_succ]
  exact I.mul_mem_left _ (I.mul_mem_left _ hx)

lemma step_mem (g : ℕ → ℚ) (m : ℕ) {x : Poly} (hx : x ∈ I) :
    step g m x ∈ I := by
  exact I.sub_mem
    (I.add_mem (I.add_mem (I.add_mem u_mem (nonlinear_mem g m u_mem)) v_mem)
      (nonlinear_mem g m v_mem))
    (nonlinear_mem g m hx)

lemma mul_close {K : Ideal Poly} {k : ℕ} {a b : Poly}
    (ha : a ∈ I) (hb : b ∈ I ^ k ⊔ K) : a * b ∈ I ^ (k + 1) ⊔ K := by
  have hle : I * (I ^ k ⊔ K) ≤ I ^ (k + 1) ⊔ K := by
    rw [Ideal.mul_sup, pow_succ' I k]
    exact sup_le le_sup_left (le_trans Ideal.mul_le_right le_sup_right)
  exact hle (Ideal.mul_mem_mul ha hb)

lemma power_close {K : Ideal Poly} {k : ℕ} {x y : Poly}
    (hx : x ∈ I) (hy : y ∈ I) (h : x - y ∈ I ^ k ⊔ K)
    (r : ℕ) (hr : 0 < r) : x ^ (r + 1) - y ^ (r + 1) ∈ I ^ (k + 1) ⊔ K := by
  have hd : x ^ r - y ^ r ∈ I ^ k ⊔ K :=
    (I ^ k ⊔ K).mem_of_dvd (sub_dvd_pow_sub_pow x y r) h
  have he : x ^ (r + 1) - y ^ (r + 1) =
      x ^ r * (x - y) + y * (x ^ r - y ^ r) := by
    rw [pow_succ x r, pow_succ y r]
    ring
  rw [he]
  exact (I ^ (k + 1) ⊔ K).add_mem
    (mul_close (I.pow_mem_of_mem hx r hr) h) (mul_close hy hd)

lemma step_close (g : ℕ → ℚ) (m : ℕ) {K : Ideal Poly} {k : ℕ} {x y : Poly}
    (hx : x ∈ I) (hy : y ∈ I) (h : x - y ∈ I ^ k ⊔ K) :
    step g m x - step g m y ∈ I ^ (k + 1) ⊔ K := by
  have hd : nonlinear g m x - nonlinear g m y ∈ I ^ (k + 1) ⊔ K := by
    unfold nonlinear
    rw [← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro r hr
    rw [← mul_sub]
    exact (I ^ (k + 1) ⊔ K).mul_mem_left _
      (power_close hx hy h r (Finset.mem_Ico.mp hr).1)
  have he : step g m x - step g m y = -(nonlinear g m x - nonlinear g m y) := by
    unfold step
    abel
  rw [he]
  exact Submodule.neg_mem _ hd

lemma law_close (g : ℕ → ℚ) (m : ℕ) (K : Ideal Poly) (z : Poly) (hz : z ∈ I)
    (hfix : step g m z - z ∈ I ^ (m + 1) ⊔ K) :
    law g m - z ∈ I ^ (m + 1) ⊔ K := by
  have aux : ∀ k ≤ m, ((step g m)^[k]) 0 ∈ I ∧
      ((step g m)^[k]) 0 - z ∈ I ^ (k + 1) ⊔ K := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [Function.iterate_zero_apply, zero_sub, zero_add, pow_one]
        have hle : I ≤ I ⊔ K := le_sup_left
        exact ⟨I.zero_mem, hle (Submodule.neg_mem I hz)⟩
    | succ k ih =>
        intro hk
        obtain ⟨hx, hd⟩ := ih (by omega)
        simp only [Function.iterate_succ_apply']
        refine ⟨step_mem g m hx, ?_⟩
        have hle : I ^ (m + 1) ⊔ K ≤ I ^ (k + 1 + 1) ⊔ K :=
          sup_le_sup (Ideal.pow_le_pow_right (by omega)) le_rfl
        have he : step g m (((step g m)^[k]) 0) - z =
            (step g m (((step g m)^[k]) 0) - step g m z) + (step g m z - z) := by
          abel
        rw [he]
        exact (I ^ (k + 1 + 1) ⊔ K).add_mem (step_close g m hx hz hd) (hle hfix)
  change ((step g m)^[m]) 0 - z ∈ I ^ (m + 1) ⊔ K
  exact (aux m le_rfl).2

noncomputable def qPoly (g : ℕ → ℚ) (m : ℕ) : Poly :=
  ∑ r ∈ Finset.Ico 1 m, MvPolynomial.C ((r + 1 : ℕ) * g r) * V ^ r

lemma q_mem (g : ℕ → ℚ) (m : ℕ) : qPoly g m ∈ I := by
  unfold qPoly
  apply Submodule.sum_mem
  intro r hr
  exact I.mul_mem_left _ (I.pow_mem_of_mem v_mem r (Finset.mem_Ico.mp hr).1)

lemma nonlinear_u_mem (g : ℕ → ℚ) (m : ℕ) : nonlinear g m U ∈ J := by
  unfold nonlinear
  apply Submodule.sum_mem
  intro r hr
  apply J.mul_mem_left
  have h : r + 1 = (r - 1) + 2 := by
    have := (Finset.mem_Ico.mp hr).1
    omega
  rw [h, pow_add]
  exact J.mul_mem_left _ u_sq_mem

lemma linear_power (K : Ideal Poly) (a b : Poly) (hb : b * b ∈ K) (r : ℕ) :
    (a + b) ^ (r + 1) - (a ^ (r + 1) + ((r + 1 : ℕ) : Poly) * a ^ r * b) ∈ K := by
  induction r with
  | zero =>
      simpa only [Nat.zero_add, pow_one, Nat.cast_one, pow_zero, one_mul, sub_self]
        using K.zero_mem
  | succ r ih =>
      have he :
          (a + b) ^ (r + 1 + 1) -
            (a ^ (r + 1 + 1) + ((r + 1 + 1 : ℕ) : Poly) * a ^ (r + 1) * b) =
          (a + b) * ((a + b) ^ (r + 1) -
            (a ^ (r + 1) + ((r + 1 : ℕ) : Poly) * a ^ r * b)) +
            (((r + 1 : ℕ) : Poly) * a ^ r) * (b * b) := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ (a + b) (r + 1),
          pow_succ a (r + 1), pow_succ a r]
        ring
      rw [he]
      exact K.add_mem (K.mul_mem_left _ ih) (K.mul_mem_left _ hb)

lemma nonlinear_linear (g : ℕ → ℚ) (m : ℕ) (b : Poly) (hb : b * b ∈ J) :
    nonlinear g m (V + b) - (nonlinear g m V + qPoly g m * b) ∈ J := by
  unfold nonlinear qPoly
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro r _
  have he :
      MvPolynomial.C (g r) * (V + b) ^ (r + 1) -
        (MvPolynomial.C (g r) * V ^ (r + 1) +
          MvPolynomial.C ((r + 1 : ℕ) * g r) * V ^ r * b) =
      MvPolynomial.C (g r) *
        ((V + b) ^ (r + 1) - (V ^ (r + 1) + ((r + 1 : ℕ) : Poly) * V ^ r * b)) := by
    rw [map_mul, map_natCast]
    ring
  rw [he]
  exact J.mul_mem_left _ (linear_power J V b hb r)

noncomputable def uniQ (g : ℕ → ℚ) (m : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 m, Polynomial.C ((r + 1 : ℕ) * g r) * Polynomial.X ^ r

noncomputable def liftV : Polynomial ℚ →+* Poly :=
  Polynomial.eval₂RingHom MvPolynomial.C V

lemma liftV_C (a : ℚ) : liftV (Polynomial.C a) = MvPolynomial.C a :=
  Polynomial.eval₂_C _ _

lemma liftV_X : liftV Polynomial.X = V := Polynomial.eval₂_X _ _

lemma lift_q (g : ℕ → ℚ) (m : ℕ) : liftV (uniQ g m) = qPoly g m := by
  simp only [uniQ, qPoly, map_sum, map_mul, map_pow, liftV_C, liftV_X]

lemma lift_coeff (p : Polynomial ℚ) (n : ℕ) :
    (liftV p).coeff (Finsupp.single 1 n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, MvPolynomial.coeff_add, hp, hq]
      simpa only [Polynomial.lcoeff_apply] using (map_add (Polynomial.lcoeff ℚ n) p q).symm
  | monomial d a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, liftV_C, liftV_X, MvPolynomial.coeff_C_mul, V,
        MvPolynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
      have he : Finsupp.single (1 : Fin 2) d = Finsupp.single 1 n ↔ n = d := by
        constructor
        · intro h
          have hd : d = n := by
            simpa only [Finsupp.single_eq_same] using congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
          exact hd.symm
        · rintro rfl
          rfl
      by_cases h : n = d
      · simp only [if_pos (he.mpr h), if_pos h, mul_one]
      · simp only [if_neg (fun e => h (he.mp e)), if_neg h, mul_zero]

lemma interval_eq (m : ℕ) (hm : 2 ≤ m) :
    Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
  ext r
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

set_option maxHeartbeats 2000000 in
lemma alpha_first (g : ℕ → ℚ) (m : ℕ) (hm : 2 ≤ m) :
    alpha g m 1 = reciprocal g (m - 1) := by
  let Q : Poly := qPoly g m
  let E : Poly := ∑ j ∈ Finset.range m, (-Q) ^ j
  let T : Poly := U * E
  let z : Poly := V + T
  have hz : z ∈ I := by
    change V + U * E ∈ I
    exact I.add_mem v_mem (by rw [mul_comm U E]; exact I.mul_mem_left _ u_mem)
  have hTT : T * T ∈ J := by
    rw [show T * T = E ^ 2 * U ^ 2 by dsimp only [T]; ring]
    exact J.mul_mem_left _ u_sq_mem
  have hgeom : (1 + Q) * E = 1 - (-Q) ^ m := by
    simpa only [sub_neg_eq_add] using mul_neg_geom_sum (-Q) m
  have hrem : U - T - Q * T ∈ I ^ (m + 1) := by
    have he : U - T - Q * T = U * (1 - (1 + Q) * E) := by
      dsimp only [T]
      ring
    rw [he, hgeom, sub_sub_cancel, pow_succ' I m]
    exact Ideal.mul_mem_mul u_mem (Ideal.pow_mem_pow (Submodule.neg_mem I (q_mem g m)) m)
  have hlin : nonlinear g m z - (nonlinear g m V + Q * T) ∈ J :=
    nonlinear_linear g m T hTT
  have hfix : step g m z - z ∈ I ^ (m + 1) ⊔ J := by
    have he : step g m z - z = (U - T - Q * T) +
        (nonlinear g m U - (nonlinear g m z - (nonlinear g m V + Q * T))) := by
      unfold step
      dsimp only [z]
      abel
    rw [he]
    have hleft : I ^ (m + 1) ≤ I ^ (m + 1) ⊔ J := le_sup_left
    have hright : J ≤ I ^ (m + 1) ⊔ J := le_sup_right
    exact (I ^ (m + 1) ⊔ J).add_mem (hleft hrem)
      (hright (J.sub_mem (nonlinear_u_mem g m) hlin))
  have hc := coeff_of_sup_mem (law_close g m J z hz hfix)
    (n := m - 1) (by omega)
  rw [coeff_subtract, sub_eq_zero] at hc
  have hv : V.coeff (exponent 1 (m - 1)) = 0 := by
    simpa using coeff_v_pow 1 1 (m - 1)
  have hlen : m - 1 + 1 = m := by omega
  have hE : liftV (∑ j ∈ Finset.range m, (-uniQ g m) ^ j) = E := by
    simp only [E, Q, map_sum, map_pow, map_neg, lift_q]
  change (law g m).coeff (exponent 1 (m - 1)) = _
  rw [hc]
  change (V + U * E).coeff (exponent 1 (m - 1)) = _
  rw [MvPolynomial.coeff_add, hv, zero_add]
  change (MvPolynomial.X 0 * E).coeff
    (Finsupp.single 0 1 + Finsupp.single 1 (m - 1)) = _
  rw [MvPolynomial.coeff_X_mul, ← hE, lift_coeff]
  simp only [reciprocal, uniQ, interval_eq m hm, hlen]

def testInput (n r : ℕ) : ℚ := if r = n then 1 else 0

lemma nonlinear_test (m : ℕ) (hm : 2 ≤ m) (x : Poly) :
    nonlinear (testInput (m - 1)) m x = x ^ m := by
  have hi : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have he : m - 1 + 1 = m := by omega
  unfold nonlinear
  rw [Finset.sum_eq_single_of_mem (m - 1) hi]
  · simp [testInput, he]
  · intro r _ hr
    simp [testInput, hr]

set_option maxHeartbeats 2000000 in
lemma alpha_test (m : ℕ) (hm : 2 ≤ m) (i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
    alpha (testInput (m - 1)) m i = -(m.choose i : ℚ) := by
  let s : Poly := U + V
  let z : Poly := s + U ^ m + V ^ m - s ^ m
  have hs : s ∈ I := I.add_mem u_mem v_mem
  have hp : U ^ m + V ^ m - s ^ m ∈ I ^ m :=
    (I ^ m).sub_mem
      ((I ^ m).add_mem (Ideal.pow_mem_pow u_mem m) (Ideal.pow_mem_pow v_mem m))
      (Ideal.pow_mem_pow hs m)
  have hdiff : z - s ∈ I ^ m := by
    rw [show z - s = U ^ m + V ^ m - s ^ m by dsimp only [z]; abel]
    exact hp
  have hz : z ∈ I := by
    rw [show z = s + (z - s) by abel]
    exact I.add_mem hs (Ideal.pow_le_self (by omega : m ≠ 0) hdiff)
  have hlen : m - 1 + 1 = m := by omega
  have he : z ^ m - s ^ m ∈ I ^ (m + 1) := by
    have hd : z - s ∈ I ^ m ⊔ (⊥ : Ideal Poly) := by
      simpa only [sup_bot_eq] using hdiff
    have h := power_close hz hs hd (m - 1) (by omega)
    simpa only [hlen, sup_bot_eq] using h
  have hfix : step (testInput (m - 1)) m z - z ∈ I ^ (m + 1) ⊔ (⊥ : Ideal Poly) := by
    have heq : step (testInput (m - 1)) m z - z = -(z ^ m - s ^ m) := by
      simp only [step, nonlinear_test m hm, z, s]
      abel
    rw [heq, sup_bot_eq]
    exact Submodule.neg_mem _ he
  have h := law_close (testInput (m - 1)) m ⊥ z hz hfix
  rw [sup_bot_eq] at h
  obtain ⟨hi₀, him⟩ := Finset.mem_Ico.mp hi
  have hc := coeff_of_pow_mem h i (m - i) (by omega)
  rw [coeff_subtract, sub_eq_zero] at hc
  have hn : (0 : ℕ) ≠ m - i := by omega
  have hi' : (0 : ℕ) ≠ i := by omega
  have hu : U.coeff (exponent i (m - i)) = 0 := by
    simpa [hn] using coeff_u_pow 1 i (m - i)
  have hv : V.coeff (exponent i (m - i)) = 0 := by
    simpa [hi'] using coeff_v_pow 1 i (m - i)
  change (law (testInput (m - 1)) m).coeff (exponent i (m - i)) = _
  rw [hc]
  simp only [z, s, coeff_subtract, coeff_binomial m i him.le, MvPolynomial.coeff_add,
    hu, hv, coeff_u_pow, coeff_v_pow, hn, hi', and_false, false_and, if_false,
    zero_add, zero_sub]

lemma prime_of_choose_dvd (m : ℕ) (hm : 2 ≤ m)
    (hall : ∀ i ∈ Finset.Ico 1 m, m ∣ m.choose i) : m.Prime := by
  by_contra hn
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hp₂ := hp.two_le
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hlt : p < m := (Nat.not_prime_iff_minFac_lt hm).mp hn
  have hchoose : ∀ k, k < p → ¬ p ∣ (m - 1).choose k := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa only [Nat.choose_zero_right] using hp.not_dvd_one
    | succ k ih =>
        intro hk hd
        have hmul : p ∣ (m - 1).choose (k + 1) * (k + 1) :=
          Nat.dvd_mul_right_of_dvd hd _
        rw [Nat.choose_succ_right_eq] at hmul
        rcases hp.dvd_mul.mp hmul with h | h
        · exact ih (by omega) h
        · have he : m - (m - 1 - k) = k + 1 := by omega
          have hd' : p ∣ k + 1 := by
            simpa only [he] using Nat.dvd_sub hpm h
          exact (not_le_of_gt hk) (Nat.le_of_dvd (by omega) hd')
  obtain ⟨a, ha⟩ := hpm
  have hma : m = a * p := ha.trans (mul_comm p a)
  have ha₀ : 0 < a := by
    by_contra h
    have hz : a = 0 := by omega
    have hmz : m = 0 := by simpa only [hz, zero_mul] using hma
    omega
  have hformula : m.choose p = a * (m - 1).choose (p - 1) := calc
    m.choose p = (a * p).choose p := congrArg (fun d => d.choose p) hma
    _ = a * (a * p - 1).choose (p - 1) := Nat.choose_mul_right hp.ne_zero
    _ = a * (m - 1).choose (p - 1) := by rw [← hma]
  have hd := hall p (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
  have hd' : a * p ∣ a * (m - 1).choose (p - 1) := by
    rwa [← hma, ← hformula]
  exact hchoose (p - 1) (by omega) (Nat.dvd_of_mul_dvd_mul_left ha₀ hd')

lemma divisor_prime {m : ℕ} (hp : m.Prime) : divisor m = m := by
  have h1 : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩
  unfold divisor
  apply Nat.dvd_antisymm
  · simpa only [Nat.choose_one_right] using Finset.gcd_dvd (f := Nat.choose m) h1
  · apply Finset.dvd_gcd
    intro i hi
    obtain ⟨hi₀, him⟩ := Finset.mem_Ico.mp hi
    exact hp.dvd_choose_self (by omega) him

end OMAMo514984

open OMAMo514984

theorem OMA.solution : type_of% @OMA.S_mo_514984.main := by
  intro m hm b hb hsupp
  have h1 : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  constructor
  · intro h
    have hbQ : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) = (divisor m : ℚ) := by
      exact_mod_cast hb
    have he : -(m : ℚ) = -(∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) := calc
      -(m : ℚ) = alpha (testInput (m - 1)) m 1 := by
        rw [alpha_test m hm 1 h1, Nat.choose_one_right]
      _ = reciprocal (testInput (m - 1)) (m - 1) := alpha_first _ m hm
      _ = ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha (testInput (m - 1)) m i := h _
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [alpha_test m hm i hi, mul_neg]
    rw [hbQ] at he
    have hdQ : (divisor m : ℚ) = (m : ℚ) := by linarith only [he]
    have hd : divisor m = m := by exact_mod_cast hdQ
    apply prime_of_choose_dvd m hm
    intro i hi
    have hdiv : divisor m ∣ m.choose i := Finset.gcd_dvd (f := Nat.choose m) hi
    simpa only [hd] using hdiv
  · intro hp
    have hb1 : b 1 = 1 := by
      have hsum : (∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ)) =
          b 1 * (m.choose 1 : ℤ) := by
        apply Finset.sum_eq_single_of_mem 1 h1
        intro i hi hne
        rw [hsupp hp i hi hne, zero_mul]
      rw [hsum, Nat.choose_one_right, divisor_prime hp] at hb
      have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      exact mul_right_cancel₀ hmz (by simpa only [one_mul] using hb)
    intro g
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simpa only [hb1, Int.cast_one, one_mul] using (alpha_first g m hm).symm
    · intro i hi hne
      rw [hsupp hp i hi hne, Int.cast_zero, zero_mul]
