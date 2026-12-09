import OMAStatements.S_mo_425004

namespace OMA.S_mo_425004.Proof

open OMA.S_mo_425004 Filter Finset
open scoped BigOperators Topology

-- Apéry basis polynomial P j x = ∏_{i < j} (x - i(i+1)) / (i+1)^2
private noncomputable def P (j : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - (i : ℝ) * ((i : ℝ) + 1)) / ((i : ℝ) + 1) ^ 2

private lemma P_zero (x : ℝ) : P 0 x = 1 := by simp [P]

private lemma P_succ (j : ℕ) (x : ℝ) :
    P (j + 1) x = P j x * ((x - (j : ℝ) * ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2) := by
  rw [P, Finset.prod_range_succ]; rfl

private lemma P_at_zero (j : ℕ) : P j 0 = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [P]
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j)]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos j)) (by simp)

-- Key shift-product identities for P
private lemma P_shift_pos (j : ℕ) (m : ℝ) :
    ((j : ℝ) + 1) ^ 2 * P (j + 1) ((m + 1) * (m + 2)) =
      (m + 1 + (j : ℝ)) * (m + 2 + (j : ℝ)) * P j (m * (m + 1)) := by
  induction j with
  | zero =>
    simp only [P_succ, P_zero, Nat.cast_zero, zero_add, add_zero, one_pow, one_mul,
      zero_mul, sub_zero, div_one]
    ring
  | succ j ih =>
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hj2 : ((j : ℝ) + 1 + 1) ≠ 0 := by positivity
    rw [P_succ (j + 1) ((m + 1) * (m + 2))]
    have hstep : ((j : ℝ) + 1 + 1) ^ 2 *
        (P (j + 1) ((m + 1) * (m + 2)) *
          (((m + 1) * (m + 2) - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1)) / (((j : ℝ) + 1) + 1) ^ 2)) =
        P (j + 1) ((m + 1) * (m + 2)) *
          ((m + 1) * (m + 2) - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1)) := by
      field_simp [hj2]
    push_cast
    rw [hstep, P_succ j (m * (m + 1))]
    have hmul : ((j : ℝ) + 1) ^ 2 *
        (P (j + 1) ((m + 1) * (m + 2)) *
          ((m + 1) * (m + 2) - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1))) =
        ((j : ℝ) + 1) ^ 2 *
        ((m + 1 + ((j : ℝ) + 1)) * (m + 2 + ((j : ℝ) + 1)) *
          (P j (m * (m + 1)) * ((m * (m + 1) - (j : ℝ) * ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2))) := by
      have h1 : ((j : ℝ) + 1) ^ 2 *
          (P (j + 1) ((m + 1) * (m + 2)) *
            ((m + 1) * (m + 2) - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1))) =
          (((j : ℝ) + 1) ^ 2 * P (j + 1) ((m + 1) * (m + 2))) *
            ((m + 1) * (m + 2) - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1)) := by ring
      rw [h1, ih]
      field_simp [hj1]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hj1) hmul

private lemma P_shift_neg (j : ℕ) (m : ℝ) :
    ((j : ℝ) + 1) ^ 2 * P (j + 1) ((m - 1) * m) =
      (m - (j : ℝ)) * (m - 1 - (j : ℝ)) * P j (m * (m + 1)) := by
  induction j with
  | zero =>
    simp only [P_succ, P_zero, Nat.cast_zero, zero_add, sub_zero, one_pow, one_mul,
      zero_mul, div_one]
    ring
  | succ j ih =>
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hj2 : ((j : ℝ) + 1 + 1) ≠ 0 := by positivity
    rw [P_succ (j + 1) ((m - 1) * m)]
    have hstep : ((j : ℝ) + 1 + 1) ^ 2 *
        (P (j + 1) ((m - 1) * m) *
          (((m - 1) * m - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1)) / (((j : ℝ) + 1) + 1) ^ 2)) =
        P (j + 1) ((m - 1) * m) *
          ((m - 1) * m - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1)) := by
      field_simp [hj2]
    push_cast
    rw [hstep, P_succ j (m * (m + 1))]
    have hmul : ((j : ℝ) + 1) ^ 2 *
        (P (j + 1) ((m - 1) * m) *
          ((m - 1) * m - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1))) =
        ((j : ℝ) + 1) ^ 2 *
        ((m - ((j : ℝ) + 1)) * (m - 1 - ((j : ℝ) + 1)) *
          (P j (m * (m + 1)) * ((m * (m + 1) - (j : ℝ) * ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2))) := by
      have h1 : ((j : ℝ) + 1) ^ 2 *
          (P (j + 1) ((m - 1) * m) *
            ((m - 1) * m - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1))) =
          (((j : ℝ) + 1) ^ 2 * P (j + 1) ((m - 1) * m)) *
            ((m - 1) * m - ((j : ℝ) + 1) * (((j : ℝ) + 1) + 1)) := by ring
      rw [h1, ih]
      field_simp [hj1]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hj1) hmul

-- Identity 1: P (j+1) ((m+1)(m+2)) - P (j+1) ((m-1)m) = (2 / (j+1)) * (2m+1) * P j (m(m+1))
private lemma P_diff (j : ℕ) (m : ℝ) :
    P (j + 1) ((m + 1) * (m + 2)) - P (j + 1) ((m - 1) * m) =
      (2 / ((j : ℝ) + 1)) * (2 * m + 1) * P j (m * (m + 1)) := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 hj1)
  have h1 := P_shift_pos j m
  have h2 := P_shift_neg j m
  calc ((j : ℝ) + 1) ^ 2 * (P (j + 1) ((m + 1) * (m + 2)) - P (j + 1) ((m - 1) * m))
      = ((j : ℝ) + 1) ^ 2 * P (j + 1) ((m + 1) * (m + 2)) -
          ((j : ℝ) + 1) ^ 2 * P (j + 1) ((m - 1) * m) := by ring
    _ = ((m + 1 + (j : ℝ)) * (m + 2 + (j : ℝ)) - (m - (j : ℝ)) * (m - 1 - (j : ℝ))) *
          P j (m * (m + 1)) := by rw [h1, h2]; ring
    _ = ((j : ℝ) + 1) ^ 2 * ((2 / ((j : ℝ) + 1)) * (2 * m + 1) * P j (m * (m + 1))) := by
          field_simp [hj1]; ring

-- Identity 2: action of the recurrence operator on P j
private lemma P_rec_zero (m : ℝ) :
    (m + 1) ^ 3 * P 0 ((m + 1) * (m + 2)) + m ^ 3 * P 0 ((m - 1) * m) -
      (2 * m + 1) * m * (m + 1) * P 0 (m * (m + 1)) =
      (2 * m + 1) * P 0 (m * (m + 1)) := by
  simp only [P_zero]; ring

private lemma P_rec_succ (j : ℕ) (m : ℝ) :
    (m + 1) ^ 3 * P (j + 1) ((m + 1) * (m + 2)) + m ^ 3 * P (j + 1) ((m - 1) * m) -
      (2 * m + 1) * m * (m + 1) * P (j + 1) (m * (m + 1)) =
      (2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 2 * P j (m * (m + 1)) +
        (((j : ℝ) + 2) ^ 2 + ((j : ℝ) + 1) ^ 2) * P (j + 1) (m * (m + 1))) := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 hj1)
  have h1 := P_shift_pos j m
  have h2 := P_shift_neg j m
  have h0 : ((j : ℝ) + 1) ^ 2 * P (j + 1) (m * (m + 1)) =
      (m * (m + 1) - (j : ℝ) * ((j : ℝ) + 1)) * P j (m * (m + 1)) := by
    rw [P_succ]; field_simp [hj1]
  calc ((j : ℝ) + 1) ^ 2 *
        ((m + 1) ^ 3 * P (j + 1) ((m + 1) * (m + 2)) + m ^ 3 * P (j + 1) ((m - 1) * m) -
          (2 * m + 1) * m * (m + 1) * P (j + 1) (m * (m + 1)))
      = (m + 1) ^ 3 * (((j : ℝ) + 1) ^ 2 * P (j + 1) ((m + 1) * (m + 2))) +
        m ^ 3 * (((j : ℝ) + 1) ^ 2 * P (j + 1) ((m - 1) * m)) -
        (2 * m + 1) * m * (m + 1) * (((j : ℝ) + 1) ^ 2 * P (j + 1) (m * (m + 1))) := by ring
    _ = ((m + 1) ^ 3 * (m + 1 + (j : ℝ)) * (m + 2 + (j : ℝ)) +
        m ^ 3 * (m - (j : ℝ)) * (m - 1 - (j : ℝ)) -
        (2 * m + 1) * m * (m + 1) * (m * (m + 1) - (j : ℝ) * ((j : ℝ) + 1))) *
          P j (m * (m + 1)) := by rw [h1, h2, h0]; ring
    _ = (2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 4 +
        (((j : ℝ) + 2) ^ 2 + ((j : ℝ) + 1) ^ 2) * (m * (m + 1) - (j : ℝ) * ((j : ℝ) + 1))) *
          P j (m * (m + 1)) := by ring
    _ = ((j : ℝ) + 1) ^ 2 * ((2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 2 * P j (m * (m + 1)) +
        (((j : ℝ) + 2) ^ 2 + ((j : ℝ) + 1) ^ 2) * P (j + 1) (m * (m + 1)))) := by
          have h4 : ((j : ℝ) + 1) ^ 2 * ((2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 2 * P j (m * (m + 1)) +
              (((j : ℝ) + 2) ^ 2 + ((j : ℝ) + 1) ^ 2) * P (j + 1) (m * (m + 1)))) =
            (2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 4 * P j (m * (m + 1)) +
              (((j : ℝ) + 2) ^ 2 + ((j : ℝ) + 1) ^ 2) *
                (((j : ℝ) + 1) ^ 2 * P (j + 1) (m * (m + 1)))) := by ring
          rw [h4, h0]; ring

-- Recurrence operator L_b u m = (m+1)^3 u(m+1) + m^3 u(m-1) - a_K(m+1) u(m)
private noncomputable def aPoly (K x : ℝ) : ℝ :=
  (2 * x - 1) * (x * (x - 1) + K ^ 2 + (K - 1) ^ 2)

private lemma aPoly_eq_first (K x : ℝ) :
    x ^ 3 + (x - 1) ^ 3 + 2 * K * (K - 1) * (2 * x - 1) = aPoly K x := by
  unfold aPoly; ring

private lemma L_on_P_zero (b : ℕ) (m : ℝ) :
    (m + 1) ^ 3 * P 0 ((m + 1) * (m + 2)) + m ^ 3 * P 0 ((m - 1) * m) -
      aPoly ((b : ℝ) + 1) (m + 1) * P 0 (m * (m + 1)) =
      (2 * m + 1) * (-2 * (b : ℝ) * ((b : ℝ) + 1) * P 0 (m * (m + 1))) := by
  have h := P_rec_zero m
  unfold aPoly
  have h1 : (2 * (m + 1) - 1) * ((m + 1) * (m + 1 - 1) + ((b : ℝ) + 1) ^ 2 + ((b : ℝ) + 1 - 1) ^ 2) =
      (2 * m + 1) * m * (m + 1) + (2 * m + 1) * (1 + 2 * (b : ℝ) * ((b : ℝ) + 1)) := by ring
  rw [h1]
  linarith

private lemma L_on_P_succ (b j : ℕ) (m : ℝ) :
    (m + 1) ^ 3 * P (j + 1) ((m + 1) * (m + 2)) + m ^ 3 * P (j + 1) ((m - 1) * m) -
      aPoly ((b : ℝ) + 1) (m + 1) * P (j + 1) (m * (m + 1)) =
      (2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 2 * P j (m * (m + 1)) -
        2 * ((b : ℝ) * ((b : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 2)) * P (j + 1) (m * (m + 1))) := by
  have h := P_rec_succ j m
  unfold aPoly
  have h1 : (2 * (m + 1) - 1) * ((m + 1) * (m + 1 - 1) + ((b : ℝ) + 1) ^ 2 + ((b : ℝ) + 1 - 1) ^ 2) =
      (2 * m + 1) * m * (m + 1) + (2 * m + 1) * ((((j : ℝ) + 2) ^ 2 + ((j : ℝ) + 1) ^ 2) +
        2 * ((b : ℝ) * ((b : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 2))) := by ring
  rw [h1]
  linarith

-- Define R_b(m) and W_b(m)
private noncomputable def alpha (b j : ℕ) : ℝ :=
  P j ((b : ℝ) * ((b : ℝ) + 1))

private noncomputable def H3 (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (((i : ℝ) + 1) ^ 3)⁻¹

private noncomputable def betaC (b j : ℕ) : ℝ :=
  alpha b j * ∑ i ∈ Finset.Ico j b, (((i : ℝ) + 1) ^ 3)⁻¹

private noncomputable def Rpoly (b : ℕ) (m : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (b + 1), alpha b j * P j (m * (m + 1))

private noncomputable def Wpoly (b : ℕ) (m : ℝ) : ℝ :=
  ∑ j ∈ Finset.range b, betaC b j * P j (m * (m + 1))

private lemma alpha_succ (b j : ℕ) :
    ((j : ℝ) + 1) ^ 2 * alpha b (j + 1) =
      ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * alpha b j := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  simp only [alpha, P_succ]
  field_simp [hj1]

private lemma alpha_pos (b j : ℕ) (hj : j ≤ b) : 0 < alpha b j := by
  simp only [alpha, P]
  refine Finset.prod_pos fun i hi => ?_
  have hib : i < b := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
  have h1 : (i : ℝ) < (b : ℝ) := by exact_mod_cast hib
  refine div_pos ?_ (by positivity)
  nlinarith

private lemma Rpoly_zero (b : ℕ) : Rpoly b 0 = 1 := by
  simp only [Rpoly, zero_mul]
  rw [Finset.sum_eq_single 0]
  · simp [alpha, P_zero]
  · intro j _ hj; rw [P_at_zero, if_neg hj, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos b)))

private lemma Rpoly_one (b : ℕ) : Rpoly b 1 = aPoly ((b : ℝ) + 1) 1 := by
  have h0 : Rpoly b 1 = ∑ j ∈ Finset.range (b + 1), alpha b j * P j 2 := by
    simp only [Rpoly]; norm_num
  have hP2 : ∀ j : ℕ, j ≥ 2 → P j 2 = 0 := by
    intro j hj
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < j)) (by norm_num)
  by_cases hb : b = 0
  · subst hb; simp [Rpoly, alpha, P_zero, aPoly]; norm_num
  · have hb1 : 1 < b + 1 := by omega
    rw [h0]
    have hsum : ∑ j ∈ Finset.range (b + 1), alpha b j * P j 2 =
        alpha b 0 * P 0 2 + alpha b 1 * P 1 2 := by
      have hsub : Finset.range 2 ⊆ Finset.range (b + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · simp [Finset.sum_range_succ]
      · intro j _ hj
        have hge2 : 2 ≤ j := by simp only [Finset.mem_range] at hj; omega
        rw [hP2 j hge2, mul_zero]
    rw [hsum]
    simp only [alpha, P_succ, P_zero, aPoly]
    norm_num
    ring

private lemma Rpoly_rec (b : ℕ) (m : ℝ) :
    (m + 1) ^ 3 * Rpoly b (m + 1) + m ^ 3 * Rpoly b (m - 1) -
      aPoly ((b : ℝ) + 1) (m + 1) * Rpoly b m = 0 := by
  simp only [Rpoly, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (b + 1),
      (m + 1) ^ 3 * (alpha b j * P j ((m + 1) * (m + 1 + 1))) +
        m ^ 3 * (alpha b j * P j ((m - 1) * (m - 1 + 1))) -
        aPoly ((b : ℝ) + 1) (m + 1) * (alpha b j * P j (m * (m + 1))) =
      (2 * m + 1) * (2 * ((j : ℝ) ^ 2 * alpha b j * (if j = 0 then 0 else P (j - 1) (m * (m + 1))) -
        ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * alpha b j * P j (m * (m + 1)))) := by
    intro j _
    have hm1 : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := by ring
    have hm2 : (m - 1) * (m - 1 + 1) = (m - 1) * m := by ring
    rw [hm1, hm2]
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, ↓reduceIte,
        zero_add, zero_sub]
      have hL := L_on_P_zero b m
      calc (m + 1) ^ 3 * (alpha b 0 * P 0 ((m + 1) * (m + 2))) +
            m ^ 3 * (alpha b 0 * P 0 ((m - 1) * m)) -
            aPoly ((b : ℝ) + 1) (m + 1) * (alpha b 0 * P 0 (m * (m + 1)))
          = alpha b 0 * ((m + 1) ^ 3 * P 0 ((m + 1) * (m + 2)) + m ^ 3 * P 0 ((m - 1) * m) -
              aPoly ((b : ℝ) + 1) (m + 1) * P 0 (m * (m + 1))) := by ring
        _ = alpha b 0 * ((2 * m + 1) * (-2 * (b : ℝ) * ((b : ℝ) + 1) * P 0 (m * (m + 1)))) := by rw [hL]
        _ = (2 * m + 1) * (2 * -((b : ℝ) * ((b : ℝ) + 1) * alpha b 0 * P 0 (m * (m + 1)))) := by ring
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hL := L_on_P_succ b j m
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      calc (m + 1) ^ 3 * (alpha b (j + 1) * P (j + 1) ((m + 1) * (m + 2))) +
            m ^ 3 * (alpha b (j + 1) * P (j + 1) ((m - 1) * m)) -
            aPoly ((b : ℝ) + 1) (m + 1) * (alpha b (j + 1) * P (j + 1) (m * (m + 1)))
          = alpha b (j + 1) * ((m + 1) ^ 3 * P (j + 1) ((m + 1) * (m + 2)) +
              m ^ 3 * P (j + 1) ((m - 1) * m) -
              aPoly ((b : ℝ) + 1) (m + 1) * P (j + 1) (m * (m + 1))) := by ring
        _ = alpha b (j + 1) * ((2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 2 * P j (m * (m + 1)) -
              2 * ((b : ℝ) * ((b : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 2)) *
                P (j + 1) (m * (m + 1)))) := by rw [hL]
        _ = (2 * m + 1) * (2 * (((j : ℝ) + 1) ^ 2 * alpha b (j + 1) * P j (m * (m + 1)) -
              ((b : ℝ) * ((b : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) *
                alpha b (j + 1) * P (j + 1) (m * (m + 1)))) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Telescope: g j = j^2 * alpha b j * P (j-1) (m(m+1))
  let g : ℕ → ℝ := fun j =>
    if j = 0 then 0 else (j : ℝ) ^ 2 * alpha b j * P (j - 1) (m * (m + 1))
  have htel : ∀ j ∈ Finset.range (b + 1),
      (j : ℝ) ^ 2 * alpha b j * (if j = 0 then 0 else P (j - 1) (m * (m + 1))) -
        ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * alpha b j * P j (m * (m + 1)) =
      g j - g (j + 1) := by
    intro j _
    have hgj : g j = (j : ℝ) ^ 2 * alpha b j * (if j = 0 then 0 else P (j - 1) (m * (m + 1))) := by
      dsimp only [g]; split_ifs <;> simp
    have hgj1 : g (j + 1) = ((j : ℝ) + 1) ^ 2 * alpha b (j + 1) * P j (m * (m + 1)) := by
      simp [g]
    rw [hgj, hgj1, alpha_succ]
  rw [Finset.sum_congr rfl htel, Finset.sum_range_sub']
  have hg0 : g 0 = 0 := by simp [g]
  have hgb1 : g (b + 1) = 0 := by
    have : g (b + 1) = ((b : ℝ) + 1) ^ 2 * alpha b (b + 1) * P b (m * (m + 1)) := by simp [g]
    rw [this, alpha_succ]; ring
  rw [hg0, hgb1, sub_self, mul_zero, mul_zero]

private lemma Wpoly_zero (b : ℕ) : Wpoly b 0 = H3 b := by
  by_cases hb : b = 0
  · subst hb; simp [Wpoly, H3]
  · simp only [Wpoly, zero_mul]
    rw [Finset.sum_eq_single 0]
    · have hico : Finset.Ico 0 b = Finset.range b := by ext i; simp
      simp [betaC, alpha, P_zero, H3, hico]
    · intro j _ hj; rw [P_at_zero, if_neg hj, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.pos_of_ne_zero hb)))

private lemma Wpoly_rec (b : ℕ) (m : ℝ) :
    (m + 1) ^ 3 * Wpoly b (m + 1) + m ^ 3 * Wpoly b (m - 1) -
      aPoly ((b : ℝ) + 1) (m + 1) * Wpoly b m =
      Rpoly b (m - 1) - Rpoly b (m + 1) := by
  -- First express RHS = -(2m+1) * ∑_{j < b} (2/(j+1)) * alpha b (j+1) * P j (m(m+1))
  have hRHS : Rpoly b (m - 1) - Rpoly b (m + 1) =
      (2 * m + 1) * ∑ j ∈ Finset.range b,
        (-(2 / ((j : ℝ) + 1)) * alpha b (j + 1) * P j (m * (m + 1))) := by
    simp only [Rpoly, Finset.sum_range_succ']
    have h0 : alpha b 0 * P 0 ((m - 1) * (m - 1 + 1)) - alpha b 0 * P 0 ((m + 1) * (m + 1 + 1)) = 0 := by
      simp [P_zero]
    rw [add_sub_add_comm, h0, add_zero, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm1 : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := by ring
    have hm2 : (m - 1) * (m - 1 + 1) = (m - 1) * m := by ring
    rw [hm1, hm2]
    have hd := P_diff j m
    calc alpha b (j + 1) * P (j + 1) ((m - 1) * m) - alpha b (j + 1) * P (j + 1) ((m + 1) * (m + 2))
        = -alpha b (j + 1) * (P (j + 1) ((m + 1) * (m + 2)) - P (j + 1) ((m - 1) * m)) := by ring
      _ = -alpha b (j + 1) * ((2 / ((j : ℝ) + 1)) * (2 * m + 1) * P j (m * (m + 1))) := by rw [hd]
      _ = (2 * m + 1) * (-(2 / ((j : ℝ) + 1)) * alpha b (j + 1) * P j (m * (m + 1))) := by ring
  rw [hRHS]
  simp only [Wpoly, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range b,
      (m + 1) ^ 3 * (betaC b j * P j ((m + 1) * (m + 1 + 1))) +
        m ^ 3 * (betaC b j * P j ((m - 1) * (m - 1 + 1))) -
        aPoly ((b : ℝ) + 1) (m + 1) * (betaC b j * P j (m * (m + 1))) =
      (2 * m + 1) * (2 * ((j : ℝ) ^ 2 * betaC b j * (if j = 0 then 0 else P (j - 1) (m * (m + 1))) -
        ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * betaC b j * P j (m * (m + 1)))) := by
    intro j _
    have hm1 : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := by ring
    have hm2 : (m - 1) * (m - 1 + 1) = (m - 1) * m := by ring
    rw [hm1, hm2]
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, ↓reduceIte,
        zero_add, zero_sub]
      have hL := L_on_P_zero b m
      calc (m + 1) ^ 3 * (betaC b 0 * P 0 ((m + 1) * (m + 2))) +
            m ^ 3 * (betaC b 0 * P 0 ((m - 1) * m)) -
            aPoly ((b : ℝ) + 1) (m + 1) * (betaC b 0 * P 0 (m * (m + 1)))
          = betaC b 0 * ((m + 1) ^ 3 * P 0 ((m + 1) * (m + 2)) + m ^ 3 * P 0 ((m - 1) * m) -
              aPoly ((b : ℝ) + 1) (m + 1) * P 0 (m * (m + 1))) := by ring
        _ = betaC b 0 * ((2 * m + 1) * (-2 * (b : ℝ) * ((b : ℝ) + 1) * P 0 (m * (m + 1)))) := by rw [hL]
        _ = (2 * m + 1) * (2 * -((b : ℝ) * ((b : ℝ) + 1) * betaC b 0 * P 0 (m * (m + 1)))) := by ring
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hL := L_on_P_succ b j m
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      calc (m + 1) ^ 3 * (betaC b (j + 1) * P (j + 1) ((m + 1) * (m + 2))) +
            m ^ 3 * (betaC b (j + 1) * P (j + 1) ((m - 1) * m)) -
            aPoly ((b : ℝ) + 1) (m + 1) * (betaC b (j + 1) * P (j + 1) (m * (m + 1)))
          = betaC b (j + 1) * ((m + 1) ^ 3 * P (j + 1) ((m + 1) * (m + 2)) +
              m ^ 3 * P (j + 1) ((m - 1) * m) -
              aPoly ((b : ℝ) + 1) (m + 1) * P (j + 1) (m * (m + 1))) := by ring
        _ = betaC b (j + 1) * ((2 * m + 1) * (2 * ((j : ℝ) + 1) ^ 2 * P j (m * (m + 1)) -
              2 * ((b : ℝ) * ((b : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 2)) *
                P (j + 1) (m * (m + 1)))) := by rw [hL]
        _ = (2 * m + 1) * (2 * (((j : ℝ) + 1) ^ 2 * betaC b (j + 1) * P j (m * (m + 1)) -
              ((b : ℝ) * ((b : ℝ) + 1) - ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) *
                betaC b (j + 1) * P (j + 1) (m * (m + 1)))) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  conv_rhs => rw [← Finset.mul_sum]
  congr 1
  -- Show ∑_{j < b} 2*(...) = ∑_{j < b} (-(2/(j+1)) * alpha b (j+1) * P j)
  let hfun : ℕ → ℝ := fun j =>
    if j = 0 then 0 else (j : ℝ) ^ 2 * betaC b j * P (j - 1) (m * (m + 1))
  have hsplit : ∀ j ∈ Finset.range b,
      2 * ((j : ℝ) ^ 2 * betaC b j * (if j = 0 then 0 else P (j - 1) (m * (m + 1))) -
        ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * betaC b j * P j (m * (m + 1))) =
      2 * (hfun j - hfun (j + 1)) +
        (-(2 / ((j : ℝ) + 1)) * alpha b (j + 1) * P j (m * (m + 1))) := by
    intro j hj
    have hjb : j < b := Finset.mem_range.mp hj
    have hh1 : hfun j = (j : ℝ) ^ 2 * betaC b j * (if j = 0 then 0 else P (j - 1) (m * (m + 1))) := by
      dsimp only [hfun]; split_ifs <;> simp
    have hh2 : hfun (j + 1) = ((j : ℝ) + 1) ^ 2 * betaC b (j + 1) * P j (m * (m + 1)) := by
      simp [hfun]
    rw [hh1, hh2]
    -- Use betaC relation: (j+1)^2 * betaC b (j+1) - (b(b+1) - j(j+1)) * betaC b j = -(1/(j+1)) * alpha b (j+1)
    have hbeta_rel : ((j : ℝ) + 1) ^ 2 * betaC b (j + 1) -
        ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * betaC b j =
        -(1 / ((j : ℝ) + 1)) * alpha b (j + 1) := by
      simp only [betaC]
      have hico : ∑ i ∈ Finset.Ico j b, (((i : ℝ) + 1) ^ 3)⁻¹ =
          (((j : ℝ) + 1) ^ 3)⁻¹ + ∑ i ∈ Finset.Ico (j + 1) b, (((i : ℝ) + 1) ^ 3)⁻¹ :=
        Finset.sum_eq_sum_Ico_succ_bot hjb _
      rw [hico]
      have ha := alpha_succ b j
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      calc ((j : ℝ) + 1) ^ 2 * (alpha b (j + 1) * ∑ i ∈ Finset.Ico (j + 1) b, (((i : ℝ) + 1) ^ 3)⁻¹) -
            ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) *
              (alpha b j * ((((j : ℝ) + 1) ^ 3)⁻¹ + ∑ i ∈ Finset.Ico (j + 1) b, (((i : ℝ) + 1) ^ 3)⁻¹))
          = (((j : ℝ) + 1) ^ 2 * alpha b (j + 1)) * ∑ i ∈ Finset.Ico (j + 1) b, (((i : ℝ) + 1) ^ 3)⁻¹ -
            (((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * alpha b j) *
              ((((j : ℝ) + 1) ^ 3)⁻¹ + ∑ i ∈ Finset.Ico (j + 1) b, (((i : ℝ) + 1) ^ 3)⁻¹) := by ring
        _ = -(((j : ℝ) + 1) ^ 2 * alpha b (j + 1)) * (((j : ℝ) + 1) ^ 3)⁻¹ := by rw [← ha]; ring
        _ = -(1 / ((j : ℝ) + 1)) * alpha b (j + 1) := by field_simp [hj1]
    have hcomb : 2 * (((j : ℝ) + 1) ^ 2 * betaC b (j + 1) -
        ((b : ℝ) * ((b : ℝ) + 1) - (j : ℝ) * ((j : ℝ) + 1)) * betaC b j) * P j (m * (m + 1)) =
        -(2 / ((j : ℝ) + 1)) * alpha b (j + 1) * P j (m * (m + 1)) := by
      rw [hbeta_rel]; ring
    linarith
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub']
  have h0 : hfun 0 = 0 := by simp [hfun]
  have hb : hfun b = 0 := by
    by_cases hbz : b = 0
    · simp [hfun, hbz]
    · simp [hfun, hbz, betaC]
  rw [h0, hb, sub_self, mul_zero, zero_add]

-- Express parts (aPoly K) n in terms of Rpoly and Wpoly!
private lemma parts_formula (k : ℕ) (hk : 2 ≤ k) :
    let K : ℝ := k
    let b : ℕ := k - 1
    ∀ n : ℕ,
      (parts (aPoly K) n).1 = ((n.factorial : ℝ) ^ 3) * Rpoly b n ∧
      (parts (aPoly K) n).2 = ((n.factorial : ℝ) ^ 3) * (Rpoly b n * (H3 n - H3 b) + Wpoly b n) := by
  intro K b
  have hK : K = (b : ℝ) + 1 := by
    dsimp only [K, b]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  have hb1 : 1 ≤ b := by omega
  -- Prove by strong induction (using 2-step induction)
  suffices h : ∀ n : ℕ,
      ((parts (aPoly K) n).1 = ((n.factorial : ℝ) ^ 3) * Rpoly b (n : ℝ) ∧
       (parts (aPoly K) n).2 = ((n.factorial : ℝ) ^ 3) * (Rpoly b (n : ℝ) * (H3 n - H3 b) + Wpoly b (n : ℝ))) ∧
      ((parts (aPoly K) (n + 1)).1 = (((n + 1).factorial : ℝ) ^ 3) * Rpoly b ((n + 1 : ℕ) : ℝ) ∧
       (parts (aPoly K) (n + 1)).2 = (((n + 1).factorial : ℝ) ^ 3) * (Rpoly b ((n + 1 : ℕ) : ℝ) * (H3 (n + 1) - H3 b) + Wpoly b ((n + 1 : ℕ) : ℝ))) by
    exact fun n => (h n).1
  intro n
  induction n with
  | zero =>
    constructor
    · constructor
      · simp [parts, Rpoly_zero]
      · simp [parts, Rpoly_zero, Wpoly_zero, H3]
    · constructor
      · simp [parts, hK, Rpoly_one]
      · simp only [parts, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_pow, one_mul]
        have hW1 : Wpoly b 1 - aPoly ((b : ℝ) + 1) 1 * Wpoly b 0 = Rpoly b (-1) - Rpoly b 1 := by
          have := Wpoly_rec b 0
          simpa using this
        have hRm1 : Rpoly b (-1) = 1 := by
          have : (-1 : ℝ) * (-1 + 1) = 0 := by ring
          simp only [Rpoly, this]
          rw [Finset.sum_eq_single 0]
          · simp [alpha, P_zero]
          · intro j _ hj; rw [P_at_zero, if_neg hj, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos b)))
        rw [Wpoly_zero, Rpoly_one, hRm1] at hW1
        have hH1 : H3 1 = 1 := by simp [H3]
        rw [hH1, Rpoly_one]
        linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rcases ih.1 with ⟨hp0, hq0⟩
    rcases ih.2 with ⟨hp1, hq1⟩
    have hf1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    constructor
    · simp only [parts]
      rw [hp1, hp0, hK]
      have hrec := Rpoly_rec b ((n : ℝ) + 1)
      have h1 : ((n : ℝ) + 1 + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      have h2 : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
      rw [h1, h2] at hrec
      have hfac : ((n + 2).factorial : ℝ) ^ 3 = ((n : ℝ) + 2) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 := by
        rw [hf2]; ring
      have hfac0 : ((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 3 = ((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 := by
        rw [hf1]; ring
      rw [hfac, ← mul_assoc (((n : ℝ) + 1) ^ 6), hfac0]
      have hR : ((n : ℝ) + 2) ^ 3 * Rpoly b ((n + 2 : ℕ) : ℝ) =
          aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * Rpoly b ((n : ℝ) + 1) -
          ((n : ℝ) + 1) ^ 3 * Rpoly b (n : ℝ) := by
        have h1' : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        have hrec' := hrec
        rw [h1'] at hrec'
        rw [h1']
        linarith
      calc aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) ^ 3 * Rpoly b ((n + 1 : ℕ) : ℝ)) -
            ((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 * Rpoly b (n : ℝ)
          = ((n + 1).factorial : ℝ) ^ 3 *
            (aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * Rpoly b ((n : ℝ) + 1) -
              ((n : ℝ) + 1) ^ 3 * Rpoly b (n : ℝ)) := by rw [hm]; ring
        _ = ((n + 1).factorial : ℝ) ^ 3 * (((n : ℝ) + 2) ^ 3 * Rpoly b ((n + 2 : ℕ) : ℝ)) := by rw [← hR]
        _ = ((n : ℝ) + 2) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 * Rpoly b ((n + 2 : ℕ) : ℝ) := by ring
    · simp only [parts]
      rw [hq1, hq0, hK]
      have hRrec := Rpoly_rec b ((n : ℝ) + 1)
      have hWrec := Wpoly_rec b ((n : ℝ) + 1)
      have h1 : ((n : ℝ) + 1 + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      have h2 : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
      have h1' : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [h1, h2] at hRrec hWrec
      have hH_prev : H3 n = H3 (n + 1) - (((n : ℝ) + 1) ^ 3)⁻¹ := by
        simp only [H3, Finset.sum_range_succ]; ring
      have hH_next : H3 (n + 2) = H3 (n + 1) + (((n : ℝ) + 2) ^ 3)⁻¹ := by
        simp only [H3, Finset.sum_range_succ]; push_cast; ring
      have hfac : ((n + 2).factorial : ℝ) ^ 3 = ((n : ℝ) + 2) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 := by
        rw [hf2]; ring
      have hfac0 : ((n : ℝ) + 1) ^ 6 * (n.factorial : ℝ) ^ 3 = ((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 := by
        rw [hf1]; ring
      rw [hfac, ← mul_assoc (((n : ℝ) + 1) ^ 6), hfac0, hH_prev, hH_next]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have hinv1 : ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hn1)
      have hinv2 : ((n : ℝ) + 2) ^ 3 * (((n : ℝ) + 2) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hn2)
      have hR : ((n : ℝ) + 2) ^ 3 * Rpoly b ((n + 2 : ℕ) : ℝ) =
          aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * Rpoly b ((n : ℝ) + 1) -
          ((n : ℝ) + 1) ^ 3 * Rpoly b (n : ℝ) := by
        have hrec' := hRrec; rw [h1'] at hrec'; rw [h1']; linarith
      have hW : ((n : ℝ) + 2) ^ 3 * Wpoly b ((n + 2 : ℕ) : ℝ) =
          aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * Wpoly b ((n : ℝ) + 1) -
          ((n : ℝ) + 1) ^ 3 * Wpoly b (n : ℝ) +
          Rpoly b (n : ℝ) - Rpoly b ((n + 2 : ℕ) : ℝ) := by
        have hrec' := hWrec; rw [h1'] at hrec'; rw [h1']; linarith
      rw [hm]
      have hcomb :
          aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * (Rpoly b ((n : ℝ) + 1) * (H3 (n + 1) - H3 b) + Wpoly b ((n : ℝ) + 1)) -
          ((n : ℝ) + 1) ^ 3 * (Rpoly b (n : ℝ) * (H3 (n + 1) - (((n : ℝ) + 1) ^ 3)⁻¹ - H3 b) + Wpoly b (n : ℝ)) =
          ((n : ℝ) + 2) ^ 3 * (Rpoly b ((n + 2 : ℕ) : ℝ) * (H3 (n + 1) + (((n : ℝ) + 2) ^ 3)⁻¹ - H3 b) +
            Wpoly b ((n + 2 : ℕ) : ℝ)) := by
        have hstep1 :
            ((n : ℝ) + 1) ^ 3 * (Rpoly b (n : ℝ) * (H3 (n + 1) - (((n : ℝ) + 1) ^ 3)⁻¹ - H3 b) + Wpoly b (n : ℝ)) =
            ((n : ℝ) + 1) ^ 3 * Rpoly b (n : ℝ) * (H3 (n + 1) - H3 b) -
            Rpoly b (n : ℝ) * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) ^ 3)⁻¹) +
            ((n : ℝ) + 1) ^ 3 * Wpoly b (n : ℝ) := by ring
        have hstep2 :
            ((n : ℝ) + 2) ^ 3 * (Rpoly b ((n + 2 : ℕ) : ℝ) * (H3 (n + 1) + (((n : ℝ) + 2) ^ 3)⁻¹ - H3 b) +
              Wpoly b ((n + 2 : ℕ) : ℝ)) =
            (((n : ℝ) + 2) ^ 3 * Rpoly b ((n + 2 : ℕ) : ℝ)) * (H3 (n + 1) - H3 b) +
            Rpoly b ((n + 2 : ℕ) : ℝ) * (((n : ℝ) + 2) ^ 3 * (((n : ℝ) + 2) ^ 3)⁻¹) +
            (((n : ℝ) + 2) ^ 3 * Wpoly b ((n + 2 : ℕ) : ℝ)) := by ring
        rw [hstep1, hstep2, hinv1, hinv2, hR, hW]
        ring
      calc aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) *
            (((n + 1).factorial : ℝ) ^ 3 * (Rpoly b ((n : ℝ) + 1) * (H3 (n + 1) - H3 b) + Wpoly b ((n : ℝ) + 1))) -
          ((n : ℝ) + 1) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 *
            (Rpoly b (n : ℝ) * (H3 (n + 1) - (((n : ℝ) + 1) ^ 3)⁻¹ - H3 b) + Wpoly b (n : ℝ))
          = ((n + 1).factorial : ℝ) ^ 3 *
            (aPoly ((b : ℝ) + 1) ((n : ℝ) + 2) * (Rpoly b ((n : ℝ) + 1) * (H3 (n + 1) - H3 b) + Wpoly b ((n : ℝ) + 1)) -
            ((n : ℝ) + 1) ^ 3 * (Rpoly b (n : ℝ) * (H3 (n + 1) - (((n : ℝ) + 1) ^ 3)⁻¹ - H3 b) + Wpoly b (n : ℝ))) := by ring
        _ = ((n + 1).factorial : ℝ) ^ 3 *
            (((n : ℝ) + 2) ^ 3 * (Rpoly b ((n + 2 : ℕ) : ℝ) * (H3 (n + 1) + (((n : ℝ) + 2) ^ 3)⁻¹ - H3 b) +
              Wpoly b ((n + 2 : ℕ) : ℝ))) := by rw [hcomb]
        _ = ((n : ℝ) + 2) ^ 3 * ((n + 1).factorial : ℝ) ^ 3 *
            (Rpoly b ((n + 2 : ℕ) : ℝ) * (H3 (n + 1) + (((n : ℝ) + 2) ^ 3)⁻¹ - H3 b) +
              Wpoly b ((n + 2 : ℕ) : ℝ)) := by ring

-- Asymptotics: Wpoly b n / Rpoly b n → 0 as n → ∞
private lemma P_nonneg (j n : ℕ) (hjn : j ≤ n) : 0 ≤ P j ((n : ℝ) * ((n : ℝ) + 1)) := by
  simp only [P]
  refine Finset.prod_nonneg fun i hi => ?_
  have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hjn
  have h1 : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin.le
  refine div_nonneg ?_ (by positivity)
  nlinarith

private lemma P_ratio_tendsto (b j : ℕ) (hjb : j < b) :
    Tendsto (fun n : ℕ => P j ((n : ℝ) * ((n : ℝ) + 1)) / P b ((n : ℝ) * ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, 2 * b ≤ n →
      |P j ((n : ℝ) * ((n : ℝ) + 1)) / P b ((n : ℝ) * ((n : ℝ) + 1))| ≤
        (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)) * (1 / ((n : ℝ) * ((n : ℝ) + 1) / 2)) := by
    intro n hn
    have hP_eq : P b ((n : ℝ) * ((n : ℝ) + 1)) =
        P j ((n : ℝ) * ((n : ℝ) + 1)) *
          ∏ i ∈ Finset.Ico j b, ((n : ℝ) * ((n : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1)) / ((i : ℝ) + 1) ^ 2 := by
      simp only [P]
      rw [← Finset.prod_range_mul_prod_Ico _ hjb.le]
    have hPj_pos : 0 < P j ((n : ℝ) * ((n : ℝ) + 1)) := by
      simp only [P]
      refine Finset.prod_pos fun i hi => ?_
      have hin : i < n := by have := Finset.mem_range.mp hi; omega
      have h1 : (i : ℝ) < (n : ℝ) := by exact_mod_cast hin
      exact div_pos (by nlinarith) (by positivity)
    have hprod_ge : ((n : ℝ) * ((n : ℝ) + 1) / 2) / (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)) ≤
        ∏ i ∈ Finset.Ico j b, ((n : ℝ) * ((n : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1)) / ((i : ℝ) + 1) ^ 2 := by
      have hnum : ∀ i ∈ Finset.Ico j b,
          (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) * ((n : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1) := by
        intro i hi
        have hib : i < b := (Finset.mem_Ico.mp hi).2
        have h2i : 2 * (i : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 * i + 2 ≤ n by omega)
        nlinarith
      have h1 : ∏ i ∈ Finset.Ico j b, (((n : ℝ) * ((n : ℝ) + 1) / 2) / ((i : ℝ) + 1) ^ 2) ≤
          ∏ i ∈ Finset.Ico j b, (((n : ℝ) * ((n : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1)) / ((i : ℝ) + 1) ^ 2) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) (fun i hi => ?_)
        exact div_le_div_of_nonneg_right (hnum i hi) (by positivity)
      have hfac_prod : ∏ i ∈ Finset.Ico j b, ((i : ℝ) + 1) ^ 2 =
          ((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2) := by
        have hfp : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((i : ℝ) + 1) ^ 2 = (m.factorial : ℝ) ^ 2 := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
        have hmul := Finset.prod_range_mul_prod_Ico (fun i : ℕ => ((i : ℝ) + 1) ^ 2) hjb.le
        rw [hfp b, hfp j] at hmul
        have hjf : (j.factorial : ℝ) ^ 2 ≠ 0 := by positivity
        exact eq_div_of_mul_eq hjf (by rw [mul_comm]; exact hmul)
      have h2 : ∏ i ∈ Finset.Ico j b, (((n : ℝ) * ((n : ℝ) + 1) / 2) / ((i : ℝ) + 1) ^ 2) =
          ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (b - j) / (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico, hfac_prod]
      have hpow_ge : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (b - j) := by
        have hbase : 1 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          nlinarith
        have hexp : 1 ≤ b - j := by omega
        calc (n : ℝ) * ((n : ℝ) + 1) / 2
            = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 1 := (pow_one _).symm
          _ ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (b - j) := pow_le_pow_right₀ hbase hexp
      exact le_trans (div_le_div_of_nonneg_right hpow_ge (by positivity)) (h2 ▸ h1)
    have hPb_pos : 0 < P b ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [hP_eq]
      exact mul_pos hPj_pos (lt_of_lt_of_le (by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        positivity) hprod_ge)
    rw [abs_of_pos (div_pos hPj_pos hPb_pos), hP_eq, div_mul_eq_div_div, div_self hPj_pos.ne', one_div]
    have hpos_lhs : 0 < ((n : ℝ) * ((n : ℝ) + 1) / 2) / (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      positivity
    calc (∏ i ∈ Finset.Ico j b, ((n : ℝ) * ((n : ℝ) + 1) - (i : ℝ) * ((i : ℝ) + 1)) / ((i : ℝ) + 1) ^ 2)⁻¹
        ≤ (((n : ℝ) * ((n : ℝ) + 1) / 2) / (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)))⁻¹ :=
          inv_anti₀ hpos_lhs hprod_ge
      _ = (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)) * (1 / ((n : ℝ) * ((n : ℝ) + 1) / 2)) := by
          field_simp
  have h0 : Tendsto (fun n : ℕ => (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2)) *
      (1 / ((n : ℝ) * ((n : ℝ) + 1) / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) * ((n : ℝ) + 1) / 2)⁻¹) atTop (𝓝 0) := by
      refine Tendsto.inv_tendsto_atTop ?_
      have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hnat
      refine tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩) h2
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    simpa [one_div] using h1.const_mul (((b.factorial : ℝ) ^ 2) / ((j.factorial : ℝ) ^ 2))
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨2 * b, fun n hn => ?_⟩) h0
  rw [Real.norm_eq_abs]
  exact hbound n hn

private lemma W_div_R_tendsto (b : ℕ) :
    Tendsto (fun n : ℕ => Wpoly b n / Rpoly b n) atTop (𝓝 0) := by
  have hsum_tend : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range b, |betaC b j| / alpha b b *
        (P j ((n : ℝ) * ((n : ℝ) + 1)) / P b ((n : ℝ) * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range b, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j hj => ?_
    simpa using (P_ratio_tendsto b j (Finset.mem_range.mp hj)).const_mul (|betaC b j| / alpha b b)
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨b, fun n hn => ?_⟩) hsum_tend
  rw [Real.norm_eq_abs, abs_div]
  have hab : 0 < alpha b b := alpha_pos b b le_rfl
  have hPb : 0 ≤ P b ((n : ℝ) * ((n : ℝ) + 1)) := P_nonneg b n hn
  have hR_ge : alpha b b * P b ((n : ℝ) * ((n : ℝ) + 1)) ≤ Rpoly b n := by
    simp only [Rpoly]
    refine Finset.single_le_sum (f := fun j => alpha b j * P j ((n : ℝ) * ((n : ℝ) + 1))) (fun j hj => ?_)
      (Finset.mem_range.mpr (Nat.lt_succ_self b))
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_nonneg (alpha_pos b j hjb).le (P_nonneg j n (le_trans hjb hn))
  have hR_pos : 0 < Rpoly b n := by
    have h0 : 0 < alpha b 0 * P 0 ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [P_zero, mul_one]; exact alpha_pos b 0 (Nat.zero_le b)
    have h0_le : alpha b 0 * P 0 ((n : ℝ) * ((n : ℝ) + 1)) ≤ Rpoly b n := by
      simp only [Rpoly]
      refine Finset.single_le_sum (f := fun j => alpha b j * P j ((n : ℝ) * ((n : ℝ) + 1))) (fun j hj => ?_)
        (Finset.mem_range.mpr (Nat.succ_pos b))
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_nonneg (alpha_pos b j hjb).le (P_nonneg j n (le_trans hjb hn))
    linarith
  have hPb_pos : 0 < P b ((n : ℝ) * ((n : ℝ) + 1)) := by
    by_cases hbn : b = n
    · subst hbn
      simp only [P]
      refine Finset.prod_pos fun i hi => ?_
      have hib : (i : ℝ) < (b : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      exact div_pos (by nlinarith) (by positivity)
    · simp only [P]
      refine Finset.prod_pos fun i hi => ?_
      have hin : (i : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) hn
      exact div_pos (by nlinarith) (by positivity)
  rw [abs_of_pos hR_pos]
  calc |Wpoly b n| / Rpoly b n
      ≤ (∑ j ∈ Finset.range b, |betaC b j * P j ((n : ℝ) * ((n : ℝ) + 1))|) /
          (alpha b b * P b ((n : ℝ) * ((n : ℝ) + 1))) := by
        refine div_le_div₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.abs_sum_le_sum_abs _ _) (mul_pos hab hPb_pos) hR_ge
    _ = ∑ j ∈ Finset.range b, |betaC b j| / alpha b b *
          (P j ((n : ℝ) * ((n : ℝ) + 1)) / P b ((n : ℝ) * ((n : ℝ) + 1))) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : j ≤ b := (Finset.mem_range.mp hj).le
        rw [abs_mul, abs_of_nonneg (P_nonneg j n (le_trans hjb hn))]
        ring

private lemma summable_inv_cube : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) := by
    have h1 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    exact h1.congr fun n => one_div _
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  push_cast
  rfl

private lemma main_proof : type_of% @OMA.S_mo_425004.main := by
  intro k hk
  dsimp only
  set b : ℕ := k - 1
  have hK : (k : ℝ) = (b : ℝ) + 1 := by
    dsimp only [b]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  have hsum_z : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹) := summable_inv_cube
  have htail_eq : (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹) =
      (∑' j : ℕ, (((j : ℝ) + 1) ^ 3)⁻¹) - H3 b := by
    have hsplit := Summable.sum_add_tsum_nat_add b hsum_z
    have hshift' : (∑' j : ℕ, ((((j + b : ℕ) : ℝ) + 1) ^ 3)⁻¹) =
        ∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹ := by
      congr 1; funext j; push_cast; rw [hK]; ring
    rw [hshift'] at hsplit
    unfold H3
    linarith
  have htail_pos : 0 < ∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹ := by
    have hsum_t : Summable (fun j : ℕ => (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹) := by
      have h1 := (summable_nat_add_iff b).mpr hsum_z
      refine h1.congr fun j => ?_; push_cast; rw [hK]; ring
    have h0 : 0 < (((k : ℝ) + (0 : ℕ)) ^ 3)⁻¹ := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    exact lt_of_lt_of_le h0 (Summable.le_tsum hsum_t 0 fun j _ => by positivity)
  have hconv_aPoly : Tendsto (fun n : ℕ => (parts (aPoly (k : ℝ)) n).1 / (parts (aPoly (k : ℝ)) n).2)
      atTop (𝓝 (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹)⁻¹) := by
    -- First show q_n / p_n → tail
    have hinv_tend : Tendsto (fun n : ℕ => (parts (aPoly (k : ℝ)) n).2 / (parts (aPoly (k : ℝ)) n).1)
        atTop (𝓝 (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹)) := by
      have hH_tend : Tendsto (fun n : ℕ => H3 n - H3 b) atTop
          (𝓝 (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹)) := by
        rw [htail_eq]
        exact (hsum_z.hasSum.tendsto_sum_nat).sub tendsto_const_nhds
      have hsum_tend : Tendsto (fun n : ℕ => (H3 n - H3 b) + Wpoly b n / Rpoly b n) atTop
          (𝓝 (∑' j : ℕ, (((k : ℝ) + (j : ℝ)) ^ 3)⁻¹)) := by
        simpa using hH_tend.add (W_div_R_tendsto b)
      refine hsum_tend.congr' (Filter.eventually_atTop.mpr ⟨b, fun n hn => ?_⟩)
      dsimp only
      have hform := parts_formula k hk n
      rw [hform.1, hform.2]
      have hfpos : (n.factorial : ℝ) ^ 3 ≠ 0 := by positivity
      have hRpos : Rpoly b n ≠ 0 := by
        have h0 : 0 < alpha b 0 * P 0 ((n : ℝ) * ((n : ℝ) + 1)) := by
          rw [P_zero, mul_one]; exact alpha_pos b 0 (Nat.zero_le b)
        have h0_le : alpha b 0 * P 0 ((n : ℝ) * ((n : ℝ) + 1)) ≤ Rpoly b n := by
          simp only [Rpoly]
          refine Finset.single_le_sum (f := fun j => alpha b j * P j ((n : ℝ) * ((n : ℝ) + 1))) (fun j hj => ?_)
            (Finset.mem_range.mpr (Nat.succ_pos b))
          have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_nonneg (alpha_pos b j hjb).le (P_nonneg j n (le_trans hjb hn))
        linarith
      dsimp only [b] at hfpos hRpos ⊢
      field_simp [hfpos, hRpos]
    have hrec_tend := hinv_tend.inv₀ htail_pos.ne'
    refine hrec_tend.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩)
    rw [inv_div]
  refine ⟨by rw [htail_eq]; rfl, ?_, hconv_aPoly⟩
  have hfun_eq : (fun x : ℝ => x ^ 3 + (x - 1) ^ 3 + 2 * (k : ℝ) * ((k : ℝ) - 1) * (2 * x - 1)) =
      aPoly (k : ℝ) := funext (aPoly_eq_first (k : ℝ))
  rw [hfun_eq]
  exact hconv_aPoly

end OMA.S_mo_425004.Proof

theorem OMA.solution : type_of% @OMA.S_mo_425004.main :=
  OMA.S_mo_425004.Proof.main_proof
