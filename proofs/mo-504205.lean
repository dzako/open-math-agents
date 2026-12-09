import OMAStatements.S_mo_504205

namespace OMA.P_mo_504205

private lemma alt_sum_pos : ∀ (N : ℕ), 0 < N → ∀ (a : ℕ → ℝ),
    (∀ i < N, 0 < a i) →
    (∀ i, i + 1 < N → a (i + 1) < a i) →
    0 < ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * a i
  | 0, hN, _, _, _ => False.elim (Nat.lt_irrefl 0 hN)
  | 1, _, a, hpos, _ => by
    simpa using hpos 0 (by omega)
  | 2, _, a, _, hdec => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h01 := hdec 0 (by omega)
    norm_num
    linarith
  | k + 3, _, a, hpos, hdec => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hpair : (-1 : ℝ) ^ 0 * a 0 + (-1 : ℝ) ^ (0 + 1) * a (0 + 1) > 0 := by
      have h01 := hdec 0 (by omega)
      norm_num
      linarith
    have htail := alt_sum_pos (k + 1) (by omega) (fun i => a (i + 2))
      (fun i hi => hpos (i + 2) (by omega))
      (fun i hi => hdec (i + 2) (by omega))
    have hpow : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1 + 1) * a (i + 1 + 1) = (-1 : ℝ) ^ i * a (i + 2) := by
      intro i
      ring
    simp_rw [hpow]
    linarith

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul]
  norm_num
  rw [h]

private lemma prod_erase_mul {n : ℕ} {x : ℝ} (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
    (x - k) * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j) =
      ∏ j ∈ Finset.range (n + 1), (x - j) :=
  Finset.mul_prod_erase (Finset.range (n + 1)) (fun j : ℕ => x - j) hk

private lemma sum_alt_nonzero (n : ℕ) (x : ℝ) (hx : ∀ k ∈ Finset.range (n + 1), x ≠ k) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k)) ≠ 0 := by
  by_cases hlt0 : x < 0
  · have hpos : ∀ k < n + 1, 0 < ((k : ℝ) - x)⁻¹ := fun k _ => by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact inv_pos.mpr (by linarith)
    have hdec : ∀ k, k + 1 < n + 1 → ((↑(k + 1) : ℝ) - x)⁻¹ < ((k : ℝ) - x)⁻¹ := by
      intro k _
      have h1 : 0 < (k : ℝ) - x := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have h2 : (k : ℝ) - x < (↑(k + 1) : ℝ) - x := by
        push_cast
        linarith
      exact (inv_lt_inv₀ (lt_trans h1 h2) h1).mpr h2
    have hsum := alt_sum_pos (n + 1) (Nat.succ_pos n) (fun k => ((k : ℝ) - x)⁻¹) hpos hdec
    have heq : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k)) =
        - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((k : ℝ) - x)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_eq_mul_inv, ← mul_neg, ← inv_neg]
      congr 2
      ring
    rw [heq]
    exact neg_ne_zero.mpr hsum.ne'
  · push Not at hlt0
    by_cases hgt : (n : ℝ) < x
    · have hpos : ∀ j < n + 1, 0 < (x - ((n - j : ℕ) : ℝ))⁻¹ := fun j hj => by
        have hle : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
        exact inv_pos.mpr (by linarith)
      have hdec : ∀ j, j + 1 < n + 1 →
          (x - ((n - (j + 1) : ℕ) : ℝ))⁻¹ < (x - ((n - j : ℕ) : ℝ))⁻¹ := by
        intro j hj
        have h1 : 0 < x - ((n - j : ℕ) : ℝ) := by
          have hle : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
          linarith
        have h2 : x - ((n - j : ℕ) : ℝ) < x - ((n - (j + 1) : ℕ) : ℝ) := by
          have hsub : n - (j + 1) < n - j := by omega
          have hsubr : ((n - (j + 1) : ℕ) : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast hsub
          linarith
        exact (inv_lt_inv₀ (lt_trans h1 h2) h1).mpr h2
      have hsum := alt_sum_pos (n + 1) (Nat.succ_pos n)
        (fun j => (x - ((n - j : ℕ) : ℝ))⁻¹) hpos hdec
      have hrefl : (-1 : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k)) =
          ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (x - ((n - j : ℕ) : ℝ))⁻¹ := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k => (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k / (x - k))) (n + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : n + 1 - 1 - j = n - j := by omega
        rw [hsub, div_eq_mul_inv, ← mul_assoc, ← pow_add]
        have hpar : (n + (n - j)) % 2 = j % 2 := by omega
        have hpow : (-1 : ℝ) ^ (n + (n - j)) = (-1 : ℝ) ^ j :=
          neg_one_pow_eq_of_mod_two hpar
        rw [hpow]
      intro h0
      rw [h0, mul_zero] at hrefl
      linarith
    · push Not at hgt
      let m : ℕ := Nat.floor x
      have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hlt0
      have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      have hm_le_n : m ≤ n := by
        by_contra hmn
        have hnm : n + 1 ≤ m := by omega
        have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
        linarith
      have hxm_ne : x ≠ m := hx m (Finset.mem_range.mpr (by omega))
      have hm_lt_x : (m : ℝ) < x := lt_of_le_of_ne hm_le_x (Ne.symm hxm_ne)
      have hmn_lt : m < n := by
        by_contra hmn
        have hmeq : m = n := by omega
        subst hmeq
        exact hx m (Finset.mem_range.mpr (Nat.lt_succ_self m)) (le_antisymm hgt hm_le_x)
      have hsplit : n + 1 = (m + 1) + (n - m) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hL_pos : 0 < (-1 : ℝ) ^ m *
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (x - k) := by
        have hpos : ∀ j < m + 1, 0 < (x - ((m - j : ℕ) : ℝ))⁻¹ := fun j hj => by
          have hle : ((m - j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
          exact inv_pos.mpr (by linarith)
        have hdec : ∀ j, j + 1 < m + 1 →
            (x - ((m - (j + 1) : ℕ) : ℝ))⁻¹ < (x - ((m - j : ℕ) : ℝ))⁻¹ := by
          intro j hj
          have h1 : 0 < x - ((m - j : ℕ) : ℝ) := by
            have hle : ((m - j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
            linarith
          have h2 : x - ((m - j : ℕ) : ℝ) < x - ((m - (j + 1) : ℕ) : ℝ) := by
            have hsub : m - (j + 1) < m - j := by omega
            have hsubr : ((m - (j + 1) : ℕ) : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast hsub
            linarith
          exact (inv_lt_inv₀ (lt_trans h1 h2) h1).mpr h2
        have hsum := alt_sum_pos (m + 1) (Nat.succ_pos m)
          (fun j => (x - ((m - j : ℕ) : ℝ))⁻¹) hpos hdec
        have hrefl : (-1 : ℝ) ^ m * (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (x - k)) =
            ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (x - ((m - j : ℕ) : ℝ))⁻¹ := by
          rw [Finset.mul_sum,
            ← Finset.sum_range_reflect (fun k => (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k / (x - k))) (m + 1)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - 1 - j = m - j := by omega
          rw [hsub, div_eq_mul_inv, ← mul_assoc, ← pow_add]
          have hpar : (m + (m - j)) % 2 = j % 2 := by omega
          have hpow : (-1 : ℝ) ^ (m + (m - j)) = (-1 : ℝ) ^ j :=
            neg_one_pow_eq_of_mod_two hpar
          rw [hpow]
        linarith
      have hU_pos : 0 < (-1 : ℝ) ^ m *
          ∑ r ∈ Finset.range (n - m), (-1 : ℝ) ^ (m + 1 + r) / (x - ↑(m + 1 + r)) := by
        have hpos : ∀ r < n - m, 0 < ((↑(m + 1 + r) : ℝ) - x)⁻¹ := fun r _ => by
          have h1 : (m : ℝ) + 1 ≤ ↑(m + 1 + r) := by exact_mod_cast Nat.le_add_right (m + 1) r
          exact inv_pos.mpr (by linarith)
        have hdec : ∀ r, r + 1 < n - m →
            ((↑(m + 1 + (r + 1)) : ℝ) - x)⁻¹ < ((↑(m + 1 + r) : ℝ) - x)⁻¹ := by
          intro r _
          have h1 : 0 < (↑(m + 1 + r) : ℝ) - x := by
            have h1' : (m : ℝ) + 1 ≤ ↑(m + 1 + r) := by exact_mod_cast Nat.le_add_right (m + 1) r
            linarith
          have h2 : (↑(m + 1 + r) : ℝ) - x < (↑(m + 1 + (r + 1)) : ℝ) - x := by
            push_cast
            linarith
          exact (inv_lt_inv₀ (lt_trans h1 h2) h1).mpr h2
        have hsum := alt_sum_pos (n - m) (Nat.sub_pos_of_lt hmn_lt)
          (fun r => ((↑(m + 1 + r) : ℝ) - x)⁻¹) hpos hdec
        have heq : (-1 : ℝ) ^ m *
            ∑ r ∈ Finset.range (n - m), (-1 : ℝ) ^ (m + 1 + r) / (x - ↑(m + 1 + r)) =
            ∑ r ∈ Finset.range (n - m), (-1 : ℝ) ^ r * ((↑(m + 1 + r) : ℝ) - x)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]
          have hpar : (m + (m + 1 + r)) % 2 = (r + 1) % 2 := by omega
          have hpow : (-1 : ℝ) ^ (m + (m + 1 + r)) = (-1 : ℝ) ^ (r + 1) :=
            neg_one_pow_eq_of_mod_two hpar
          rw [hpow, pow_succ, mul_assoc]
          congr 1
          rw [neg_one_mul, ← inv_neg]
          congr 1
          ring
        linarith
      intro h0
      have hmul : (-1 : ℝ) ^ m * ((∑ x_1 ∈ Finset.range (m + 1), (-1 : ℝ) ^ x_1 / (x - ↑x_1)) +
          ∑ x_1 ∈ Finset.range (n - m), (-1 : ℝ) ^ (m + 1 + x_1) / (x - ↑(m + 1 + x_1))) = 0 := by
        rw [h0, mul_zero]
      rw [mul_add] at hmul
      linarith

end OMA.P_mo_504205

theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  by_cases hmem : ∃ k ∈ Finset.range (n + 1), x = (k : ℝ)
  · rcases hmem with ⟨k₀, hk₀, rfl⟩
    rw [OMA.S_mo_504205.P, Finset.sum_eq_single k₀]
    · refine mul_ne_zero (pow_ne_zero k₀ (by norm_num)) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hne : k₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact sub_ne_zero.mpr (by exact_mod_cast hne)
    · intro k hk hne
      have hk₀_in : k₀ ∈ (Finset.range (n + 1)).erase k :=
        Finset.mem_erase.mpr ⟨hne.symm, hk₀⟩
      have hprod : (∏ j ∈ (Finset.range (n + 1)).erase k, ((k₀ : ℝ) - j)) = 0 :=
        Finset.prod_eq_zero hk₀_in (sub_self _)
      rw [hprod, mul_zero]
    · intro hk₀_not
      exact False.elim (hk₀_not hk₀)
  · push Not at hmem
    let Q : ℝ := ∏ j ∈ Finset.range (n + 1), (x - j)
    have hQ : Q ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (hmem j hj)
    have hP : OMA.S_mo_504205.P n x =
        Q * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) := by
      rw [OMA.S_mo_504205.P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : x - k ≠ 0 := sub_ne_zero.mpr (hmem k hk)
      have hmul := OMA.P_mo_504205.prod_erase_mul k hk (x := x)
      have hprod : ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j) = Q / (x - k) := by
        rw [eq_div_iff hne, mul_comm]
        exact hmul
      rw [hprod]
      ring
    rw [hP]
    exact mul_ne_zero hQ (OMA.P_mo_504205.sum_alt_nonzero n x hmem)
