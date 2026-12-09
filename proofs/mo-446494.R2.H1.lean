import OMAReductions.R_mo_446494_R2
import Mathlib

/-!
# Proof of reduction step mo-446494.R2.H1

Given four rational polynomials `α : Fin 4 → Polynomial ℚ` that are integer-valued at all integers,
whose coefficients after scaling by `9` have denominators prime to `3`, and whose cubes sum to
`P * X + Q` with `P, Q : ℤ`, we prove `(3 : ℤ) ∣ P`.
-/

namespace OMA.P_mo_446494_R2_H1

open Polynomial

private lemma rat_mul_den_eq_num (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have hpos : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  calc
    (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := by field_simp [hpos]

private lemma coeff_comp_add_three_X_dvd_nine (f : Polynomial ℤ) (z₀ : ℤ)
    (h0 : (9 : ℤ) ∣ f.eval z₀) (h1 : (9 : ℤ) ∣ f.eval (z₀ + 3)) :
    ∀ k : ℕ, (9 : ℤ) ∣ (f.comp (C z₀ + C 3 * X)).coeff k := by
  let q : Polynomial ℤ := C z₀ + C 3 * X
  let g : Polynomial ℤ := f.comp q
  have hpow_ge2 : ∀ j k : ℕ, 2 ≤ k → (9 : ℤ) ∣ (q ^ j).coeff k := by
    intro j k hk
    have hexp : q ^ j = ∑ m ∈ Finset.range (j + 1),
        C ((j.choose m : ℤ) * z₀ ^ (j - m) * 3 ^ m) * X ^ m := by
      dsimp [q]
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
      calc
        C (3 ^ m) * X ^ m * C (z₀ ^ (j - m)) * C (j.choose m : ℤ)
            = (C (j.choose m : ℤ) * C (z₀ ^ (j - m)) * C (3 ^ m)) * X ^ m := by ring
        _ = C ((j.choose m : ℤ) * z₀ ^ (j - m) * 3 ^ m) * X ^ m := by
          simp only [← C_mul]
    rw [hexp, finsetSum_coeff]
    apply Finset.dvd_sum
    intro m _
    rw [coeff_C_mul_X_pow]
    split_ifs with hm
    · rw [← hm]
      have h3k : (9 : ℤ) ∣ (3 : ℤ) ^ k := by
        have h9 : (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
        rw [h9]
        exact pow_dvd_pow (3 : ℤ) hk
      exact dvd_mul_of_dvd_right h3k _
    · exact dvd_zero _
  have hge2 : ∀ k : ℕ, 2 ≤ k → (9 : ℤ) ∣ g.coeff k := by
    intro k hk
    dsimp [g]
    rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
    apply Finset.dvd_sum
    intro j _
    rw [coeff_C_mul]
    exact dvd_mul_of_dvd_right (hpow_ge2 j k hk) _
  have hq0 : q.eval 0 = z₀ := by simp [q]
  have hq1 : q.eval 1 = z₀ + 3 := by
    simp only [q, eval_add, eval_C, eval_mul, eval_X]
    ring
  have hk0 : (9 : ℤ) ∣ g.coeff 0 := by
    have hev : g.coeff 0 = f.eval z₀ := by
      rw [coeff_zero_eq_eval_zero]
      dsimp [g]
      rw [eval_comp, hq0]
    rwa [hev]
  have hk1 : (9 : ℤ) ∣ g.coeff 1 := by
    have hev1 : g.eval 1 = f.eval (z₀ + 3) := by
      dsimp [g]
      rw [eval_comp, hq1]
    have hdvd_ev : (9 : ℤ) ∣ g.eval 1 := hev1 ▸ h1
    by_cases hdeg : g.natDegree = 0
    · have hzero : g.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero]
      exact dvd_zero _
    · have hsum : g.eval 1 = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i := by
        rw [eval_eq_sum_range]
        simp
      have hsplit : g.eval 1 = g.coeff 0 + g.coeff 1 +
          ∑ i ∈ Finset.range (g.natDegree - 1), g.coeff (2 + i) := by
        rw [hsum]
        have hpos : 1 ≤ g.natDegree := Nat.pos_of_ne_zero hdeg
        have hlen : g.natDegree + 1 = 2 + (g.natDegree - 1) := by omega
        rw [hlen, Finset.sum_range_add]
        simp [Finset.sum_range_succ, add_assoc]
      have htail : (9 : ℤ) ∣ ∑ i ∈ Finset.range (g.natDegree - 1), g.coeff (2 + i) :=
        Finset.dvd_sum fun i _ => hge2 (2 + i) (by omega)
      rw [hsplit] at hdvd_ev
      obtain ⟨t₁, ht₁⟩ := hdvd_ev
      obtain ⟨t₂, ht₂⟩ := hk0
      obtain ⟨t₃, ht₃⟩ := htail
      refine ⟨t₁ - t₂ - t₃, ?_⟩
      linarith
  intro k
  rcases k with _ | _ | k
  · exact hk0
  · exact hk1
  · exact hge2 (k + 2) (by omega)

private lemma coeff_cube_one (g : Polynomial ℤ) :
    (g ^ 3).coeff 1 = 3 * g.coeff 0 ^ 2 * g.coeff 1 := by
  have h1 : ∀ p : Polynomial ℤ, p.coeff 1 = p.derivative.eval 0 := by
    intro p
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [h1 (g ^ 3), derivative_pow, h1 g]
  simp only [eval_mul, eval_pow, eval_C, coeff_zero_eq_eval_zero]
  ring

private lemma dvd9_of_zmod9_eq_zero {m : ℤ} (h : (m : ZMod 9) = 0) : (9 : ℤ) ∣ m :=
  by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m 9).mp h

private lemma zmod3_of_zmod9_eq {m a : ℤ} (h : (m : ZMod 9) = (a : ZMod 9)) :
    (m : ZMod 3) = (a : ZMod 3) := by
  have h9 : (9 : ℤ) ∣ (m - a) := dvd9_of_zmod9_eq_zero (by push_cast; exact sub_eq_zero.mpr h)
  have h3 : (3 : ℤ) ∣ (m - a) := dvd_trans (by norm_num) h9
  obtain ⟨k, hk⟩ := h3
  have hm : m = a + 3 * k := by linarith
  rw [hm]
  push_cast
  have h30 : (3 : ZMod 3) = 0 := by decide
  rw [h30, zero_mul, add_zero]

private lemma zmod3_eq_zero_of_dvd {m : ℤ} (h : (3 : ℤ) ∣ m) : (m : ZMod 3) = 0 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  have h30 : (3 : ZMod 3) = 0 := by decide
  rw [h30, zero_mul]

private lemma dvd3_of_zmod3_eq_zero {m : ℤ} (h : (m : ZMod 3) = 0) : (3 : ℤ) ∣ m :=
  by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h

private lemma exists_inv_zmod9 {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ y : ℤ, ((x * y : ℤ) : ZMod 9) = 1 := by
  set m : ℤ := x % 9
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg x (by norm_num)
  have hm_lt : m < 9 := Int.emod_lt_of_pos x (by norm_num)
  have hm_n3 : m % 3 ≠ 0 := by
    intro h0
    apply hx
    omega
  have hx_eq_m : (x : ZMod 9) = (m : ZMod 9) := by
    have h9 : (9 : ℤ) ∣ (x - m) := ⟨x / 9, by dsimp [m]; omega⟩
    obtain ⟨k, hk⟩ := h9
    have hx' : x = m + 9 * k := by linarith
    rw [hx']
    push_cast
    have h90 : (9 : ZMod 9) = 0 := by decide
    rw [h90, zero_mul, add_zero]
  have hinv_m : ∃ y : ℤ, ((m * y : ℤ) : ZMod 9) = 1 := by
    interval_cases m
    · exact False.elim (hm_n3 (by omega))
    · exact ⟨1, by decide⟩
    · exact ⟨5, by decide⟩
    · exact False.elim (hm_n3 (by omega))
    · exact ⟨7, by decide⟩
    · exact ⟨2, by decide⟩
    · exact False.elim (hm_n3 (by omega))
    · exact ⟨4, by decide⟩
    · exact ⟨8, by decide⟩
  obtain ⟨y, hy⟩ := hinv_m
  refine ⟨y, ?_⟩
  push_cast
  rw [hx_eq_m]
  exact_mod_cast hy

private def cubeWt (x : ZMod 9) : ℤ :=
  if x ^ 3 = 1 then 1 else if x ^ 3 = 8 then -1 else 0

private lemma cubeWt_cube (x : ZMod 9) : (cubeWt x : ZMod 9) = x ^ 3 := by
  fin_cases x <;> decide

private lemma zmod3_of_cubeWt_one (x : ZMod 9) (hx : cubeWt x = 1) :
    (x.val : ZMod 3) = 1 := by
  fin_cases x <;> revert hx <;> decide

private lemma zmod9_four_cubes (a b c d : ZMod 9) (h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 4) :
    (a.val : ZMod 3) = 1 ∧ (b.val : ZMod 3) = 1 ∧
      (c.val : ZMod 3) = 1 ∧ (d.val : ZMod 3) = 1 := by
  have hwt : ((cubeWt a + cubeWt b + cubeWt c + cubeWt d : ℤ) : ZMod 9) = 4 := by
    push_cast
    rw [cubeWt_cube, cubeWt_cube, cubeWt_cube, cubeWt_cube]
    exact h
  have hsub : (9 : ℤ) ∣ (cubeWt a + cubeWt b + cubeWt c + cubeWt d - 4) :=
    dvd9_of_zmod9_eq_zero (by rw [Int.cast_sub, hwt]; norm_num)
  have ha : -1 ≤ cubeWt a ∧ cubeWt a ≤ 1 := by fin_cases a <;> decide
  have hb : -1 ≤ cubeWt b ∧ cubeWt b ≤ 1 := by fin_cases b <;> decide
  have hc : -1 ≤ cubeWt c ∧ cubeWt c ≤ 1 := by fin_cases c <;> decide
  have hd : -1 ≤ cubeWt d ∧ cubeWt d ≤ 1 := by fin_cases d <;> decide
  have heq : cubeWt a = 1 ∧ cubeWt b = 1 ∧ cubeWt c = 1 ∧ cubeWt d = 1 := by
    obtain ⟨m, hm⟩ := hsub
    omega
  exact ⟨zmod3_of_cubeWt_one a heq.1, zmod3_of_cubeWt_one b heq.2.1,
    zmod3_of_cubeWt_one c heq.2.2.1, zmod3_of_cubeWt_one d heq.2.2.2⟩

private lemma poly_zmod3_three_zero : (3 : Polynomial (ZMod 3)) = 0 := by
  change ((3 : ℕ) : Polynomial (ZMod 3)) = 0
  rw [← C_eq_natCast]
  have h3z : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h3z, C_0]

private lemma poly_zmod3_add_cube (u v : Polynomial (ZMod 3)) :
    (u + v) ^ 3 = u ^ 3 + v ^ 3 := by
  calc
    (u + v) ^ 3 = u ^ 3 + v ^ 3 + (3 : Polynomial (ZMod 3)) * (u ^ 2 * v + u * v ^ 2) := by ring
    _ = u ^ 3 + v ^ 3 := by rw [poly_zmod3_three_zero, zero_mul, add_zero]

private lemma poly_zmod3_sum4_cube (f : Fin 4 → Polynomial (ZMod 3)) :
    (∑ i : Fin 4, f i) ^ 3 = ∑ i : Fin 4, f i ^ 3 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rw [poly_zmod3_add_cube, poly_zmod3_add_cube, poly_zmod3_add_cube]

private lemma poly_zmod3_eq_of_cube_eq {u v : Polynomial (ZMod 3)} (h : u ^ 3 = v ^ 3) :
    u = v := by
  have hsub : (u - v) ^ 3 = 0 := by
    calc
      (u - v) ^ 3 = u ^ 3 - v ^ 3 - (3 : Polynomial (ZMod 3)) * (u ^ 2 * v - u * v ^ 2) := by ring
      _ = 0 := by rw [h, poly_zmod3_three_zero, sub_self, zero_mul, sub_zero]
  have hzero : u - v = 0 := by
    rw [pow_three] at hsub
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact h0
    · exact mul_self_eq_zero.mp h0
  exact sub_eq_zero.mp hzero

theorem solution_aux : OMA.R_mo_446494_R2.H1 := by
  intro α P Q hval hden hsum
  by_contra hP_ndvd
  let D : ℕ := ∏ i : Fin 4, ∏ j ∈ Finset.range ((α i).natDegree + 1),
    ((9 : ℚ) * (α i).coeff j).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.pos _
  have hD_ndvd3 : ¬ (3 ∣ D) := by
    intro h3
    rw [Nat.prime_three.prime.dvd_finsetProd_iff] at h3
    obtain ⟨i, _, hi⟩ := h3
    rw [Nat.prime_three.prime.dvd_finsetProd_iff] at hi
    obtain ⟨j, _, hj⟩ := hi
    exact hden i j hj
  have hD_ndvd3_int : ¬ ((3 : ℤ) ∣ (D : ℤ)) := by
    intro h3
    exact hD_ndvd3 (Int.natCast_dvd_natCast.mp h3)
  have hex_num : ∀ (i : Fin 4) (j : ℕ),
      ∃ m : ℤ, (9 * (D : ℚ)) * (α i).coeff j = (m : ℚ) := by
    intro i j
    by_cases hj : j ≤ (α i).natDegree
    · set q : ℚ := 9 * (α i).coeff j
      have hdvd : q.den ∣ D := by
        have h1 : q.den ∣ ∏ j' ∈ Finset.range ((α i).natDegree + 1),
            ((9 : ℚ) * (α i).coeff j').den :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        exact h1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ℤ) * q.num, ?_⟩
      have hD_cast : (D : ℚ) = (k : ℚ) * (q.den : ℚ) := by
        rw [hk]
        push_cast
        ring
      calc
        (9 * (D : ℚ)) * (α i).coeff j = (D : ℚ) * q := by dsimp [q]; ring
        _ = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hD_cast]; ring
        _ = (k : ℚ) * (q.num : ℚ) := by rw [rat_mul_den_eq_num]
        _ = (((k : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring
    · refine ⟨0, ?_⟩
      have hc : (α i).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj)
      simp [hc]
  let c : Fin 4 → ℕ → ℤ := fun i j => (hex_num i j).choose
  have hc_spec : ∀ i j, (9 * (D : ℚ)) * (α i).coeff j = (c i j : ℚ) :=
    fun i j => (hex_num i j).choose_spec
  let β : Fin 4 → Polynomial ℤ := fun i =>
    ∑ j ∈ Finset.range ((α i).natDegree + 1), Polynomial.monomial j (c i j)
  have hβ_map : ∀ i : Fin 4,
      (β i).map (Int.castRingHom ℚ) = Polynomial.C (9 * (D : ℚ)) * α i := by
    intro i
    ext j
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul]
    dsimp [β]
    rw [finsetSum_coeff]
    by_cases hj : j ≤ (α i).natDegree
    · have hsum_j : (∑ x ∈ Finset.range ((α i).natDegree + 1),
          (Polynomial.monomial x (c i x)).coeff j) = c i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj
          simp [coeff_monomial, hxj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      rw [hsum_j]
      exact (hc_spec i j).symm
    · have hc0 : (α i).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj)
      have hsum0 : (∑ x ∈ Finset.range ((α i).natDegree + 1),
          (Polynomial.monomial x (c i x)).coeff j) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxlt : x ≠ j := by
          have := Finset.mem_range.mp hx
          omega
        simp [coeff_monomial, hxlt]
      rw [hsum0, hc0, mul_zero, Int.cast_zero]
  have hβ_sum_rat : (∑ i : Fin 4, β i ^ 3).map (Int.castRingHom ℚ) =
      (Polynomial.C ((729 * (D : ℤ) ^ 3) : ℤ) *
        (Polynomial.C P * X + Polynomial.C Q)).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_pow, hβ_map, mul_pow, ← Polynomial.C_pow]
    rw [← Finset.mul_sum, hsum]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
      Int.coe_castRingHom]
    push_cast
    ring
  have hβ_sum : ∑ i : Fin 4, β i ^ 3 =
      Polynomial.C ((729 * (D : ℤ) ^ 3) : ℤ) * (Polynomial.C P * X + Polynomial.C Q) :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hβ_sum_rat
  have hβ_eval_dvd : ∀ (i : Fin 4) (z : ℤ), (9 : ℤ) ∣ (β i).eval z := by
    intro i z
    obtain ⟨w, hw⟩ := hval i z
    have hev_rat : ((Polynomial.eval z (β i) : ℤ) : ℚ) = ((9 * (D : ℤ) * w : ℤ) : ℚ) := by
      have h1 : ((Polynomial.eval z (β i) : ℤ) : ℚ) =
          ((β i).map (Int.castRingHom ℚ)).eval (z : ℚ) := by
        rw [Polynomial.eval_map]
        simp
      rw [h1, hβ_map i, eval_mul, eval_C, hw]
      push_cast
      ring
    have hev : Polynomial.eval z (β i) = 9 * (D : ℤ) * w := by exact_mod_cast hev_rat
    rw [hev]
    exact ⟨(D : ℤ) * w, by ring⟩
  obtain ⟨invP, hinvP⟩ := exists_inv_zmod9 hP_ndvd
  let z₀ : ℤ := invP * (4 - Q)
  have hz₀_mod9 : ((P * z₀ + Q : ℤ) : ZMod 9) = 4 := by
    have hPinv : ((P * invP : ℤ) : ZMod 9) = 1 := hinvP
    calc
      ((P * z₀ + Q : ℤ) : ZMod 9)
          = ((P * invP : ℤ) : ZMod 9) * (4 - (Q : ZMod 9)) + (Q : ZMod 9) := by
            dsimp [z₀]; push_cast; ring
      _ = 1 * (4 - (Q : ZMod 9)) + (Q : ZMod 9) := by rw [hPinv]
      _ = 4 := by ring
  let q : Polynomial ℤ := C z₀ + C 3 * X
  let B : Fin 4 → Polynomial ℤ := fun i => (β i).comp q
  have hB_dvd9 : ∀ (i : Fin 4) (k : ℕ), (9 : ℤ) ∣ (B i).coeff k :=
    fun i => coeff_comp_add_three_X_dvd_nine (β i) z₀ (hβ_eval_dvd i z₀) (hβ_eval_dvd i (z₀ + 3))
  let γ : Fin 4 → Polynomial ℤ := fun i =>
    ∑ k ∈ Finset.range ((B i).natDegree + 1), Polynomial.monomial k ((B i).coeff k / 9)
  have hγ_mul : ∀ i : Fin 4, Polynomial.C 9 * γ i = B i := by
    intro i
    ext k
    rw [coeff_C_mul]
    dsimp [γ]
    rw [finsetSum_coeff]
    by_cases hk : k ≤ (B i).natDegree
    · have hsum_k : (∑ x ∈ Finset.range ((B i).natDegree + 1),
          (Polynomial.monomial x ((B i).coeff x / 9)).coeff k) = (B i).coeff k / 9 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hxk
          simp [coeff_monomial, hxk]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      rw [hsum_k]
      exact Int.mul_ediv_cancel' (hB_dvd9 i k)
    · have hc0 : (B i).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)
      have hsum0 : (∑ x ∈ Finset.range ((B i).natDegree + 1),
          (Polynomial.monomial x ((B i).coeff x / 9)).coeff k) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxlt : x ≠ k := by
          have := Finset.mem_range.mp hx
          omega
        simp [coeff_monomial, hxlt]
      rw [hsum0, hc0, mul_zero]
  have hγ_sum_mul : Polynomial.C (729 : ℤ) * ∑ i : Fin 4, γ i ^ 3 =
      Polynomial.C (729 : ℤ) *
        (Polynomial.C ((D : ℤ) ^ 3 * (P * z₀ + Q)) + Polynomial.C (3 * (D : ℤ) ^ 3 * P) * X) := by
    have h729 : (Polynomial.C (729 : ℤ)) = (Polynomial.C (9 : ℤ)) ^ 3 := by
      rw [← Polynomial.C_pow]; norm_num
    rw [h729, Finset.mul_sum]
    have hleft : (∑ i : Fin 4, Polynomial.C 9 ^ 3 * γ i ^ 3) = ∑ i : Fin 4, B i ^ 3 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_pow, hγ_mul i]
    rw [hleft]
    dsimp [B]
    have hcomp_sum : (∑ i : Fin 4, (β i).comp q ^ 3) = (∑ i : Fin 4, β i ^ 3).comp q := by
      simp [Polynomial.sum_comp, Polynomial.pow_comp]
    rw [hcomp_sum, hβ_sum]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp, q]
    rw [← Polynomial.C_pow]
    norm_num
    ring
  have h729_ne : (Polynomial.C (729 : ℤ) : Polynomial ℤ) ≠ 0 := by simp
  have hγ_sum : ∑ i : Fin 4, γ i ^ 3 =
      Polynomial.C ((D : ℤ) ^ 3 * (P * z₀ + Q)) + Polynomial.C (3 * (D : ℤ) ^ 3 * P) * X :=
    mul_left_cancel₀ h729_ne hγ_sum_mul
  have hcoeff0_cube : ∀ g : Polynomial ℤ, (g ^ 3).coeff 0 = g.coeff 0 ^ 3 := by
    intro g
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
  have hc0_sum : ∑ i : Fin 4, (((γ i).coeff 0 : ℤ) : ZMod 9) ^ 3 =
      ((D : ℤ) : ZMod 9) ^ 3 * 4 := by
    have h0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) hγ_sum
    rw [finsetSum_coeff] at h0
    have h0' : (∑ i : Fin 4, (γ i).coeff 0 ^ 3) = (D : ℤ) ^ 3 * (P * z₀ + Q) := by
      have hL : (∑ i : Fin 4, (γ i ^ 3).coeff 0) = ∑ i : Fin 4, (γ i).coeff 0 ^ 3 :=
        Finset.sum_congr rfl fun i _ => hcoeff0_cube (γ i)
      have hR : (Polynomial.C ((D : ℤ) ^ 3 * (P * z₀ + Q)) +
          Polynomial.C (3 * (D : ℤ) ^ 3 * P) * X).coeff 0 = (D : ℤ) ^ 3 * (P * z₀ + Q) := by
        rw [coeff_add, coeff_C_zero, coeff_mul_X_zero, add_zero]
      linarith
    calc
      ∑ i : Fin 4, (((γ i).coeff 0 : ℤ) : ZMod 9) ^ 3
          = ((∑ i : Fin 4, (γ i).coeff 0 ^ 3 : ℤ) : ZMod 9) := by push_cast; rfl
      _ = (((D : ℤ) ^ 3 * (P * z₀ + Q) : ℤ) : ZMod 9) := by rw [h0']
      _ = ((D : ℤ) : ZMod 9) ^ 3 * ((P * z₀ + Q : ℤ) : ZMod 9) := by push_cast; rfl
      _ = ((D : ℤ) : ZMod 9) ^ 3 * 4 := by rw [hz₀_mod9]
  obtain ⟨invD, hinvD⟩ := exists_inv_zmod9 hD_ndvd3_int
  have hc0_scaled :
      (((invD : ℤ) : ZMod 9) * ((γ 0).coeff 0 : ZMod 9)) ^ 3 +
      (((invD : ℤ) : ZMod 9) * ((γ 1).coeff 0 : ZMod 9)) ^ 3 +
      (((invD : ℤ) : ZMod 9) * ((γ 2).coeff 0 : ZMod 9)) ^ 3 +
      (((invD : ℤ) : ZMod 9) * ((γ 3).coeff 0 : ZMod 9)) ^ 3 = 4 := by
    have hsum4 : ((γ 0).coeff 0 : ZMod 9) ^ 3 + ((γ 1).coeff 0 : ZMod 9) ^ 3 +
        ((γ 2).coeff 0 : ZMod 9) ^ 3 + ((γ 3).coeff 0 : ZMod 9) ^ 3 =
        ((D : ℤ) : ZMod 9) ^ 3 * 4 := by
      simpa [Fin.sum_univ_four] using hc0_sum
    have hinvD9 : ((D : ℤ) : ZMod 9) * ((invD : ℤ) : ZMod 9) = 1 := by exact_mod_cast hinvD
    calc
      (((invD : ℤ) : ZMod 9) * ((γ 0).coeff 0 : ZMod 9)) ^ 3 +
      (((invD : ℤ) : ZMod 9) * ((γ 1).coeff 0 : ZMod 9)) ^ 3 +
      (((invD : ℤ) : ZMod 9) * ((γ 2).coeff 0 : ZMod 9)) ^ 3 +
      (((invD : ℤ) : ZMod 9) * ((γ 3).coeff 0 : ZMod 9)) ^ 3
          = ((invD : ℤ) : ZMod 9) ^ 3 *
              (((γ 0).coeff 0 : ZMod 9) ^ 3 + ((γ 1).coeff 0 : ZMod 9) ^ 3 +
               ((γ 2).coeff 0 : ZMod 9) ^ 3 + ((γ 3).coeff 0 : ZMod 9) ^ 3) := by ring
      _ = ((invD : ℤ) : ZMod 9) ^ 3 * (((D : ℤ) : ZMod 9) ^ 3 * 4) := by rw [hsum4]
      _ = (((D : ℤ) : ZMod 9) * ((invD : ℤ) : ZMod 9)) ^ 3 * 4 := by ring
      _ = 4 := by rw [hinvD9]; norm_num
  have h4c := zmod9_four_cubes _ _ _ _ hc0_scaled
  have hc0_mod3 : ∀ i : Fin 4, (((γ i).coeff 0 : ℤ) : ZMod 3) = ((D : ℤ) : ZMod 3) := by
    have hinvD3 : ((D : ℤ) : ZMod 3) * ((invD : ℤ) : ZMod 3) = 1 := by
      have h3 := zmod3_of_zmod9_eq (m := (D : ℤ) * invD) (a := 1) hinvD
      simpa using h3
    have hval3 : ∀ m : ℤ, ((m : ZMod 9).val : ZMod 3) = (m : ZMod 3) := by
      intro m
      have hm9 : (((m : ZMod 9).val : ℤ) : ZMod 9) = (m : ZMod 9) := by simp
      exact zmod3_of_zmod9_eq hm9
    intro i
    have hi : (((invD : ℤ) : ZMod 3) * ((γ i).coeff 0 : ZMod 3)) = 1 := by
      have hmi : ((invD * (γ i).coeff 0 : ℤ) : ZMod 3) =
          (((invD * (γ i).coeff 0 : ℤ) : ZMod 9).val : ZMod 3) := (hval3 _).symm
      have hcast : ((invD * (γ i).coeff 0 : ℤ) : ZMod 3) =
          ((invD : ℤ) : ZMod 3) * ((γ i).coeff 0 : ZMod 3) := by push_cast; rfl
      rw [← hcast, hmi]
      fin_cases i
      · simpa using h4c.1
      · simpa using h4c.2.1
      · simpa using h4c.2.2.1
      · simpa using h4c.2.2.2
    calc
      ((γ i).coeff 0 : ZMod 3) =
          (((D : ℤ) : ZMod 3) * ((invD : ℤ) : ZMod 3)) * ((γ i).coeff 0 : ZMod 3) := by
        rw [hinvD3, one_mul]
      _ = ((D : ℤ) : ZMod 3) * (((invD : ℤ) : ZMod 3) * ((γ i).coeff 0 : ZMod 3)) := by ring
      _ = ((D : ℤ) : ZMod 3) := by rw [hi, mul_one]
  let φ : Polynomial ℤ →+* Polynomial (ZMod 3) := Polynomial.mapRingHom (Int.castRingHom (ZMod 3))
  have hφ_sum : (∑ i : Fin 4, φ (γ i)) ^ 3 = (Polynomial.C ((D : ℤ) : ZMod 3)) ^ 3 := by
    rw [poly_zmod3_sum4_cube]
    have h1 : (∑ i : Fin 4, φ (γ i) ^ 3) = φ (∑ i : Fin 4, γ i ^ 3) := by
      simp only [map_sum, map_pow]
    rw [h1, hγ_sum]
    have hPQ3 : (((P * z₀ + Q : ℤ) : ZMod 3)) = 1 := by
      have h43 : ((4 : ℤ) : ZMod 3) = 1 := by decide
      exact (zmod3_of_zmod9_eq (m := P * z₀ + Q) (a := 4) hz₀_mod9).trans h43
    have h3z : (((3 * (D : ℤ) ^ 3 * P : ℤ) : ZMod 3)) = 0 :=
      zmod3_eq_zero_of_dvd ⟨(D : ℤ) ^ 3 * P, by ring⟩
    rw [map_add, φ.map_mul]
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
      Int.coe_castRingHom]
    rw [h3z, Polynomial.C_0, zero_mul, add_zero]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hPQ3, mul_one, Polynomial.C_pow]
  have hlin_sum3 : ∑ i : Fin 4, ((γ i).coeff 1 : ZMod 3) = 0 := by
    have hpoly := poly_zmod3_eq_of_cube_eq hφ_sum
    have hc1 := congrArg (fun f : Polynomial (ZMod 3) => f.coeff 1) hpoly
    simp only [finsetSum_coeff, φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Int.coe_castRingHom, Polynomial.coeff_C] at hc1
    simpa using hc1
  have h1_int : (∑ i : Fin 4, 3 * (γ i).coeff 0 ^ 2 * (γ i).coeff 1) = 3 * (D : ℤ) ^ 3 * P := by
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff 1) hγ_sum
    rw [finsetSum_coeff] at hc
    have hL : (∑ i : Fin 4, (γ i ^ 3).coeff 1) =
        ∑ i : Fin 4, 3 * (γ i).coeff 0 ^ 2 * (γ i).coeff 1 :=
      Finset.sum_congr rfl fun i _ => coeff_cube_one (γ i)
    have hR : (Polynomial.C ((D : ℤ) ^ 3 * (P * z₀ + Q)) +
        Polynomial.C (3 * (D : ℤ) ^ 3 * P) * X).coeff 1 = 3 * (D : ℤ) ^ 3 * P := by
      rw [coeff_add, coeff_C, coeff_C_mul_X]
      simp
    linarith
  have h1_div3 : (∑ i : Fin 4, (γ i).coeff 0 ^ 2 * (γ i).coeff 1) = (D : ℤ) ^ 3 * P := by
    have h3L : (∑ i : Fin 4, 3 * (γ i).coeff 0 ^ 2 * (γ i).coeff 1) =
        3 * ∑ i : Fin 4, (γ i).coeff 0 ^ 2 * (γ i).coeff 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h1_mod3 : ((D : ℤ) : ZMod 3) ^ 3 * (P : ZMod 3) = 0 := by
    have hz : ((∑ i : Fin 4, (γ i).coeff 0 ^ 2 * (γ i).coeff 1 : ℤ) : ZMod 3) =
        (((D : ℤ) ^ 3 * P : ℤ) : ZMod 3) := congrArg Int.cast h1_div3
    push_cast at hz
    have hsum0 : (∑ i : Fin 4, ((γ i).coeff 0 : ZMod 3) ^ 2 * ((γ i).coeff 1 : ZMod 3)) = 0 := by
      calc
        (∑ i : Fin 4, ((γ i).coeff 0 : ZMod 3) ^ 2 * ((γ i).coeff 1 : ZMod 3))
            = ∑ i : Fin 4, ((D : ℤ) : ZMod 3) ^ 2 * ((γ i).coeff 1 : ZMod 3) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hc0_mod3 i]
        _ = ((D : ℤ) : ZMod 3) ^ 2 * ∑ i : Fin 4, ((γ i).coeff 1 : ZMod 3) := by
              rw [← Finset.mul_sum]
        _ = 0 := by rw [hlin_sum3, mul_zero]
    rw [hsum0] at hz
    exact hz.symm
  have hD3_ne : ((D : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    exact hD_ndvd3_int (dvd3_of_zmod3_eq_zero h0)
  have hP3_zero : (P : ZMod 3) = 0 := by
    rcases mul_eq_zero.mp h1_mod3 with hDpow | hP0
    · have hD2 : ((D : ℤ) : ZMod 3) * (((D : ℤ) : ZMod 3) * ((D : ℤ) : ZMod 3)) = 0 := by
        simpa [pow_three, mul_assoc] using hDpow
      rcases mul_eq_zero.mp hD2 with h0 | h2
      · exact False.elim (hD3_ne h0)
      · exact False.elim (hD3_ne (mul_self_eq_zero.mp h2))
    · exact hP0
  exact hP_ndvd (dvd3_of_zmod3_eq_zero hP3_zero)

end OMA.P_mo_446494_R2_H1

theorem OMA.solution : OMA.R_mo_446494_R2.H1 :=
  OMA.P_mo_446494_R2_H1.solution_aux
