import OMAStatements.S_mo_149604

open scoped Interval
open Finset

namespace OMA.P_mo_149604

private noncomputable def G (k : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)

private lemma hasDerivAt_poly (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ)) x := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun t : ℝ => t ^ j / (j.factorial : ℝ))
        (if j = 0 then 0 else x ^ (j - 1) / ((j - 1).factorial : ℝ)) x := by
    intro j _
    cases j with
    | zero =>
      simpa using hasDerivAt_const x (1 : ℝ)
    | succ i =>
      have hd := (hasDerivAt_pow (i + 1) x).div_const ((i + 1).factorial : ℝ)
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_G (k : ℕ) (x : ℝ) :
    HasDerivAt (G (k + 1)) (Real.exp (-x) * x ^ k / (k.factorial : ℝ)) x := by
  unfold G
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  have h2 := h1.mul (hasDerivAt_poly k x)
  have h3 := (hasDerivAt_const x (1 : ℝ)).sub h2
  refine h3.congr_deriv ?_
  rw [Finset.sum_range_succ]
  ring

private lemma G_zero (k : ℕ) : G (k + 1) 0 = 0 := by
  unfold G
  rw [neg_zero, Real.exp_zero, one_mul, Finset.sum_range_succ']
  simp

private lemma P_eq_G (k : ℕ) (t : ℝ) : OMA.S_mo_149604.P k t = G k t := by
  cases k with
  | zero =>
    simp [OMA.S_mo_149604.P, G]
  | succ k =>
    have hint : ∫ x in 0..t, Real.exp (-x) * x ^ k / (k.factorial : ℝ) = G (k + 1) t - G (k + 1) 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x _
        exact hasDerivAt_G k x
      · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ)).intervalIntegrable 0 t
    rw [G_zero, sub_zero] at hint
    rw [OMA.S_mo_149604.P, Real.Gamma_nat_eq_factorial]
    rw [← hint, intervalIntegral.integral_div]

private lemma S_eq (n : ℕ) (a t : ℝ) :
    OMA.S_mo_149604.S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k * G k t := by
  unfold OMA.S_mo_149604.S
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P_eq_G]

private lemma G_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G k t := by
  rw [← P_eq_G]
  cases k with
  | zero => simp [OMA.S_mo_149604.P]
  | succ k =>
    rw [OMA.S_mo_149604.P]
    apply div_nonneg
    · apply intervalIntegral.integral_nonneg ht
      intro x hx
      exact mul_nonneg (Real.exp_pos (-x)).le (pow_nonneg hx.1 k)
    · exact (Real.Gamma_pos_of_pos (by positivity)).le

private lemma G_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : G k t ≤ 1 := by
  unfold G
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg ht j) (Nat.cast_nonneg _)
  linarith [mul_nonneg (Real.exp_pos (-t)).le hsum]

private lemma lower_bound_G {k m : ℕ} (hkm : k ≤ m) {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ G k t := by
  unfold G
  have hsum : ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      (1 / r ^ m) * ∑ j ∈ Finset.range k, (r * t) ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm : j ≤ m := (Finset.mem_range.mp hj).le.trans hkm
    have hrj : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr0.le hr1 hjm
    rw [mul_pow]
    calc
      t ^ j / (j.factorial : ℝ)
          = (r ^ j * t ^ j) / (r ^ j * (j.factorial : ℝ)) := by
            have hrj0 : r ^ j ≠ 0 := (pow_pos hr0 j).ne'
            field_simp
      _ ≤ (r ^ j * t ^ j) / (r ^ m * (j.factorial : ℝ)) := by
        apply div_le_div_of_nonneg_left
        · exact mul_nonneg (pow_nonneg hr0.le j) (pow_nonneg ht j)
        · exact mul_pos (pow_pos hr0 m) (Nat.cast_pos.mpr (Nat.factorial_pos j))
        · exact mul_le_mul_of_nonneg_right hrj (Nat.cast_nonneg _)
      _ = 1 / r ^ m * (r ^ j * t ^ j / (j.factorial : ℝ)) := by ring
  have hexp : ∑ j ∈ Finset.range k, (r * t) ^ j / (j.factorial : ℝ) ≤ Real.exp (r * t) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg hr0.le ht) k
  have h1 : Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (-t) * ((1 / r ^ m) * Real.exp (r * t)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos (-t)).le
    exact hsum.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have h2 : Real.exp (-t) * ((1 / r ^ m) * Real.exp (r * t)) = Real.exp (t * (r - 1)) / r ^ m := by
    have : Real.exp (-t) * Real.exp (r * t) = Real.exp (t * (r - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← this]
    ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b62fa1759b562513d5cfb063300b20a8496a2be5/proofs/mo-465964.lean#L1162-L1165 (via LTS Wiki)
private lemma hasSum_exp_real (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  have h := NormedSpace.expSeries_div_hasSum_exp t
  rwa [← Real.exp_eq_exp_ℝ] at h

private lemma upper_bound_G {k m : ℕ} (hmk : m + 1 ≤ k) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    G k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have hs0 : 0 < s := by linarith
  have hHas1 : HasSum (fun j : ℕ => t ^ (j + k) / ((j + k).factorial : ℝ))
      (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) :=
    (hasSum_nat_add_iff' k).mpr (hasSum_exp_real t)
  have hHas2 : HasSum (fun j : ℕ => s ^ (m + 1) * (t ^ (j + k) / ((j + k).factorial : ℝ)))
      (s ^ (m + 1) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ))) :=
    hHas1.mul_left (s ^ (m + 1))
  have hHas3 : HasSum (fun j : ℕ => (s * t) ^ (j + k) / ((j + k).factorial : ℝ))
      (Real.exp (s * t) - ∑ j ∈ Finset.range k, (s * t) ^ j / (j.factorial : ℝ)) :=
    (hasSum_nat_add_iff' k).mpr (hasSum_exp_real (s * t))
  have hle_sum : s ^ (m + 1) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) ≤
      Real.exp (s * t) - ∑ j ∈ Finset.range k, (s * t) ^ j / (j.factorial : ℝ) := by
    refine hasSum_le ?_ hHas2 hHas3
    intro j
    have hsm : s ^ (m + 1) ≤ s ^ (j + k) := pow_le_pow_right₀ hs (by omega)
    rw [mul_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hsm (pow_nonneg ht (j + k))
    · exact Nat.cast_nonneg _
  have hst_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, (s * t) ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (mul_nonneg hs0.le ht) j) (Nat.cast_nonneg _)
  have hle_exp : s ^ (m + 1) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) ≤
      Real.exp (s * t) := by linarith
  have hle_div : Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (s * t) / s ^ (m + 1) := by
    rw [le_div_iff₀ (pow_pos hs0 (m + 1))]
    linarith
  have hG_eq : G k t = Real.exp (-t) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
    unfold G
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hG_eq]
  calc
    Real.exp (-t) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ))
        ≤ Real.exp (-t) * (Real.exp (s * t) / s ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hle_div (Real.exp_pos (-t)).le
    _ = Real.exp (t * (s - 1)) / s ^ (m + 1) := by
      have : Real.exp (-t) * Real.exp (s * t) = Real.exp (t * (s - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← mul_div_assoc, this]

end OMA.P_mo_149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a t _
    exact OMA.P_mo_149604.S_eq n a t
  · rw [OMA.P_mo_149604.S_eq, OMA.P_mo_149604.S_eq]
    simp only [OMA.S_mo_149604.binomCut, OMA.P_mo_149604.G]
    have hfil : (Finset.range (2 + 1)).filter (fun k => k ≤ 1) = {0, 1} := by decide
    rw [hfil]
    norm_num [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.factorial_succ, Real.exp_neg]
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    constructor
    · have hinv : 1 < 4 * (Real.exp 1)⁻¹ := by
        calc
          1 = Real.exp 1 * (Real.exp 1)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
          _ < 4 * (Real.exp 1)⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hpos)
      linarith
    · have hinv : 220 * (Real.exp 1)⁻¹ < 100 := by
        calc
          220 * (Real.exp 1)⁻¹ < (100 * Real.exp 1) * (Real.exp 1)⁻¹ :=
            mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hpos)
          _ = 100 := by field_simp [hpos.ne']
      linarith
  · intro n m a t r s ha ht hr0 hr1 hs1
    rw [OMA.P_mo_149604.S_eq]
    let f : ℕ → ℝ := fun k => (n.choose k : ℝ) * a ^ k
    have hf : ∀ k, 0 ≤ f k := fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha k)
    have hsplit : ∑ k ∈ Finset.range (n + 1), f k * OMA.P_mo_149604.G k t =
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), f k * OMA.P_mo_149604.G k t) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k * OMA.P_mo_149604.G k t) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)]
    have hbinom : (1 + a) ^ n - OMA.S_mo_149604.binomCut n m a =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k := by
      have hpow : (1 + a) ^ n = ∑ k ∈ Finset.range (n + 1), f k := by
        rw [add_comm 1 a, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [f, one_pow, mul_comm]
      rw [hpow, OMA.S_mo_149604.binomCut]
      have hs := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m) f
      linarith
    constructor
    · rw [hsplit]
      have htail : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k * OMA.P_mo_149604.G k t :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (OMA.P_mo_149604.G_nonneg k ht.le)
      have hhead : (1 - Real.exp (t * (r - 1)) / r ^ m) * OMA.S_mo_149604.binomCut n m a ≤
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), f k * OMA.P_mo_149604.G k t := by
        rw [OMA.S_mo_149604.binomCut, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : k ≤ m := (Finset.mem_filter.mp hk).2
        rw [mul_comm (1 - Real.exp (t * (r - 1)) / r ^ m) (f k)]
        exact mul_le_mul_of_nonneg_left (OMA.P_mo_149604.lower_bound_G hkm ht.le hr0 hr1) (hf k)
      linarith
    · rw [hsplit, hbinom]
      have hhead : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), f k * OMA.P_mo_149604.G k t ≤
          OMA.S_mo_149604.binomCut n m a := by
        rw [OMA.S_mo_149604.binomCut]
        refine Finset.sum_le_sum fun k _ => ?_
        calc
          f k * OMA.P_mo_149604.G k t ≤ f k * 1 :=
            mul_le_mul_of_nonneg_left (OMA.P_mo_149604.G_le_one k ht.le) (hf k)
          _ = f k := mul_one _
      have htail : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k * OMA.P_mo_149604.G k t ≤
          Real.exp (t * (s - 1)) / s ^ (m + 1) *
            ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hmk : m + 1 ≤ k := by
          have := (Finset.mem_filter.mp hk).2
          omega
        rw [mul_comm (Real.exp (t * (s - 1)) / s ^ (m + 1)) (f k)]
        exact mul_le_mul_of_nonneg_left (OMA.P_mo_149604.upper_bound_G hmk ht.le hs1) (hf k)
      linarith
