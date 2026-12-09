import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H2.R1.H3`:
When `1 ≤ q` and `|a| ≤ q`, the recurrence `x (k + 2) = a * x (k + 1) - q * x k`
with `x 0 = 1` and `x 1 = a` satisfies `|x k| ≤ (k + 1) * q ^ k` for every `k : ℕ`.
-/

private lemma recurrence_eq_sum (a q : ℝ) (x : ℕ → ℝ) (α β : ℂ)
    (hadd : α + β = (a : ℂ)) (hmul : α * β = (q : ℂ))
    (hx0 : x 0 = 1) (hx1 : x 1 = a)
    (hrec : ∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) :
    ∀ k : ℕ, (x k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [hx0]
    | 1 =>
      simp [hx1, Finset.sum_range_succ, ← hadd, add_comm]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hrecC : (x (m + 2) : ℂ) = (a : ℂ) * (x (m + 1) : ℂ) - (q : ℂ) * (x m : ℂ) := by
        exact_mod_cast hrec m
      rw [hrecC, h1, h0, ← hadd, ← hmul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hterm1 :
          ∑ j ∈ Finset.range (m + 2), α * (α ^ j * β ^ (m + 1 - j)) =
            (∑ j ∈ Finset.range (m + 1), α * β * (α ^ j * β ^ (m - j))) + α ^ (m + 2) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        · simp [pow_succ]; ring
      have hterm2 :
          ∑ j ∈ Finset.range (m + 2), β * (α ^ j * β ^ (m + 1 - j)) =
            ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 2 - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 2 - j = (m + 1 - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hterm1, hterm2]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one]
      ring

private lemma bound_from_roots (a q M : ℝ) (x : ℕ → ℝ) (α β : ℂ)
    (hM : 0 ≤ M) (hadd : α + β = (a : ℂ)) (hmul : α * β = (q : ℂ))
    (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M)
    (hx0 : x 0 = 1) (hx1 : x 1 = a)
    (hrec : ∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) (k : ℕ) :
    |x k| ≤ (k + 1) * M ^ k := by
  have hsum := recurrence_eq_sum a q x α β hadd hmul hx0 hx1 hrec k
  have hnorm : |x k| = ‖(x k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hsum]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), M ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc
          ‖α‖ ^ j * ‖β‖ ^ (k - j) ≤ M ^ j * M ^ (k - j) := by
            gcongr
          _ = M ^ (j + (k - j)) := (pow_add M j (k - j)).symm
          _ = M ^ k := by rw [Nat.add_sub_of_le hjk]
    _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp
    _ = (k + 1) * M ^ k := by push_cast; rfl

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H3 := by
  intro a q x hq ha hx0 hx1 hrec k
  have hq0 : 0 ≤ q := by linarith
  by_cases hdisc : a ^ 2 ≤ 4 * q
  · let d : ℝ := Real.sqrt (4 * q - a ^ 2)
    have hd2 : d ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (by linarith)
    let α : ℂ := ⟨a / 2, d / 2⟩
    let β : ℂ := ⟨a / 2, -(d / 2)⟩
    have hadd : α + β = (a : ℂ) := by
      apply Complex.ext
      · simp [α, β]
      · simp [α, β]
    have hmul : α * β = (q : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, α, β]
        nlinarith [hd2]
      · simp only [Complex.mul_im, Complex.ofReal_im, α, β]
        ring
    have hsq_le : Real.sqrt q ≤ q := by
      rw [Real.sqrt_le_left hq0]
      nlinarith
    have hα : ‖α‖ ≤ q := by
      have hn : ‖α‖ = Real.sqrt (Complex.normSq α) := rfl
      have hnsq : Complex.normSq α = q := by
        simp only [Complex.normSq_apply, α]
        nlinarith [hd2]
      rw [hn, hnsq]
      exact hsq_le
    have hβ : ‖β‖ ≤ q := by
      have hn : ‖β‖ = Real.sqrt (Complex.normSq β) := rfl
      have hnsq : Complex.normSq β = q := by
        simp only [Complex.normSq_apply, β]
        nlinarith [hd2]
      rw [hn, hnsq]
      exact hsq_le
    exact bound_from_roots a q q x α β hq0 hadd hmul hα hβ hx0 hx1 hrec k
  · push Not at hdisc
    let d : ℝ := Real.sqrt (a ^ 2 - 4 * q)
    have hd2 : d ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
    have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
    have hd_le : d ≤ |a| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    let α : ℂ := (((a + d) / 2 : ℝ) : ℂ)
    let β : ℂ := (((a - d) / 2 : ℝ) : ℂ)
    have hadd : α + β = (a : ℂ) := by
      simp only [α, β]
      norm_cast
      ring
    have hmul : α * β = (q : ℂ) := by
      simp only [α, β]
      norm_cast
      nlinarith [hd2]
    have hα : ‖α‖ ≤ q := by
      simp only [α, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |a + d| ≤ |a| + d := by
        simpa [abs_of_nonneg hd_nonneg] using abs_add_le a d
      linarith
    have hβ : ‖β‖ ≤ q := by
      simp only [β, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |a - d| ≤ |a| + d := by
        simpa [abs_of_nonneg hd_nonneg] using abs_sub a d
      linarith
    exact bound_from_roots a q q x α β hq0 hadd hmul hα hβ hx0 hx1 hrec k
