import OMAStatements.S_arxiv_1903_08779

open Complex ModularForm Function Real
open UpperHalfPlane (upperHalfPlaneSet)

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08779.main := by
  intro τ hτ
  have hmem : τ ∈ upperHalfPlaneSet := hτ
  have heta_ne : ModularForm.eta τ ≠ 0 := eta_ne_zero hmem
  have hnorm_pos : 0 < ‖ModularForm.eta τ‖ := norm_pos_iff.mpr heta_ne
  have hq_lt : ‖Periodic.qParam 1 τ‖ < 1 := Periodic.norm_qParam_lt_one (by norm_num) hτ
  have hmult : Multipliable (fun n : ℕ => (1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)) :=
    multipliable_one_sub_pow hq_lt
  have hnorm_eta :
      ‖ModularForm.eta τ‖ =
        Real.exp (-2 * Real.pi * τ.im / 24) *
          ∏' n : ℕ, ‖(1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)‖ := by
    rw [ModularForm.eta, norm_mul, Periodic.norm_qParam, hmult.norm_tprod]
  set r : ℝ := Real.exp (-2 * Real.pi * τ.im)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq_norm : ‖Periodic.qParam 1 τ‖ = r := by
    simp [r, Periodic.norm_qParam]
  have hsum : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).comp_injective (fun _ _ h => Nat.succ.inj h)
  have htsum_eq : (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
    have h1 : (fun n : ℕ => r ^ (n + 1)) = (fun n : ℕ => r * r ^ n) := by
      ext n; rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
    ring
  have htsum_le : (∑' n : ℕ, r ^ (n + 1)) ≤ 1 / (2 * Real.pi * τ.im) := by
    rw [htsum_eq]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
    have hexp : 2 * Real.pi * τ.im + 1 ≤ Real.exp (2 * Real.pi * τ.im) :=
      Real.add_one_le_exp (2 * Real.pi * τ.im)
    have hr_inv : r = (Real.exp (2 * Real.pi * τ.im))⁻¹ := by
      simp [r, Real.exp_neg]
    have hpiy : 0 < 2 * Real.pi * τ.im := by positivity
    rw [div_le_div_iff₀ h1mr hpiy, one_mul]
    rw [hr_inv]
    have hexp_pos : 0 < Real.exp (2 * Real.pi * τ.im) := Real.exp_pos _
    have hexp_ne : Real.exp (2 * Real.pi * τ.im) ≠ 0 := hexp_pos.ne'
    calc
      (Real.exp (2 * Real.pi * τ.im))⁻¹ * (2 * Real.pi * τ.im)
          ≤ (Real.exp (2 * Real.pi * τ.im))⁻¹ * (Real.exp (2 * Real.pi * τ.im) - 1) := by
        gcongr; linarith
      _ = 1 - (Real.exp (2 * Real.pi * τ.im))⁻¹ := by
        field_simp
  have hprod_le :
      (∏' n : ℕ, ‖(1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)‖) ≤
        Real.exp (1 / (2 * Real.pi * τ.im)) := by
    apply le_of_tendsto hmult.norm.hasProd
    filter_upwards with s
    have hterm : ∀ n ∈ s, ‖(1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)‖ ≤ Real.exp (r ^ (n + 1)) := by
      intro n _
      calc
        ‖(1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖Periodic.qParam 1 τ ^ (n + 1)‖ := norm_sub_le _ _
        _ = 1 + r ^ (n + 1) := by rw [norm_one, norm_pow, hq_norm]
        _ ≤ Real.exp (r ^ (n + 1)) := by
          simpa [add_comm] using Real.add_one_le_exp (r ^ (n + 1))
    calc
      ∏ n ∈ s, ‖(1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)‖
          ≤ ∏ n ∈ s, Real.exp (r ^ (n + 1)) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) hterm
      _ = Real.exp (∑ n ∈ s, r ^ (n + 1)) := (Real.exp_sum s (fun n => r ^ (n + 1))).symm
      _ ≤ Real.exp (∑' n : ℕ, r ^ (n + 1)) :=
        Real.exp_le_exp.mpr (hsum.sum_le_tsum s (fun n _ => pow_nonneg hr_pos.le _))
      _ ≤ Real.exp (1 / (2 * Real.pi * τ.im)) := Real.exp_le_exp.mpr htsum_le
  have heta_le :
      ‖ModularForm.eta τ‖ ≤ Real.exp (-Real.pi * τ.im / 12 + 1 / (2 * Real.pi * τ.im)) := by
    rw [hnorm_eta]
    calc
      Real.exp (-2 * Real.pi * τ.im / 24) * ∏' n : ℕ, ‖(1 : ℂ) - Periodic.qParam 1 τ ^ (n + 1)‖
          ≤ Real.exp (-2 * Real.pi * τ.im / 24) * Real.exp (1 / (2 * Real.pi * τ.im)) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-2 * Real.pi * τ.im / 24 + 1 / (2 * Real.pi * τ.im)) := (Real.exp_add _ _).symm
      _ = Real.exp (-Real.pi * τ.im / 12 + 1 / (2 * Real.pi * τ.im)) := by ring_nf
  have hlog_eta : Real.log ‖ModularForm.eta τ‖ ≤ -Real.pi * τ.im / 12 + 1 / (2 * Real.pi * τ.im) := by
    calc
      Real.log ‖ModularForm.eta τ‖
          ≤ Real.log (Real.exp (-Real.pi * τ.im / 12 + 1 / (2 * Real.pi * τ.im))) :=
        Real.log_le_log hnorm_pos heta_le
      _ = -Real.pi * τ.im / 12 + 1 / (2 * Real.pi * τ.im) := Real.log_exp _
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have hpiy_pos : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  have h6 : 3 / (Real.pi * τ.im) ≤ 6 / (Real.pi * τ.im) := by gcongr; norm_num
  have h3 : 6 * (1 / (2 * Real.pi * τ.im)) = 3 / (Real.pi * τ.im) := by ring
  linarith
