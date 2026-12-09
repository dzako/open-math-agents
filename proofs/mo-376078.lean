import OMAStatements.S_mo_376078
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-376078`: Scale collapse counterexample and two-sided Hölder bound

1. **Collapse counterexample:** Given `0 < η < 1` and `0 < ε < 1`, choose `α = ⌈2 / η⌉₊`,
   `d = η ^ (2 * α)`, `v = 0`, and `f k = if k = α then d * (1 - η ^ 3) / (1 + η ^ 2) ^ α else 0`.
   Then `f` is eventually `0` (hence tends to `0`), the scale interval uniquely selects `k = α`
   where `|f α| / d = (1 - η ^ 3) / (1 + η ^ 2) ^ α`, the choice `2 / η ≤ α` ensures
   `4 + 2 * α * (1 - η) ≤ 2 * α` so `|0 - f α| ≤ d ≤ η ^ (4 + 2 * α * (1 - η))`, and
   `|v| / d = 0 < (1 - ε) * d ^ ε`.
2. **Two-sided Hölder bound:** Linearity of `T` and the triangle inequality give
   `|‖T (x - y)‖ - d| ≤ (3 * η ^ 4 + η ^ 6) * η ^ (2 * α) ≤ (3 * η ^ 2 + η ^ 4) * d ≤ η * d`,
   hence `(1 - η) / (1 + η ^ 2) ^ α ≤ ‖x - y‖ / d ≤ (1 + η) * (1 + η ^ 2) ^ α`. Using
   `d ≤ 1 / 2` and `d ≤ η ^ (2 * α)` with `Real.log_two_gt_d9` and `Real.log_le_sub_one_of_pos`,
   we obtain `(1 + η) * (1 + η ^ 2) ^ α ≤ d ^ (-ε)`, which implies both bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  refine ⟨?_, ?_⟩
  · intro η ε hη0 hη1 hε0 hε1
    let α : ℕ := Nat.ceil (2 / η)
    let d : ℝ := η ^ (2 * α)
    let c : ℝ := (1 - η ^ 3) / (1 + η ^ 2) ^ α
    let f : ℕ → ℝ := fun k => if k = α then d * c else 0
    have hd_pos : 0 < d := pow_pos hη0 _
    have hη3_lt : η ^ 3 < 1 := pow_lt_one₀ (le_of_lt hη0) hη1 (by norm_num)
    have h1_sub_pos : 0 < 1 - η ^ 3 := by linarith
    have hpow_ge : 1 ≤ (1 + η ^ 2) ^ α := one_le_pow₀ (by nlinarith)
    have hpow_pos : 0 < (1 + η ^ 2) ^ α := by linarith
    have hc_pos : 0 < c := div_pos h1_sub_pos hpow_pos
    have hc_le_one : c ≤ 1 := by
      dsimp only [c]
      rw [div_le_one hpow_pos]
      have hη3_pos : 0 < η ^ 3 := pow_pos hη0 3
      linarith
    refine ⟨d, α, f, 0, hd_pos, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
    · exact pow_lt_pow_right_of_lt_one₀ hη0 hη1 (by omega)
    · refine tendsto_atTop_of_eventually_const (i₀ := α + 1) fun k hk => ?_
      dsimp only [f]
      exact if_neg (by omega)
    · intro k
      by_cases hk : k = α
      · subst hk
        have hα_ge : 2 / η ≤ (α : ℝ) := Nat.le_ceil (2 / η)
        have h4_le : 4 ≤ 2 * (α : ℝ) * η := by
          have := mul_le_mul_of_nonneg_right hα_ge (le_of_lt hη0)
          rw [div_mul_cancel₀ _ (ne_of_gt hη0)] at this
          linarith
        have hexp : 4 + 2 * (α : ℝ) * (1 - η) ≤ ((2 * α : ℕ) : ℝ) := by
          push_cast
          linarith
        have hpow_le : d ≤ η ^ (4 + 2 * (α : ℝ) * (1 - η)) := by
          dsimp only [d]
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hη0 (le_of_lt hη1) hexp
        dsimp only [f]
        rw [if_pos rfl, zero_sub, abs_neg, abs_of_pos (mul_pos hd_pos hc_pos)]
        calc d * c ≤ d * 1 := mul_le_mul_of_nonneg_left hc_le_one (le_of_lt hd_pos)
          _ = d := mul_one d
          _ ≤ η ^ (4 + 2 * (α : ℝ) * (1 - η)) := hpow_le
      · dsimp only [f]
        rw [if_neg hk, sub_self, abs_zero]
        exact le_of_lt (Real.rpow_pos_of_pos hη0 _)
    · intro k hk1 hk2
      have hk_eq : k = α := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : d ≤ η ^ (2 * k + 2) :=
            pow_le_pow_of_le_one (le_of_lt hη0) (le_of_lt hη1) (by omega)
          linarith
        · have hlt' : η ^ (2 * k) < d :=
            pow_lt_pow_right_of_lt_one₀ hη0 hη1 (by omega)
          linarith
      subst hk_eq
      have hfk : |f α| / d = c := by
        dsimp only [f]
        rw [if_pos rfl, abs_of_pos (mul_pos hd_pos hc_pos), mul_div_cancel_left₀ _ (ne_of_gt hd_pos)]
      rw [hfk]
      refine ⟨le_rfl, ?_⟩
      have hη3_pos : 0 < η ^ 3 := pow_pos hη0 3
      calc c ≤ 1 := hc_le_one
        _ ≤ 1 + η ^ 3 := by linarith
        _ = (1 + η ^ 3) * 1 := (mul_one _).symm
        _ ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ α :=
            mul_le_mul_of_nonneg_left hpow_ge (by linarith)
    · rw [abs_zero, zero_div]
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos hd_pos ε)
  · intro E _ _ η ε d α T U x y x₀ y₀ hη0 hη14 hηε hε0 _ hd0 hd12 hdl hdu
      hT1 hT2 hTU h0 hx hy
    have hη2_pos : 0 < η ^ 2 := pow_pos hη0 2
    have hη2α_lt : η ^ (2 * α) < d / η ^ 2 := by
      rw [lt_div_iff₀ hη2_pos, ← pow_add]
      exact hdl
    have hTy : ‖T (y - y₀)‖ ≤ 2 * (η ^ 4 * η ^ (2 * α)) :=
      (hTU (y - y₀)).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
    have hdiff_eq : T (x - y) - T (x₀ - y₀) = T (x - x₀) - T (y - y₀) := by
      rw [← map_sub, ← map_sub]
      congr 1
      abel
    have hTdiff : |‖T (x - y)‖ - ‖T (x₀ - y₀)‖| ≤ 3 * η ^ 4 * η ^ (2 * α) := by
      calc |‖T (x - y)‖ - ‖T (x₀ - y₀)‖|
          ≤ ‖T (x - y) - T (x₀ - y₀)‖ := abs_norm_sub_norm_le _ _
        _ = ‖T (x - x₀) - T (y - y₀)‖ := by rw [hdiff_eq]
        _ ≤ ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := norm_sub_le _ _
        _ ≤ η ^ 4 * η ^ (2 * α) + 2 * (η ^ 4 * η ^ (2 * α)) := add_le_add hx hTy
        _ = 3 * η ^ 4 * η ^ (2 * α) := by ring
    have hTd : |‖T (x - y)‖ - d| ≤ η * d := by
      have htri : |‖T (x - y)‖ - d| ≤ (3 * η ^ 4 + η ^ 6) * η ^ (2 * α) := by
        have h1 := abs_add_le (‖T (x - y)‖ - ‖T (x₀ - y₀)‖) (‖T (x₀ - y₀)‖ - d)
        have h2 : (‖T (x - y)‖ - ‖T (x₀ - y₀)‖) + (‖T (x₀ - y₀)‖ - d) = ‖T (x - y)‖ - d := by ring
        rw [h2] at h1
        linarith
      have hcoeff_nonneg : 0 ≤ 3 * η ^ 4 + η ^ 6 := by positivity
      have hstep : (3 * η ^ 4 + η ^ 6) * η ^ (2 * α) ≤ (3 * η ^ 2 + η ^ 4) * d := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hη2α_lt) hcoeff_nonneg
        have hsimp : (3 * η ^ 4 + η ^ 6) * (d / η ^ 2) = (3 * η ^ 2 + η ^ 4) * d := by
          calc (3 * η ^ 4 + η ^ 6) * (d / η ^ 2)
              = (3 * η ^ 2 + η ^ 4) * d * (η ^ 2 / η ^ 2) := by ring
            _ = (3 * η ^ 2 + η ^ 4) * d := by rw [div_self (ne_of_gt hη2_pos), mul_one]
        linarith
      have h34 : 3 * η ^ 2 + η ^ 4 ≤ η := by
        have hη3 : η ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hη0) hη14 3
        nlinarith
      have hlast : (3 * η ^ 2 + η ^ 4) * d ≤ η * d :=
        mul_le_mul_of_nonneg_right h34 (le_of_lt hd0)
      linarith
    have hTlo : (1 - η) * d ≤ ‖T (x - y)‖ := by
      have := (abs_le.mp hTd).1
      linarith
    have hThi : ‖T (x - y)‖ ≤ (1 + η) * d := by
      have := (abs_le.mp hTd).2
      linarith
    have hpow_ge : 1 ≤ (1 + η ^ 2) ^ α := one_le_pow₀ (by nlinarith)
    have hpow_pos : 0 < (1 + η ^ 2) ^ α := by linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hneglogd_ge_log2 : Real.log 2 ≤ -Real.log d := by
      have hinv : (2 : ℝ) ≤ d⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hd0]
        simpa using hd12
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hinv
      rwa [Real.log_inv] at this
    have hneglogη_ge_1 : (1 : ℝ) ≤ -Real.log η := by
      have hinv : (4 : ℝ) ≤ η⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hη0]
        simpa using hη14
      have h4 : Real.log 4 ≤ -Real.log η := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hinv
        rwa [Real.log_inv] at this
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      linarith
    have hneglogd_ge_2α : 2 * (α : ℝ) ≤ -Real.log d := by
      have h1 : Real.log d ≤ Real.log (η ^ (2 * α)) := Real.log_le_log hd0 hdu
      rw [Real.log_pow] at h1
      push_cast at h1
      have h2 : 2 * (α : ℝ) * (-Real.log η) ≤ -Real.log d := by linarith
      have h3 : 2 * (α : ℝ) * 1 ≤ 2 * (α : ℝ) * (-Real.log η) :=
        mul_le_mul_of_nonneg_left hneglogη_ge_1 (by positivity)
      linarith
    have hlog_main : Real.log ((1 + η) * (1 + η ^ 2) ^ α) ≤ Real.log d * (-ε) := by
      rw [Real.log_mul (by linarith) (ne_of_gt hpow_pos), Real.log_pow]
      have hlog1 : Real.log (1 + η) ≤ η := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)
        linarith
      have hlog2' : Real.log (1 + η ^ 2) ≤ η ^ 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + η ^ 2)
        linarith
      have hpart1 : η ≤ (ε / 2) * (-Real.log d) := by nlinarith
      have hη2_le_ε : η ^ 2 ≤ ε := by nlinarith
      have hpart2 : (α : ℝ) * η ^ 2 ≤ (ε / 2) * (-Real.log d) := by
        have hαε : (α : ℝ) * η ^ 2 ≤ (α : ℝ) * ε :=
          mul_le_mul_of_nonneg_left hη2_le_ε (Nat.cast_nonneg α)
        have hεα : (α : ℝ) * ε ≤ (ε / 2) * (-Real.log d) := by nlinarith
        linarith
      have hα_log : (α : ℝ) * Real.log (1 + η ^ 2) ≤ (α : ℝ) * η ^ 2 :=
        mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg α)
      linarith
    have hmain : (1 + η) * (1 + η ^ 2) ^ α ≤ d ^ (-ε) := by
      rw [Real.rpow_def_of_pos hd0]
      have hexp := Real.exp_le_exp.mpr hlog_main
      rwa [Real.exp_log (mul_pos (by linarith) hpow_pos)] at hexp
    refine ⟨?_, ?_⟩
    · have hpow_le_rpow : (1 + η ^ 2) ^ α ≤ (d ^ ε)⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hd0)]
        have h1le : (1 + η ^ 2) ^ α ≤ (1 + η) * (1 + η ^ 2) ^ α :=
          le_mul_of_one_le_left (le_of_lt hpow_pos) (by linarith)
        exact h1le.trans hmain
      have hde_le : d ^ ε ≤ ((1 + η ^ 2) ^ α)⁻¹ := by
        have := inv_anti₀ hpow_pos hpow_le_rpow
        rwa [inv_inv] at this
      have hxy_lo : (1 - η) / (1 + η ^ 2) ^ α ≤ ‖x - y‖ / d := by
        rw [div_le_div_iff₀ hpow_pos hd0]
        have h1 := hT1 (x - y)
        nlinarith
      have h1ε_le : (1 - ε) * d ^ ε ≤ (1 - η) / (1 + η ^ 2) ^ α := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (by linarith) hde_le (le_of_lt (Real.rpow_pos_of_pos hd0 ε)) (by linarith)
      exact h1ε_le.trans hxy_lo
    · have hxy_hi : ‖x - y‖ / d ≤ (1 + η) * (1 + η ^ 2) ^ α := by
        rw [div_le_iff₀ hd0]
        have h2 := hT2 (x - y)
        have hmul := mul_le_mul_of_nonneg_left hThi (le_of_lt hpow_pos)
        linarith
      exact hxy_hi.trans hmain
