import OMAStatements.S_mo_498751
import Mathlib

/-!
# Rational Approximation Branches and Local Minima for `827 / 991`

We prove all three parts of `OMA.S_mo_498751.main`:
1. Every branch function `branch r` is continuous on `(0, ∞)`.
2. For every integer `b ≥ 2`, `err b = branch ⟨b % 6, _⟩ b`.
3. For every integer `b ≥ 8`, `localMinimum b` holds if and only if
   `b % 991 ∈ [0, 139, 284, 423, 568, 707, 852]`.
-/

namespace OMA.P_mo_498751

private def d991 (x : ℕ) : ℕ := min x (991 - x)

private lemma unitAddCircle_coe_add_int (x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) : ℝ) : UnitAddCircle) = ((x : ℝ) : UnitAddCircle) := by
  change QuotientAddGroup.mk (x + (k : ℝ)) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-k, by simp⟩

private lemma unitAddCircle_norm_coe (t : ℝ) (ht : |t| ≤ 1 / 2) :
    ‖((t : ℝ) : UnitAddCircle)‖ = |t| := by
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using ht)

private lemma branch_norm_eq (b : ℕ) :
    ‖((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ) : UnitAddCircle)‖ =
      (d991 ((827 * b) % 991) : ℝ) / 991 := by
  have hdiv6 : (b : ℝ) = 6 * ((b / 6 : ℕ) : ℝ) + ((b % 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod b 6).symm
  have hcast : (((-5 : ℤ) * ((b / 6 : ℕ) : ℤ) : ℤ) : ℝ) = -5 * ((b / 6 : ℕ) : ℝ) := by
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
  have hshift :
      5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) =
        827 * (b : ℝ) / 991 + ((((-5 : ℤ) * ((b / 6 : ℕ) : ℤ) : ℤ)) : ℝ) := by
    rw [hcast]
    linarith
  rw [hshift, unitAddCircle_coe_add_int]
  set q := (827 * b) / 991
  set m := (827 * b) % 991
  have hdiv991 : 827 * (b : ℝ) = 991 * (q : ℝ) + (m : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (827 * b) 991).symm
  have hm_lt : m < 991 := Nat.mod_lt (827 * b) (by decide)
  by_cases hm_half : 2 * m ≤ 991
  · have hqshift : 827 * (b : ℝ) / 991 = (m : ℝ) / 991 + ((q : ℤ) : ℝ) := by
      simp only [Int.cast_natCast]
      linarith
    have hm_le : |(m : ℝ) / 991| ≤ 1 / 2 := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 991 := by positivity
      have hm_cast : 2 * (m : ℝ) ≤ 991 := by exact_mod_cast hm_half
      rw [abs_of_nonneg hm_nonneg]
      linarith
    rw [hqshift, unitAddCircle_coe_add_int, unitAddCircle_norm_coe _ hm_le,
      abs_of_nonneg (by positivity)]
    have hd : d991 m = m := by dsimp [d991]; omega
    rw [hd]
  · have hq1_cast : (((q + 1 : ℕ) : ℤ) : ℝ) = (q : ℝ) + 1 := by
      simp
    have hq1shift :
        827 * (b : ℝ) / 991 = ((m : ℝ) - 991) / 991 + (((q + 1 : ℕ) : ℤ) : ℝ) := by
      rw [hq1_cast]
      linarith
    have hm_gt : 991 < 2 * m := Nat.lt_of_not_ge hm_half
    have hm_neg : ((m : ℝ) - 991) / 991 ≤ 0 := by
      have hm_cast : (m : ℝ) ≤ 991 := by exact_mod_cast le_of_lt hm_lt
      linarith
    have hm_le : |((m : ℝ) - 991) / 991| ≤ 1 / 2 := by
      have hm_cast : (991 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast le_of_lt hm_gt
      rw [abs_of_nonpos hm_neg]
      linarith
    rw [hq1shift, unitAddCircle_coe_add_int, unitAddCircle_norm_coe _ hm_le,
      abs_of_nonpos hm_neg]
    have hd : d991 m = 991 - m := by dsimp [d991]; omega
    rw [hd]
    push_cast [Nat.cast_sub (le_of_lt hm_lt)]
    ring

private lemma gap_eq_of_ge_7 {b : ℕ} (hb : 7 ≤ b) :
    OMA.S_mo_498751.gap b = d991 ((827 * b) % 991) := by
  have hb1 : 1 < b := by omega
  set q := (827 * b) / 991
  set m := (827 * b) % 991
  have hdiv : 991 * q + m = 827 * b := Nat.div_add_mod (827 * b) 991
  have hm_lt : m < 991 := Nat.mod_lt (827 * b) (by decide)
  have hq_ge : 1 ≤ q := by omega
  have hq1_lt : q + 1 < b := by omega
  have hmem_q : q ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨hq_ge, by omega⟩
  have hmem_q1 : q + 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, hq1_lt⟩
  rw [OMA.S_mo_498751.gap, dif_pos hb1]
  apply le_antisymm
  · have hle1 := Finset.inf'_le (fun a => (991 * a - 827 * b) + (827 * b - 991 * a)) hmem_q
    have hle2 := Finset.inf'_le (fun a => (991 * a - 827 * b) + (827 * b - 991 * a)) hmem_q1
    have hval1 : (991 * q - 827 * b) + (827 * b - 991 * q) = m := by omega
    have hval2 : (991 * (q + 1) - 827 * b) + (827 * b - 991 * (q + 1)) = 991 - m := by omega
    rw [hval1] at hle1
    rw [hval2] at hle2
    dsimp [d991]
    exact le_min hle1 hle2
  · apply Finset.le_inf'
    intro a _
    dsimp [d991]
    by_cases ha : a ≤ q
    · have ha_mul : 991 * a ≤ 991 * q := Nat.mul_le_mul_left 991 ha
      have hge_m : m ≤ (991 * a - 827 * b) + (827 * b - 991 * a) := by omega
      exact le_trans (min_le_left _ _) hge_m
    · have ha_ge : q + 1 ≤ a := Nat.lt_of_not_ge ha
      have ha_mul : 991 * (q + 1) ≤ 991 * a := Nat.mul_le_mul_left 991 ha_ge
      have hge_c : 991 - m ≤ (991 * a - 827 * b) + (827 * b - 991 * a) := by omega
      exact le_trans (min_le_right _ _) hge_c

private lemma err_lt_err_iff {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    OMA.S_mo_498751.err x < OMA.S_mo_498751.err y ↔
      OMA.S_mo_498751.gap x * y < OMA.S_mo_498751.gap y * x := by
  unfold OMA.S_mo_498751.err
  have hxpos : (0 : ℝ) < 991 * (x : ℝ) := by positivity
  have hypos : (0 : ℝ) < 991 * (y : ℝ) := by positivity
  rw [div_lt_div_iff₀ hxpos hypos]
  constructor
  · intro h
    have hreal : ((OMA.S_mo_498751.gap x * y : ℕ) : ℝ) <
        ((OMA.S_mo_498751.gap y * x : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hreal
  · intro h
    have hreal : ((OMA.S_mo_498751.gap x * y : ℕ) : ℝ) <
        ((OMA.S_mo_498751.gap y * x : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hreal
    nlinarith

private lemma mod_991_unique (r : ℕ) (hr : r < 991) :
    r = (284 * ((827 * r) % 991)) % 991 := by
  have h1 : (284 * ((827 * r) % 991)) % 991 = (284 * (827 * r)) % 991 := by
    rw [Nat.mul_mod 284 ((827 * r) % 991) 991, Nat.mod_mod, ← Nat.mul_mod 284 (827 * r) 991]
  have h2 : (284 * (827 * r)) % 991 = ((284 * 827) * r) % 991 := by rw [mul_assoc]
  have hinv : (284 * 827) % 991 = 1 := by decide
  rw [h1, h2, Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr]

private lemma res_iff_mod (r : ℕ) (hr : r < 991) :
    r ∈ ([0, 139, 284, 423, 568, 707, 852] : List ℕ) ↔
      (827 * r) % 991 ∈ ([0, 1, 2, 3, 988, 989, 990] : List ℕ) := by
  constructor
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hmem
    have huniq := mod_991_unique r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h <;> rw [h] at huniq
    all_goals norm_num at huniq; subst huniq; decide

private lemma res_good_bounds (r : ℕ)
    (hr : r ∈ ([0, 139, 284, 423, 568, 707, 852] : List ℕ)) :
    d991 ((827 * r) % 991) < d991 (((827 * r) % 991 + 984) % 991) ∧
      6 * d991 ((827 * r) % 991) <
        139 * (d991 (((827 * r) % 991 + 7) % 991) - d991 ((827 * r) % 991)) ∧
      d991 ((827 * r) % 991) ≤ d991 (((827 * r) % 991 + 7) % 991) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma contra_non_target (k x : ℕ) (hk7 : 7 ≤ k) (hx4 : 4 ≤ x) (hx987 : x ≤ 987)
    (hl : d991 x * k < d991 ((x + 984) % 991) * (k + 6))
    (hr : d991 x * (k + 12) < d991 ((x + 7) % 991) * (k + 6))
    (hinv : k + 6 < 991 → k + 6 = (284 * x) % 991) : False := by
  by_cases hx6 : x ≤ 6
  · have hdb : d991 x = x := by dsimp [d991]; omega
    have hdm : d991 ((x + 984) % 991) = 7 - x := by
      have hmod : (x + 984) % 991 = x + 984 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      dsimp [d991]
      omega
    rw [hdb, hdm] at hl
    have hsmall : k + 6 < 991 := by
      interval_cases x <;> omega
    have heq := hinv hsmall
    interval_cases x <;> norm_num at heq <;> omega
  · by_cases hx488 : x ≤ 488
    · have hdb : d991 x = x := by dsimp [d991]; omega
      have hdm : d991 ((x + 984) % 991) = x - 7 := by
        have hmod : (x + 984) % 991 = x - 7 := by
          rw [show x + 984 = (x - 7) + 991 * 1 by omega, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        dsimp [d991]
        omega
      have hdp : d991 ((x + 7) % 991) = x + 7 := by
        have hmod : (x + 7) % 991 = x + 7 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        dsimp [d991]
        omega
      rw [hdb, hdm] at hl
      rw [hdb, hdp] at hr
      have h1 : 7 * k + 42 < 6 * x := by
        have hmul : (x - 7) * (k + 6) + 7 * (k + 6) = x * (k + 6) := by
          rw [← Nat.add_mul, show x - 7 + 7 = x by omega]
        nlinarith
      have h2 : 6 * x < 7 * k + 42 := by nlinarith
      omega
    · by_cases hx495 : x ≤ 495
      · have hdb : d991 x = x := by dsimp [d991]; omega
        have hdm : d991 ((x + 984) % 991) = x - 7 := by
          have hmod : (x + 984) % 991 = x - 7 := by
            rw [show x + 984 = (x - 7) + 991 * 1 by omega, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          dsimp [d991]
          omega
        rw [hdb, hdm] at hl
        have h1 : 7 * k + 42 < 6 * x := by
          have hmul : (x - 7) * (k + 6) + 7 * (k + 6) = x * (k + 6) := by
            rw [← Nat.add_mul, show x - 7 + 7 = x by omega]
          nlinarith
        have hsmall : k + 6 < 425 := by omega
        have heq := hinv (by omega)
        interval_cases x <;> norm_num at heq
        · have hk_val : k = 130 := by omega
          rw [hk_val, hdb] at hr
          revert hr; decide
        · have hk_val : k = 414 := by omega
          rw [hk_val, hdb] at hr
          revert hr; decide
        · omega
        · omega
        · have hk_val : k = 275 := by omega
          rw [hk_val, hdb] at hr
          revert hr; decide
        · omega
        · omega
      · have hdb : d991 x = 991 - x := by dsimp [d991]; omega
        by_cases hx983 : x ≤ 983
        · have hdp_le : d991 ((x + 7) % 991) < 991 - x := by
            have hmod : (x + 7) % 991 = x + 7 := Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            dsimp [d991]
            omega
          rw [hdb] at hr
          nlinarith
        · have hdp_le : d991 ((x + 7) % 991) < 991 - x := by
            have hmod : (x + 7) % 991 = x - 984 := by
              rw [show x + 7 = (x - 984) + 991 * 1 by omega, Nat.add_mul_mod_self_left]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            dsimp [d991]
            omega
          rw [hdb] at hr
          nlinarith

end OMA.P_mo_498751

/-- Proves all three claims of `OMA.S_mo_498751.main`: branch continuity on `(0, ∞)`,
    exact branch representation of `err b` for `b ≥ 2`, and complete characterization
    of `localMinimum b` for `b ≥ 8`. -/
theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hf : Continuous (fun x : ℝ => 5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991)) := by
      fun_prop
    have hc1 :
        Continuous (fun x : ℝ => ‖((5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991) : ℝ) : UnitAddCircle)‖) :=
      (QuotientAddGroup.continuous_mk.comp hf).norm
    have hc2 : Continuous (fun x : ℝ => (1 : ℝ) - 164 * x / 991) := by fun_prop
    have hnum :
        Continuous (fun x : ℝ =>
          max ‖((5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991) : ℝ) : UnitAddCircle)‖
            (1 - 164 * x / 991)) :=
      hc1.max hc2
    exact hnum.continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx)
  · intro b hb
    unfold OMA.S_mo_498751.err OMA.S_mo_498751.branch
    dsimp only
    rw [OMA.P_mo_498751.branch_norm_eq b]
    by_cases hb7 : 7 ≤ b
    · rw [OMA.P_mo_498751.gap_eq_of_ge_7 hb7]
      have hnonneg : (0 : ℝ) ≤ (OMA.P_mo_498751.d991 ((827 * b) % 991) : ℝ) / 991 := by
        positivity
      have hneg : 1 - 164 * (b : ℝ) / 991 ≤ 0 := by
        have hbR : (7 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb7
        linarith
      rw [max_eq_left (hneg.trans hnonneg)]
      ring
    · have hb_lt : b < 7 := Nat.lt_of_not_ge hb7
      interval_cases b
      · have hgap2 : OMA.S_mo_498751.gap 2 = 663 := by decide
        rw [hgap2]
        norm_num [OMA.P_mo_498751.d991]
      · have hgap3 : OMA.S_mo_498751.gap 3 = 499 := by decide
        rw [hgap3]
        norm_num [OMA.P_mo_498751.d991]
      · have hgap4 : OMA.S_mo_498751.gap 4 = 335 := by decide
        rw [hgap4]
        norm_num [OMA.P_mo_498751.d991]
      · have hgap5 : OMA.S_mo_498751.gap 5 = 171 := by decide
        rw [hgap5]
        norm_num [OMA.P_mo_498751.d991]
      · have hgap6 : OMA.S_mo_498751.gap 6 = 7 := by decide
        rw [hgap6]
        norm_num [OMA.P_mo_498751.d991]
  · intro b hb8
    unfold OMA.S_mo_498751.localMinimum
    rw [OMA.P_mo_498751.err_lt_err_iff (by omega) (by omega),
      OMA.P_mo_498751.err_lt_err_iff (by omega) (by omega)]
    by_cases hb13 : 13 ≤ b
    · rw [OMA.P_mo_498751.gap_eq_of_ge_7 (by omega),
        OMA.P_mo_498751.gap_eq_of_ge_7 (by omega),
        OMA.P_mo_498751.gap_eq_of_ge_7 (by omega)]
      obtain ⟨r, hr_def, hr_lt⟩ : ∃ r, b % 991 = r ∧ r < 991 :=
        ⟨b % 991, rfl, Nat.mod_lt b (by decide)⟩
      obtain ⟨x, hx_def, hx_lt⟩ : ∃ x, (827 * r) % 991 = x ∧ x < 991 :=
        ⟨(827 * r) % 991, rfl, Nat.mod_lt _ (by decide)⟩
      have hx_eq : (827 * b) % 991 = x := by
        have h1 := Nat.mul_mod 827 b 991
        have h2 := Nat.mul_mod 827 (b % 991) 991
        rw [Nat.mod_mod] at h2
        rw [← hx_def, ← hr_def, h1, h2]
      have hxp_eq : (827 * (b + 6)) % 991 = (x + 7) % 991 := by
        have h4962 : (827 * 6) % 991 = 7 := by decide
        rw [mul_add, Nat.add_mod, hx_eq, h4962, Nat.add_mod]
      have hxm_eq : (827 * (b - 6)) % 991 = (x + 984) % 991 := by
        obtain ⟨m, hm_def, hm_lt⟩ : ∃ m, (827 * (b - 6)) % 991 = m ∧ m < 991 :=
          ⟨(827 * (b - 6)) % 991, rfl, Nat.mod_lt _ (by decide)⟩
        have hb_split : b = (b - 6) + 6 := by omega
        have hx_m : x = (m + 7) % 991 := by
          have h4962 : (827 * 6) % 991 = 7 := by decide
          rw [← hx_eq, hb_split, mul_add, Nat.add_mod, hm_def, h4962, Nat.add_mod]
        calc
          (827 * (b - 6)) % 991 = m := hm_def
          _ = (m + 991 * 1) % 991 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_lt]
          _ = ((m + 7) + 984) % 991 := by ring_nf
          _ = ((m + 7) % 991 + 984 % 991) % 991 := Nat.add_mod (m + 7) 984 991
          _ = (x + 984) % 991 := by
            rw [← hx_m, Nat.mod_eq_of_lt (show 984 < 991 by decide)]
      rw [hx_eq, hxp_eq, hxm_eq, hr_def]
      constructor
      · rintro ⟨hl, hr⟩
        by_contra hnot
        have hnot_x : x ∉ ([0, 1, 2, 3, 988, 989, 990] : List ℕ) := by
          intro hxmem
          apply hnot
          exact (OMA.P_mo_498751.res_iff_mod r hr_lt).mpr (by rw [hx_def]; exact hxmem)
        have hx_range : 4 ≤ x ∧ x ≤ 987 := by
          have hnot_x' : ¬ (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 988 ∨ x = 989 ∨ x = 990) := by
            simpa only [List.mem_cons, List.not_mem_nil, or_false] using hnot_x
          clear hl hr hr_def hx_def hxm_eq hxp_eq hx_eq
          omega
        rcases hx_range with ⟨hx4, hx987⟩
        have hk_sub : b - 6 + 6 = b := Nat.sub_add_cancel (le_trans (by decide : 6 ≤ 13) hb13)
        have hl' : OMA.P_mo_498751.d991 x * (b - 6) <
            OMA.P_mo_498751.d991 ((x + 984) % 991) * (b - 6 + 6) := by
          rw [hk_sub]
          exact hl
        have hr' : OMA.P_mo_498751.d991 x * (b - 6 + 12) <
            OMA.P_mo_498751.d991 ((x + 7) % 991) * (b - 6 + 6) := by
          have hk12 : b - 6 + 12 = b + 6 :=
            (Nat.add_assoc (b - 6) 6 6).symm.trans (congrArg (· + 6) hk_sub)
          rw [hk12, hk_sub]
          exact hr
        have hinv : b - 6 + 6 < 991 → b - 6 + 6 = (284 * x) % 991 := by
          intro hlt
          rw [hk_sub] at hlt ⊢
          have hb_eq_r : b = r := by rw [← hr_def, Nat.mod_eq_of_lt hlt]
          rw [← hx_def, hb_eq_r]
          exact OMA.P_mo_498751.mod_991_unique r hr_lt
        exact OMA.P_mo_498751.contra_non_target (b - 6) x
          (Nat.le_sub_of_add_le hb13) hx4 hx987 hl' hr' hinv
      · intro hr_mem
        obtain ⟨h1, h2, h3⟩ := OMA.P_mo_498751.res_good_bounds r hr_mem
        rw [hx_def] at h1 h2 h3
        have hb139 : 139 ≤ b := by
          have hr_cases : r = 0 ∨ r = 139 ∨ r = 284 ∨ r = 423 ∨ r = 568 ∨ r = 707 ∨ r = 852 := by
            simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr_mem
          rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6
          · have hdiv : 991 * (b / 991) + r = b := by rw [← hr_def]; exact Nat.div_add_mod b 991
            rw [hr0, add_zero] at hdiv
            have hqpos : 1 ≤ b / 991 := by
              by_contra hq0
              have hq_zero : b / 991 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hq0)
              rw [hq_zero, mul_zero] at hdiv
              exact absurd hdiv.symm (by have := hb13; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hb13))
            have h991 : 991 ≤ b := by
              calc
                991 = 991 * 1 := (Nat.mul_one 991).symm
                _ ≤ 991 * (b / 991) := Nat.mul_le_mul_left 991 hqpos
                _ = b := hdiv
            exact le_trans (by decide) h991
          all_goals
            have hle_mod : r ≤ b := by rw [← hr_def]; exact Nat.mod_le b 991
            first
              | (rw [hr1] at hle_mod; exact hle_mod)
              | (rw [hr2] at hle_mod; exact le_trans (by decide) hle_mod)
              | (rw [hr3] at hle_mod; exact le_trans (by decide) hle_mod)
              | (rw [hr4] at hle_mod; exact le_trans (by decide) hle_mod)
              | (rw [hr5] at hle_mod; exact le_trans (by decide) hle_mod)
              | (rw [hr6] at hle_mod; exact le_trans (by decide) hle_mod)
        constructor
        · have hlt_1 : OMA.P_mo_498751.d991 x * (b - 6) ≤ OMA.P_mo_498751.d991 x * b :=
            Nat.mul_le_mul_left _ (Nat.sub_le b 6)
          have hb_pos : 0 < b := Nat.lt_of_lt_of_le (by decide) hb13
          have hlt_2 : OMA.P_mo_498751.d991 x * b < (OMA.P_mo_498751.d991 x + 1) * b := by
            rw [Nat.add_mul, one_mul]
            exact Nat.lt_add_of_pos_right hb_pos
          have hle_3 : (OMA.P_mo_498751.d991 x + 1) * b ≤
              OMA.P_mo_498751.d991 ((x + 984) % 991) * b :=
            Nat.mul_le_mul_right b h1
          exact lt_of_le_of_lt hlt_1 (lt_of_lt_of_le hlt_2 hle_3)
        · have hdiff :
              139 * (OMA.P_mo_498751.d991 ((x + 7) % 991) - OMA.P_mo_498751.d991 x) ≤
                b * (OMA.P_mo_498751.d991 ((x + 7) % 991) - OMA.P_mo_498751.d991 x) :=
            Nat.mul_le_mul_right _ hb139
          have h6 : 6 * OMA.P_mo_498751.d991 x <
              b * (OMA.P_mo_498751.d991 ((x + 7) % 991) - OMA.P_mo_498751.d991 x) :=
            lt_of_lt_of_le h2 hdiff
          have hsub : b * OMA.P_mo_498751.d991 ((x + 7) % 991) - b * OMA.P_mo_498751.d991 x =
              b * (OMA.P_mo_498751.d991 ((x + 7) % 991) - OMA.P_mo_498751.d991 x) :=
            (Nat.mul_sub_left_distrib b _ _).symm
          have hlt_sub : 6 * OMA.P_mo_498751.d991 x <
              b * OMA.P_mo_498751.d991 ((x + 7) % 991) - b * OMA.P_mo_498751.d991 x := by
            rw [hsub]; exact h6
          have hlt_add : 6 * OMA.P_mo_498751.d991 x + b * OMA.P_mo_498751.d991 x <
              b * OMA.P_mo_498751.d991 ((x + 7) % 991) :=
            Nat.lt_sub_iff_add_lt.mp hlt_sub
          calc
            OMA.P_mo_498751.d991 x * (b + 6) =
                6 * OMA.P_mo_498751.d991 x + b * OMA.P_mo_498751.d991 x := by ring
            _ < b * OMA.P_mo_498751.d991 ((x + 7) % 991) := hlt_add
            _ = OMA.P_mo_498751.d991 ((x + 7) % 991) * b := Nat.mul_comm _ _
    · have hb_lt : b < 13 := Nat.lt_of_not_ge hb13
      rw [OMA.P_mo_498751.gap_eq_of_ge_7 (b := b) (by omega),
        OMA.P_mo_498751.gap_eq_of_ge_7 (b := b + 6) (by omega)]
      interval_cases b <;> decide
