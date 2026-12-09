import OMAStatements.S_mo_118478
import Mathlib

open OMA.S_mo_118478

private lemma mulVec_diagonal_cyc {n : ℕ} (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * cyc n).mulVec v) i = d i * v (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, cyc,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · simp [sub_add_cancel]
  · intro j _ hj
    have hne : i ≠ j + 1 := fun h => hj (by rw [h, add_sub_cancel_right])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private def fn {n : ℕ} (k : ℕ) : Fin (n + 1) :=
  ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

private lemma fn_zero (n : ℕ) : (fn 0 : Fin (n + 1)) = 0 := by
  ext; simp [fn]

private lemma fn_succ_self (n : ℕ) : (fn (n + 1) : Fin (n + 1)) = 0 := by
  ext; simp [fn]

private lemma fn_add_one {n : ℕ} (k : ℕ) : (fn (k + 1) : Fin (n + 1)) = fn k + 1 := by
  ext; simp [fn, Fin.val_add, Nat.add_mod]

private lemma fn_val {n : ℕ} (m : Fin (n + 1)) : fn m.val = m := by
  ext; simp [fn, Nat.mod_eq_of_lt m.isLt]

private lemma pow_mul_shift {n : ℕ} {d v : Fin (n + 1) → ℂ} {μ : ℂ}
    (hv : ∀ i : Fin (n + 1), d i * v (i - 1) = μ * v i) (i : Fin (n + 1)) :
    ∀ k : ℕ, μ ^ k * v (i + fn k) =
      (∏ m ∈ Finset.range k, d (i + fn (m + 1))) * v i
  | 0 => by simp [fn_zero]
  | k + 1 => by
    have ih := pow_mul_shift hv i k
    have hstep := hv (i + fn (k + 1))
    have hsub : i + fn (k + 1) - 1 = i + fn k := by
      rw [fn_add_one]
      abel
    rw [hsub] at hstep
    calc μ ^ (k + 1) * v (i + fn (k + 1))
        = μ ^ k * (μ * v (i + fn (k + 1))) := by ring
      _ = μ ^ k * (d (i + fn (k + 1)) * v (i + fn k)) := by rw [← hstep]
      _ = d (i + fn (k + 1)) * (μ ^ k * v (i + fn k)) := by ring
      _ = d (i + fn (k + 1)) *
            ((∏ m ∈ Finset.range k, d (i + fn (m + 1))) * v i) := by rw [ih]
      _ = (∏ m ∈ Finset.range (k + 1), d (i + fn (m + 1))) * v i := by
            rw [Finset.prod_range_succ]
            ring

private lemma prod_shift_range {n : ℕ} (d : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∏ m ∈ Finset.range (n + 1), d (i + fn (m + 1)) = ∏ j : Fin (n + 1), d j := by
  rw [← Fin.prod_univ_eq_prod_range (fun m : ℕ => d (i + fn (m + 1)))]
  refine Fintype.prod_equiv (Equiv.addLeft (i + 1)) _ _ fun m => ?_
  change d (i + fn (m.val + 1)) = d ((i + 1) + m)
  congr 1
  rw [fn_add_one, fn_val]
  abel

private lemma spec_diagonal_cyc {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    spec (Matrix.diagonal d * cyc n) = {μ : ℂ | μ ^ (n + 1) = ∏ j : Fin (n + 1), d j} := by
  ext μ
  simp only [spec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv0, hmul⟩
    have hv : ∀ i, d i * v (i - 1) = μ * v i := fun i => by
      have := congrFun hmul i
      simpa [mulVec_diagonal_cyc, Pi.smul_apply, smul_eq_mul] using this
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
    have hpow := pow_mul_shift hv i (n + 1)
    rw [fn_succ_self, add_zero, prod_shift_range] at hpow
    exact mul_right_cancel₀ hi hpow
  · intro hμ
    have hprod_norm : ‖∏ j : Fin (n + 1), d j‖ = 1 := by
      simp [norm_prod, hd]
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero n)] at hμ
      rw [← hμ, norm_zero] at hprod_norm
      norm_num at hprod_norm
    let v : Fin (n + 1) → ℂ := fun i =>
      (∏ m ∈ Finset.range i.val, d (fn (m + 1))) / μ ^ i.val
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have hv_zero : v 0 = 0 := congrFun hv0 0
      simp [v] at hv_zero
    · ext i
      rw [mulVec_diagonal_cyc, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        have hm1 : (0 : Fin (n + 1)) - 1 = fn n := by
          symm
          apply eq_sub_of_add_eq
          rw [← fn_add_one, fn_succ_self]
        rw [hm1]
        have hv0 : v 0 = 1 := by simp [v]
        rw [hv0, mul_one]
        have hfn : (@fn n n).val = n := by simp [fn, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
        simp only [v, hfn]
        have hd0 : d 0 = d (fn (n + 1)) := by rw [fn_succ_self]
        have hprod : d 0 * ∏ m ∈ Finset.range n, d (fn (m + 1)) =
            ∏ j : Fin (n + 1), d j := by
          rw [mul_comm, hd0, ← Finset.prod_range_succ (fun m => d (fn (m + 1))) n]
          simpa using prod_shift_range d 0
        rw [mul_div_assoc', hprod, ← hμ, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n hμ0)]
      · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
        have h1_lt : 1 < n + 1 := Nat.lt_of_le_of_lt hi_pos i.isLt
        have hm1 : i - 1 = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
          symm
          apply eq_sub_of_add_eq
          ext
          simp [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt h1_lt, Nat.sub_add_cancel hi_pos,
            Nat.mod_eq_of_lt i.isLt]
        rw [hm1]
        simp only [v]
        conv_rhs => rw [← Nat.sub_add_cancel hi_pos]
        rw [Finset.prod_range_succ, pow_succ]
        have hdi : d (fn (i.val - 1 + 1)) = d i := by
          rw [Nat.sub_add_cancel hi_pos, fn_val]
        rw [hdi]
        field_simp [hμ0]

private lemma pow_eq_pow_iff_roots {n : ℕ} {a w : ℂ} (ha : a ≠ 0)
    (hw : IsPrimitiveRoot w (n + 1)) :
    {μ : ℂ | μ ^ (n + 1) = a ^ (n + 1)} =
      {z : ℂ | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} := by
  ext z
  simp only [Set.mem_setOf_eq, Finset.mem_Icc]
  constructor
  · intro hz
    have hdiv : (z / a) ^ (n + 1) = 1 := by
      rw [div_pow, hz, div_self (pow_ne_zero (n + 1) ha)]
    obtain ⟨k, hk_lt, hwk⟩ := hw.eq_pow_of_pow_eq_one hdiv
    by_cases hk0 : k = 0
    · refine ⟨n + 1, ⟨Nat.succ_pos n, le_rfl⟩, ?_⟩
      rw [hw.pow_eq_one]
      rw [hk0, pow_zero] at hwk
      rw [hwk, div_mul_cancel₀ _ ha]
    · refine ⟨k, ⟨Nat.pos_of_ne_zero hk0, hk_lt.le⟩, ?_⟩
      rw [hwk, div_mul_cancel₀ _ ha]
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k (n + 1), pow_mul, hw.pow_eq_one, one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [spec_diagonal_cyc d hd]
    let P : ℂ := ∏ j : Fin (n + 1), d j
    have hP : ‖P‖ = 1 := by simp [P, norm_prod, hd]
    let a : ℂ := Complex.exp (↑(Complex.arg P / (n + 1 : ℝ)) * Complex.I)
    have ha_norm : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have ha_pow : a ^ (n + 1) = P := by
      simp only [a, ← Complex.exp_nat_mul]
      have harg : (↑(n + 1) : ℂ) * (↑(Complex.arg P / (n + 1 : ℝ)) * Complex.I) =
          ↑(Complex.arg P) * Complex.I := by
        push_cast
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hn]
      rw [harg]
      have h := Complex.norm_mul_exp_arg_mul_I P
      rw [hP, Complex.ofReal_one, one_mul] at h
      exact h
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ha_norm
      norm_num at ha_norm
    have hw := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
    refine ⟨a, _, ha_norm, hw, ?_⟩
    change {μ : ℂ | μ ^ (n + 1) = P} = _
    rw [← ha_pow]
    exact pow_eq_pow_iff_roots ha0 hw
  · rintro ⟨a, w, ha_norm, hw, rfl⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ha_norm
      norm_num at ha_norm
    refine ⟨fun _ => a, fun _ => ha_norm, ?_⟩
    rw [spec_diagonal_cyc _ (fun _ => ha_norm)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_eq_pow_iff_roots ha0 hw).symm
