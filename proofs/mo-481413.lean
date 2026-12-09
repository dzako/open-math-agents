import OMAStatements.S_mo_481413

open Complex Real Filter Topology Set
open scoped Real

namespace MO481413Disproof

open OMA.S_mo_481413

/-! ### Section 1: Reciprocal of Dedekind eta as a nonnegative q-series -/

private def partBound : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | N + 1, r => ∑ k ∈ Finset.range (r + 1), if N + 1 ∣ r - k then partBound N k else 0

private lemma partBound_zero (N : ℕ) : partBound N 0 = 1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [partBound, ih]

private lemma partBound_le_succ (N r : ℕ) : partBound N r ≤ partBound (N + 1) r := by
  rw [partBound]
  have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
  calc
    partBound N r = if N + 1 ∣ r - r then partBound N r else 0 := by simp
    _ ≤ ∑ k ∈ Finset.range (r + 1), if N + 1 ∣ r - k then partBound N k else 0 :=
      Finset.single_le_sum (f := fun k => if N + 1 ∣ r - k then partBound N k else 0)
        (fun _ _ => Nat.zero_le _) hmem

private lemma partBound_mono {N M : ℕ} (h : N ≤ M) (r : ℕ) : partBound N r ≤ partBound M r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (partBound_le_succ _ r)

private lemma partBound_succ_of_le {N r : ℕ} (hr : r ≤ N) : partBound (N + 1) r = partBound N r := by
  rw [partBound, Finset.sum_eq_single r]
  · simp
  · intro k hk hne
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpos : 0 < r - k := Nat.sub_pos_of_lt (lt_of_le_of_ne hkr hne)
    have hlt : r - k < N + 1 := lt_of_le_of_lt (Nat.sub_le r k) (Nat.lt_succ_of_le hr)
    have hndiv : ¬ (N + 1 ∣ r - k) := fun hd => not_le_of_gt hlt (Nat.le_of_dvd hpos hd)
    simp [hndiv]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self r)))

private def part (r : ℕ) : ℕ := partBound r r

private lemma part_zero : part 0 = 1 := partBound_zero 0

private lemma partBound_eq_part {N r : ℕ} (h : r ≤ N) : partBound N r = part r := by
  induction h with
  | refl => rfl
  | step hle ih => rw [partBound_succ_of_le hle, ih]

private lemma partBound_le_part (N r : ℕ) : partBound N r ≤ part r := by
  rcases le_total N r with h | h
  · exact partBound_mono h r
  · rw [partBound_eq_part h]

private lemma summable_norm_div_pow (d : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ => ‖if d ∣ m then q ^ m else (0 : ℂ)‖) := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun m => ?_)
  split_ifs
  · simp [norm_pow]
  · simp [pow_nonneg (norm_nonneg q)]

private lemma tsum_div_pow_eq {d : ℕ} (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, if d ∣ m then q ^ m else (0 : ℂ)) = (1 - q ^ d)⁻¹ := by
  have hqd : ‖q ^ d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  have hgeom : (∑' k : ℕ, (q ^ d) ^ k) = (1 - q ^ d)⁻¹ := tsum_geometric_of_norm_lt_one hqd
  rw [← hgeom]
  let e : ℕ ≃ {m : ℕ // d ∣ m} :=
    { toFun := fun k => ⟨d * k, ⟨k, rfl⟩⟩
      invFun := fun m => m.1 / d
      left_inv := fun k => Nat.mul_div_cancel_left k hd
      right_inv := fun ⟨m, hm⟩ => Subtype.ext (Nat.mul_div_cancel' hm) }
  have hsub : (∑' m : ℕ, if d ∣ m then q ^ m else (0 : ℂ)) =
      ∑' m : {m : ℕ // d ∣ m}, q ^ m.1 := by
    have h := tsum_subtype (s := {m : ℕ | d ∣ m}) (f := fun m : ℕ => q ^ m)
    have h2 : (∑' m : ℕ, Set.indicator {m : ℕ | d ∣ m} (fun m : ℕ => q ^ m) m) =
        ∑' m : ℕ, if d ∣ m then q ^ m else (0 : ℂ) := by
      congr 1; ext m; simp [Set.indicator_apply]
    rw [← h2, ← h]
    rfl
  rw [hsub, ← e.tsum_eq]
  congr 1
  ext k
  simp [e, pow_mul]

private lemma summable_and_tsum_partBound (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun r : ℕ => ‖(partBound N r : ℂ) * q ^ r‖) ∧
      (∑' r : ℕ, (partBound N r : ℂ) * q ^ r) = ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))⁻¹ := by
  induction N with
  | zero =>
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) (fun r hr => ?_)
      simp only [Finset.mem_singleton] at hr
      simp [partBound, hr]
    · rw [tsum_eq_single 0]
      · simp [partBound]
      · intro r hr
        simp [partBound, hr]
  | succ N ih =>
    rcases ih with ⟨hsumN, htsumN⟩
    have hg : Summable (fun m : ℕ => ‖if N + 1 ∣ m then q ^ m else (0 : ℂ)‖) :=
      summable_norm_div_pow (N + 1) hq
    have hprod_sum := summable_norm_sum_mul_range_of_summable_norm hsumN hg
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsumN hg
    have hterm : ∀ r : ℕ,
        (∑ k ∈ Finset.range (r + 1),
          ((partBound N k : ℂ) * q ^ k) * (if N + 1 ∣ r - k then q ^ (r - k) else 0)) =
        (partBound (N + 1) r : ℂ) * q ^ r := by
      intro r
      rw [partBound, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      split_ifs with hd
      · rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkr]
      · simp
    simp_rw [hterm] at hprod_sum hprod_eq
    refine ⟨hprod_sum, ?_⟩
    rw [← hprod_eq, htsumN, tsum_div_pow_eq (Nat.succ_pos N) hq, Finset.prod_range_succ]

private lemma summable_part_mul_norm_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun r : ℕ => (part r : ℝ) * ‖q‖ ^ r) := by
  set t : ℝ := ‖q‖
  have ht0 : 0 ≤ t := norm_nonneg q
  have ht1 : t < 1 := hq
  have htC : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] using ht1
  have hsum_norm_t : Summable (fun n : ℕ => ‖-t ^ (n + 1)‖) := by
    simpa [norm_neg, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht0] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one ht0 ht1)
  have hmult : Multipliable (fun n : ℕ => 1 - t ^ (n + 1)) := by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable (f := fun n : ℕ => -t ^ (n + 1)) hsum_norm_t
  have hpos_fac : ∀ n : ℕ, 0 < 1 - t ^ (n + 1) := by
    intro n
    have : t ^ (n + 1) < 1 := pow_lt_one₀ ht0 ht1 (Nat.succ_ne_zero n)
    linarith
  have hle_fac : ∀ n : ℕ, 1 - t ^ (n + 1) ≤ 1 := fun n => by
    have : 0 ≤ t ^ (n + 1) := pow_nonneg ht0 _
    linarith
  have htprod_ne : (∏' n : ℕ, (1 - t ^ (n + 1))) ≠ 0 := by
    have hne : ∀ n : ℕ, 1 + -t ^ (n + 1) ≠ 0 := fun n => by
      have := hpos_fac n
      linarith
    simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hne hsum_norm_t
  have htend : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - t ^ (n + 1)))
      atTop (𝓝 (∏' n : ℕ, (1 - t ^ (n + 1)))) := hmult.hasProd.tendsto_prod_nat
  have hanti : Antitone (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - t ^ (n + 1))) := by
    refine antitone_nat_of_succ_le (fun N => ?_)
    rw [Finset.prod_range_succ]
    have hnonneg : 0 ≤ ∏ n ∈ Finset.range N, (1 - t ^ (n + 1)) :=
      Finset.prod_nonneg (fun n _ => (hpos_fac n).le)
    exact mul_le_of_le_one_right hnonneg (hle_fac N)
  have htprod_nonneg : 0 ≤ ∏' n : ℕ, (1 - t ^ (n + 1)) :=
    ge_of_tendsto' htend (fun N => Finset.prod_nonneg (fun n _ => (hpos_fac n).le))
  have htprod_pos : 0 < ∏' n : ℕ, (1 - t ^ (n + 1)) :=
    lt_of_le_of_ne htprod_nonneg htprod_ne.symm
  have hprod_ge : ∀ N : ℕ, (∏' n : ℕ, (1 - t ^ (n + 1))) ≤ ∏ n ∈ Finset.range N, (1 - t ^ (n + 1)) :=
    fun N => le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun M hM => hanti hM⟩)
  refine summable_of_sum_le (c := (∏' n : ℕ, (1 - t ^ (n + 1)))⁻¹)
    (fun r => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 r)) (fun F => ?_)
  set N : ℕ := F.sup id
  have hN : ∀ r ∈ F, part r = partBound N r := fun r hr =>
    (partBound_eq_part (Finset.le_sup (f := id) hr)).symm
  obtain ⟨hsumN_C, htsumN_C⟩ := summable_and_tsum_partBound N htC
  have hsumN_R : Summable (fun r : ℕ => (partBound N r : ℝ) * t ^ r) := by
    refine hsumN_C.congr (fun r => ?_)
    simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  have htsumN_R : (∑' r : ℕ, (partBound N r : ℝ) * t ^ r) =
      ∏ n ∈ Finset.range N, (1 - t ^ (n + 1))⁻¹ := by
    have hcast : ((∑' r : ℕ, (partBound N r : ℝ) * t ^ r : ℝ) : ℂ) =
        ∑' r : ℕ, (partBound N r : ℂ) * (t : ℂ) ^ r := by
      rw [Complex.ofReal_tsum]
      congr 1; ext r; push_cast; rfl
    have hprod_cast : ((∏ n ∈ Finset.range N, (1 - t ^ (n + 1))⁻¹ : ℝ) : ℂ) =
        ∏ n ∈ Finset.range N, (1 - (t : ℂ) ^ (n + 1))⁻¹ := by
      push_cast; rfl
    exact Complex.ofReal_injective (by rw [hcast, htsumN_C, hprod_cast])
  calc
    ∑ r ∈ F, (part r : ℝ) * t ^ r
        = ∑ r ∈ F, (partBound N r : ℝ) * t ^ r :=
          Finset.sum_congr rfl (fun r hr => by rw [hN r hr])
    _ ≤ ∑' r : ℕ, (partBound N r : ℝ) * t ^ r :=
          hsumN_R.sum_le_tsum F (fun r _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 r))
    _ = ∏ n ∈ Finset.range N, (1 - t ^ (n + 1))⁻¹ := htsumN_R
    _ = (∏ n ∈ Finset.range N, (1 - t ^ (n + 1)))⁻¹ :=
          Finset.prod_inv_distrib (fun n => 1 - t ^ (n + 1))
    _ ≤ (∏' n : ℕ, (1 - t ^ (n + 1)))⁻¹ :=
          inv_anti₀ htprod_pos (hprod_ge N)

private lemma inv_tprod_one_sub_pow_eq_tsum_part {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ = ∑' r : ℕ, (part r : ℂ) * q ^ r := by
  have hmult : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := ModularForm.multipliable_one_sub_pow hq
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    have hsum : Summable (fun n : ℕ => ‖-q ^ (n + 1)‖) := by
      simpa [norm_neg, norm_pow] using
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hfac : ∀ n : ℕ, 1 + -q ^ (n + 1) ≠ 0 := by
      intro n h0
      have h1 : q ^ (n + 1) = 1 := by linear_combination -h0
      have hnorm : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      rw [h1, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hfac hsum
  have htend_prod : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))⁻¹)
      atTop (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹) := by
    have h1 := hmult.hasProd.tendsto_prod_nat.inv₀ hne
    simpa [Finset.prod_inv_distrib] using h1
  have htend_tsum : Tendsto (fun N : ℕ => ∑' r : ℕ, (partBound N r : ℂ) * q ^ r)
      atTop (𝓝 (∑' r : ℕ, (part r : ℂ) * q ^ r)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_part_mul_norm_pow hq) (fun r => ?_)
      (Eventually.of_forall (fun N r => ?_))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop r] with N hN
      rw [partBound_eq_part hN]
    · simp only [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (partBound_le_part N r)) (pow_nonneg (norm_nonneg q) r)
  have heq : (fun N : ℕ => ∑' r : ℕ, (partBound N r : ℂ) * q ^ r) =
      (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))⁻¹) := by
    ext N
    exact (summable_and_tsum_partBound N hq).2
  rw [heq] at htend_tsum
  exact tendsto_nhds_unique htend_prod htend_tsum

private noncomputable def invEtaTerm (τ : ℂ) (r : ℕ) : ℂ :=
  (part r : ℂ) * Complex.exp (2 * Real.pi * I * ((r : ℝ) - 1 / 24 : ℝ) * τ)

private lemma norm_exp_two_pi_I_mul_real (c : ℝ) (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * (c : ℂ) * τ)‖ = Real.exp (-2 * Real.pi * c * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]

private lemma norm_cexp_two_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * I * τ)‖ < 1 := by
  have h1 := norm_exp_two_pi_I_mul_real 1 τ
  simp only [Complex.ofReal_one, mul_one] at h1
  rw [h1]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private lemma summable_norm_invEtaTerm {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun r : ℕ => ‖invEtaTerm τ r‖) := by
  set q : ℂ := Complex.exp (2 * Real.pi * I * τ)
  have hq : ‖q‖ < 1 := norm_cexp_two_pi_I_lt_one hτ
  have hbase : Summable (fun r : ℕ => (part r : ℝ) * ‖q‖ ^ r) := summable_part_mul_norm_pow hq
  refine (hbase.mul_right (Real.exp (2 * Real.pi * (1 / 24 : ℝ) * τ.im))).congr (fun r => ?_)
  rw [invEtaTerm, norm_mul, Complex.norm_natCast, norm_exp_two_pi_I_mul_real]
  have hqnorm : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    have h1 := norm_exp_two_pi_I_mul_real 1 τ
    simpa [q] using h1
  rw [hqnorm, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma inv_eta_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    (ModularForm.eta τ)⁻¹ = ∑' r : ℕ, invEtaTerm τ r := by
  set q : ℂ := Complex.exp (2 * Real.pi * I * τ)
  have hq : ‖q‖ < 1 := norm_cexp_two_pi_I_lt_one hτ
  have heta : ModularForm.eta τ =
      Complex.exp (2 * Real.pi * I * (1 / 24 : ℝ) * τ) * ∏' n : ℕ, (1 - q ^ (n + 1)) := by
    rw [ModularForm.eta]
    congr 1
    · rw [Function.Periodic.qParam]
      congr 1
      push_cast
      ring
    · congr 1
      ext n
      rw [ModularForm.eta_q_eq_pow]
  rw [heta, mul_inv, inv_tprod_one_sub_pow_eq_tsum_part hq, ← Complex.exp_neg, ← tsum_mul_left]
  congr 1
  ext r
  rw [invEtaTerm, ← Complex.exp_nat_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### Section 2: Free-boson lattice theta function at R^2 = sqrt 2 and S/T invariance -/

private noncomputable def s2 : ℝ := Real.sqrt 2

private lemma s2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)

private lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private noncomputable def hL (m w : ℤ) : ℝ :=
  ((m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2) * s2 / 8 + (m : ℝ) * (w : ℝ) / 2

private noncomputable def hR (m w : ℤ) : ℝ :=
  ((m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2) * s2 / 8 - (m : ℝ) * (w : ℝ) / 2

private lemma hL_eq_sq (m w : ℤ) :
    hL m w = (s2 * (m : ℝ) + 2 * (w : ℝ)) ^ 2 / (8 * s2) := by
  have hs2 : s2 ≠ 0 := s2_pos.ne'
  have hsq : s2 ^ 2 = 2 := s2_sq
  rw [hL]
  field_simp [hs2]
  nlinarith [hsq]

private lemma hR_eq_sq (m w : ℤ) :
    hR m w = (s2 * (m : ℝ) - 2 * (w : ℝ)) ^ 2 / (8 * s2) := by
  have hs2 : s2 ≠ 0 := s2_pos.ne'
  have hsq : s2 ^ 2 = 2 := s2_sq
  rw [hR]
  field_simp [hs2]
  nlinarith [hsq]

private lemma hL_nonneg (m w : ℤ) : 0 ≤ hL m w := by
  rw [hL_eq_sq]
  exact div_nonneg (sq_nonneg _) (by linarith [s2_pos])

private lemma hR_nonneg (m w : ℤ) : 0 ≤ hR m w := by
  rw [hR_eq_sq]
  exact div_nonneg (sq_nonneg _) (by linarith [s2_pos])

private lemma hL_add_hR (m w : ℤ) :
    hL m w + hR m w = ((m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2) * s2 / 4 := by
  rw [hL, hR]; ring

private lemma hL_sub_hR (m w : ℤ) :
    hL m w - hR m w = (m : ℝ) * (w : ℝ) := by
  rw [hL, hR]; ring

private lemma hL_zero_zero : hL 0 0 = 0 := by simp [hL]

private lemma hR_zero_zero : hR 0 0 = 0 := by simp [hR]

private lemma eq_zero_of_hL_add_hR_eq_zero {m w : ℤ} (h : hL m w + hR m w = 0) :
    m = 0 ∧ w = 0 := by
  rw [hL_add_hR] at h
  have h1 : (m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2 = 0 := by
    have hs2 : s2 ≠ 0 := s2_pos.ne'
    have hmul : ((m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2) * s2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hs2
  have hm : (m : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (w : ℝ)]
  have hw : (w : ℝ) = 0 := by nlinarith [sq_nonneg (m : ℝ), sq_nonneg (w : ℝ)]
  exact ⟨Int.cast_eq_zero.mp hm, Int.cast_eq_zero.mp hw⟩

private noncomputable def thetaTerm (τ τ' : ℂ) (mw : ℤ × ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (hL mw.1 mw.2 : ℂ) * τ) *
    Complex.exp (2 * Real.pi * I * (hR mw.1 mw.2 : ℂ) * τ')

private noncomputable def Theta (τ τ' : ℂ) : ℂ :=
  ∑' mw : ℤ × ℤ, thetaTerm τ τ' mw

private noncomputable def Zbos (τ τ' : ℂ) : ℂ :=
  Theta τ τ' / (ModularForm.eta τ * ModularForm.eta τ')

private lemma norm_thetaTerm (τ τ' : ℂ) (mw : ℤ × ℤ) :
    ‖thetaTerm τ τ' mw‖ = Real.exp (-2 * Real.pi * (hL mw.1 mw.2 * τ.im + hR mw.1 mw.2 * τ'.im)) := by
  rw [thetaTerm, norm_mul, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, ← Real.exp_add]
  congr 1
  ring

private lemma summable_exp_neg_mul_int_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℤ => Real.exp (-α * (n : ℝ) ^ 2)) := by
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun n : ℕ => (Real.exp (-α)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) hlt
  have hint : Summable (fun n : ℤ => (Real.exp (-α)) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hnat, by simpa using hnat⟩
  refine hint.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hsq : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | ofNat k =>
      change (k : ℝ) ≤ ((k : ℤ) : ℝ) ^ 2
      rw [Int.cast_natCast, sq]
      exact_mod_cast Nat.le_mul_self k
    | negSucc k =>
      simp only [Int.natAbs_negSucc, Int.cast_negSucc]
      rw [neg_sq, sq]
      exact_mod_cast Nat.le_mul_self (k + 1)
  nlinarith

private lemma norm_thetaTerm_le_of_im_ge {c : ℝ} (hc : 0 < c) {τ τ' : ℂ}
    (hτ : c ≤ τ.im) (hτ' : c ≤ τ'.im) (mw : ℤ × ℤ) :
    ‖thetaTerm τ τ' mw‖ ≤
      Real.exp (-(Real.pi * c * s2 / 2) * (mw.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi * c * s2 / 2) * (mw.2 : ℝ) ^ 2) := by
  rw [norm_thetaTerm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : c * (hL mw.1 mw.2 + hR mw.1 mw.2) ≤ hL mw.1 mw.2 * τ.im + hR mw.1 mw.2 * τ'.im := by
    nlinarith [hL_nonneg mw.1 mw.2, hR_nonneg mw.1 mw.2]
  have h2 : c * (hL mw.1 mw.2 + hR mw.1 mw.2) =
      c * s2 / 4 * (mw.1 : ℝ) ^ 2 + c * s2 / 2 * (mw.2 : ℝ) ^ 2 := by
    rw [hL_add_hR]; ring
  have h3 : c * s2 / 4 * (mw.1 : ℝ) ^ 2 + c * s2 / 4 * (mw.2 : ℝ) ^ 2 ≤
      c * s2 / 4 * (mw.1 : ℝ) ^ 2 + c * s2 / 2 * (mw.2 : ℝ) ^ 2 := by
    have : 0 ≤ c * s2 * (mw.2 : ℝ) ^ 2 := by have := s2_pos; positivity
    linarith
  nlinarith [Real.pi_pos]

private lemma summable_norm_thetaTerm {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    Summable (fun mw : ℤ × ℤ => ‖thetaTerm τ τ' mw‖) := by
  set c : ℝ := min τ.im τ'.im
  have hc : 0 < c := lt_min hτ hτ'
  have hα : 0 < Real.pi * c * s2 / 2 := by
    have := Real.pi_pos; have := s2_pos; positivity
  have hdom : Summable (fun mw : ℤ × ℤ =>
      Real.exp (-(Real.pi * c * s2 / 2) * (mw.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi * c * s2 / 2) * (mw.2 : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq hα).mul_of_nonneg (summable_exp_neg_mul_int_sq hα)
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  exact hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun mw => norm_thetaTerm_le_of_im_ge hc (min_le_left _ _) (min_le_right _ _) mw)

private lemma Theta_T_inv (τ τ' : ℂ) : Theta (τ + 1) (τ' - 1) = Theta τ τ' := by
  rw [Theta, Theta]
  congr 1
  ext mw
  rw [thetaTerm, thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
  have hdiff : (2 * Real.pi * I * (hL mw.1 mw.2 : ℂ) * (τ + 1) +
      2 * Real.pi * I * (hR mw.1 mw.2 : ℂ) * (τ' - 1)) =
      (2 * Real.pi * I * (hL mw.1 mw.2 : ℂ) * τ +
        2 * Real.pi * I * (hR mw.1 mw.2 : ℂ) * τ') +
      ((mw.1 * mw.2 : ℤ) : ℂ) * (2 * Real.pi * I) := by
    have hsub : (hL mw.1 mw.2 : ℂ) - (hR mw.1 mw.2 : ℂ) = ((mw.1 * mw.2 : ℤ) : ℂ) := by
      have h := hL_sub_hR mw.1 mw.2
      exact_mod_cast h
    linear_combination 2 * Real.pi * I * hsub
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eta_T_mul_T_inv (τ τ' : ℂ) :
    ModularForm.eta (τ + 1) * ModularForm.eta (τ' - 1) =
      ModularForm.eta τ * ModularForm.eta τ' := by
  simp only [ModularForm.eta]
  have hq1 : ∀ n : ℕ, ModularForm.eta_q n (τ + 1) = ModularForm.eta_q n τ := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h : 2 * Real.pi * I * ((n : ℂ) + 1) * (τ + 1) =
        2 * Real.pi * I * ((n : ℂ) + 1) * τ + ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hq2 : ∀ n : ℕ, ModularForm.eta_q n (τ' - 1) = ModularForm.eta_q n τ' := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h : 2 * Real.pi * I * ((n : ℂ) + 1) * (τ' - 1) =
        2 * Real.pi * I * ((n : ℂ) + 1) * τ' + -(((n + 1 : ℕ) : ℂ) * (2 * Real.pi * I)) := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one]
  simp_rw [hq1, hq2]
  have hpre : Function.Periodic.qParam 24 (τ + 1) * Function.Periodic.qParam 24 (τ' - 1) =
      Function.Periodic.qParam 24 τ * Function.Periodic.qParam 24 τ' := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    ring
  calc
    Function.Periodic.qParam 24 (τ + 1) * (∏' n, (1 - ModularForm.eta_q n τ)) *
        (Function.Periodic.qParam 24 (τ' - 1) * (∏' n, (1 - ModularForm.eta_q n τ')))
        = (Function.Periodic.qParam 24 (τ + 1) * Function.Periodic.qParam 24 (τ' - 1)) *
          ((∏' n, (1 - ModularForm.eta_q n τ)) * (∏' n, (1 - ModularForm.eta_q n τ'))) := by ring
    _ = (Function.Periodic.qParam 24 τ * Function.Periodic.qParam 24 τ') *
          ((∏' n, (1 - ModularForm.eta_q n τ)) * (∏' n, (1 - ModularForm.eta_q n τ'))) := by rw [hpre]
    _ = Function.Periodic.qParam 24 τ * (∏' n, (1 - ModularForm.eta_q n τ)) *
        (Function.Periodic.qParam 24 τ' * (∏' n, (1 - ModularForm.eta_q n τ'))) := by ring

private lemma Zbos_T_inv (τ τ' : ℂ) : Zbos (τ + 1) (τ' - 1) = Zbos τ τ' := by
  rw [Zbos, Zbos, Theta_T_inv, eta_T_mul_T_inv]

private lemma cpow_half_ofReal_pos {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt r : ℂ) := by
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hr.le]

private lemma theta_S_alg1 {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') (w k : ℤ) :
    -(Real.pi : ℂ) * (((y + y') / 2 : ℝ) * (s2 : ℂ)) * (w : ℂ) ^ 2 +
      -(Real.pi : ℂ) / (((y + y') / 2 * s2 / 2 : ℝ) : ℂ) *
        ((k : ℂ) + I * (-(((y - y') / 2 : ℝ) : ℂ) * (w : ℂ))) ^ 2 =
    -(Real.pi : ℂ) * ((2 * y * y' / (((y + y') / 2) * s2) : ℝ) : ℂ) * (w : ℂ) ^ 2 +
      2 * Real.pi * (2 * I * (((y - y') / 2 : ℝ) : ℂ) * (k : ℂ) / ((((y + y') / 2 : ℝ) : ℂ) * (s2 : ℂ))) * (w : ℂ) -
      (Real.pi : ℂ) * (2 / ((((y + y') / 2 : ℝ) : ℂ) * (s2 : ℂ))) * (k : ℂ) ^ 2 := by
  have hS_ne : ((y : ℂ) + (y' : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < y + y' := by linarith
    exact_mod_cast this.ne'
  have hs2_C : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s2_pos.ne'
  have hsq2_C : (s2 : ℂ) ^ 2 = 2 := by exact_mod_cast s2_sq
  push_cast
  field_simp [hS_ne, hs2_C]
  ring_nf
  rw [hsq2_C, Complex.I_sq]
  ring

private lemma theta_S_alg2 {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') (k l : ℤ) :
    -(Real.pi : ℂ) * (2 / ((((y + y') / 2 : ℝ) : ℂ) * (s2 : ℂ))) * (k : ℂ) ^ 2 +
      -(Real.pi : ℂ) / ((2 * y * y' / (((y + y') / 2) * s2) : ℝ) : ℂ) *
        ((l : ℂ) + I * (2 * I * (((y - y') / 2 : ℝ) : ℂ) * (k : ℂ) /
          ((((y + y') / 2 : ℝ) : ℂ) * (s2 : ℂ)))) ^ 2 =
    2 * Real.pi * I * (hL l k : ℂ) * (I / (y : ℂ)) +
      2 * Real.pi * I * (hR l k : ℂ) * (I / (y' : ℂ)) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hy'_ne : (y' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy'.ne'
  have hS_ne : ((y : ℂ) + (y' : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < y + y' := by linarith
    exact_mod_cast this.ne'
  have hs2_C : (s2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s2_pos.ne'
  have hsq2_C : (s2 : ℂ) ^ 2 = 2 := by exact_mod_cast s2_sq
  simp only [hL, hR]
  push_cast
  field_simp [hy_ne, hy'_ne, hS_ne, hs2_C]
  ring_nf
  rw [hsq2_C, Complex.I_sq, Complex.I_pow_four]
  ring

private noncomputable def F_mid (y y' : ℝ) (wk : ℤ × ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((2 * y * y' / (((y + y') / 2) * s2) : ℝ) : ℂ) * (wk.1 : ℂ) ^ 2 +
    2 * Real.pi * (2 * I * (((y - y') / 2 : ℝ) : ℂ) * (wk.2 : ℂ) /
      ((((y + y') / 2 : ℝ) : ℂ) * (s2 : ℂ))) * (wk.1 : ℂ) -
    (Real.pi : ℂ) * (2 / ((((y + y') / 2 : ℝ) : ℂ) * (s2 : ℂ))) * (wk.2 : ℂ) ^ 2)

private lemma summable_F_mid {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Summable (F_mid y y') := by
  set S : ℝ := (y + y') / 2
  set D : ℝ := (y - y') / 2
  have hS : 0 < S := by simp only [S]; linarith
  set a2 : ℝ := 2 * y * y' / (S * s2)
  have ha2 : 0 < a2 := by simp only [a2]; have := s2_pos; positivity
  have hF_norm : ∀ wk : ℤ × ℤ, ‖F_mid y y' wk‖ =
      Real.exp (-(Real.pi * a2) * (wk.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi * (2 / (S * s2))) * (wk.2 : ℝ) ^ 2) := by
    intro wk
    change ‖Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (wk.1 : ℂ) ^ 2 +
      2 * Real.pi * (2 * I * (D : ℂ) * (wk.2 : ℂ) / ((S : ℂ) * (s2 : ℂ))) * (wk.1 : ℂ) -
      (Real.pi : ℂ) * (2 / ((S : ℂ) * (s2 : ℂ))) * (wk.2 : ℂ) ^ 2)‖ = _
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre_imag : (2 * (Real.pi : ℂ) * (2 * I * (D : ℂ) * (wk.2 : ℂ) / ((S : ℂ) * (s2 : ℂ))) *
        (wk.1 : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * (2 * I * (D : ℂ) * (wk.2 : ℂ) / ((S : ℂ) * (s2 : ℂ))) * (wk.1 : ℂ) =
          (((4 * Real.pi * D * (wk.2 : ℝ) * (wk.1 : ℝ) / (S * s2)) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simp only [Complex.sub_re, Complex.add_re, hre_imag, add_zero]
    have h1 : (-(Real.pi : ℂ) * (a2 : ℂ) * (wk.1 : ℂ) ^ 2).re = -(Real.pi * a2) * (wk.1 : ℝ) ^ 2 := by
      have : -(Real.pi : ℂ) * (a2 : ℂ) * (wk.1 : ℂ) ^ 2 = ((-(Real.pi * a2) * (wk.1 : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have h2 : ((Real.pi : ℂ) * (2 / ((S : ℂ) * (s2 : ℂ))) * (wk.2 : ℂ) ^ 2).re =
        Real.pi * (2 / (S * s2)) * (wk.2 : ℝ) ^ 2 := by
      have : (Real.pi : ℂ) * (2 / ((S : ℂ) * (s2 : ℂ))) * (wk.2 : ℂ) ^ 2 =
          ((Real.pi * (2 / (S * s2)) * (wk.2 : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [h1, h2]; ring
  have hα1 : 0 < Real.pi * a2 := mul_pos Real.pi_pos ha2
  have hα2 : 0 < Real.pi * (2 / (S * s2)) := by
    have := Real.pi_pos; have := s2_pos; positivity
  have hdom : Summable (fun wk : ℤ × ℤ => ‖F_mid y y' wk‖) := by
    simp_rw [hF_norm]
    exact (summable_exp_neg_mul_int_sq hα1).mul_of_nonneg (summable_exp_neg_mul_int_sq hα2)
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  exact hdom.of_norm

private lemma Theta_S_step1 {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Theta (I * (y : ℂ)) (I * (y' : ℂ)) =
      (1 / (Real.sqrt (((y + y') / 2) * s2 / 2) : ℂ)) * ∑' k : ℤ, ∑' w : ℤ, F_mid y y' (w, k) := by
  set S : ℝ := (y + y') / 2
  set D : ℝ := (y - y') / 2
  have hS : 0 < S := by simp only [S]; linarith
  set a1 : ℝ := S * s2 / 2
  have ha1 : 0 < a1 := by simp only [a1]; have := s2_pos; positivity
  have hsum_orig : Summable (thetaTerm (I * (y : ℂ)) (I * (y' : ℂ))) :=
    (summable_norm_thetaTerm (by simp [hy]) (by simp [hy'])).of_norm
  have hTheta1 : Theta (I * (y : ℂ)) (I * (y' : ℂ)) =
      ∑' w : ℤ, ∑' m : ℤ, thetaTerm (I * (y : ℂ)) (I * (y' : ℂ)) (m, w) := by
    rw [Theta, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
    simp only [Equiv.prodComm_apply]
    have hsw : Summable (fun wm : ℤ × ℤ => thetaTerm (I * (y : ℂ)) (I * (y' : ℂ)) (wm.2, wm.1)) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsum_orig
    exact hsw.tsum_prod' (fun w => hsw.comp_injective (fun a b h => by simpa using h))
  have hinner1 : ∀ w : ℤ,
      (∑' m : ℤ, thetaTerm (I * (y : ℂ)) (I * (y' : ℂ)) (m, w)) =
      (1 / (Real.sqrt a1 : ℂ)) * ∑' k : ℤ, F_mid y y' (w, k) := by
    intro w
    have hsplit : ∀ m : ℤ, thetaTerm (I * (y : ℂ)) (I * (y' : ℂ)) (m, w) =
        Complex.exp (-(Real.pi : ℂ) * ((S : ℂ) * (s2 : ℂ)) * (w : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * (a1 : ℂ) * (m : ℂ) ^ 2 +
            2 * Real.pi * (-(D : ℂ) * (w : ℂ)) * (m : ℂ)) := by
      intro m
      rw [thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [hL, hR, a1, S, D]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [hsplit, tsum_mul_left]
    have hpois1 := Complex.tsum_exp_neg_quadratic (a := (a1 : ℂ)) (by simpa using ha1) (-(D : ℂ) * (w : ℂ))
    rw [hpois1, cpow_half_ofReal_pos ha1, mul_left_comm, ← tsum_mul_left]
    congr 1; congr 1; ext k
    rw [← Complex.exp_add]
    dsimp only [F_mid]
    congr 1
    exact theta_S_alg1 hy hy' w k
  have hF := summable_F_mid hy hy'
  rw [hTheta1]
  simp_rw [hinner1]
  rw [tsum_mul_left]
  congr 1
  rw [← hF.tsum_prod' (fun w => hF.comp_injective (fun a b h => by simpa using h)),
    ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  simp only [Equiv.prodComm_apply]
  have hFsw : Summable (fun kw : ℤ × ℤ => F_mid y y' (kw.2, kw.1)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hF
  exact hFsw.tsum_prod' (fun k => hFsw.comp_injective (fun a b h => by simpa using h))

private lemma Theta_S_step2 {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') (k : ℤ) :
    (∑' w : ℤ, F_mid y y' (w, k)) =
      (1 / (Real.sqrt (2 * y * y' / (((y + y') / 2) * s2)) : ℂ)) *
        ∑' l : ℤ, thetaTerm (I / (y : ℂ)) (I / (y' : ℂ)) (l, k) := by
  set S : ℝ := (y + y') / 2
  set D : ℝ := (y - y') / 2
  have hS : 0 < S := by simp only [S]; linarith
  set a2 : ℝ := 2 * y * y' / (S * s2)
  have ha2 : 0 < a2 := by simp only [a2]; have := s2_pos; positivity
  have hsplit : ∀ w : ℤ, F_mid y y' (w, k) =
      Complex.exp (-(Real.pi : ℂ) * (2 / ((S : ℂ) * (s2 : ℂ))) * (k : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (a2 : ℂ) * (w : ℂ) ^ 2 +
          2 * Real.pi * (2 * I * (D : ℂ) * (k : ℂ) / ((S : ℂ) * (s2 : ℂ))) * (w : ℂ)) := by
    intro w
    dsimp only [F_mid]
    rw [← Complex.exp_add]
    congr 1; ring
  simp_rw [hsplit, tsum_mul_left]
  have hpois2 := Complex.tsum_exp_neg_quadratic (a := (a2 : ℂ)) (by simpa using ha2)
    (2 * I * (D : ℂ) * (k : ℂ) / ((S : ℂ) * (s2 : ℂ)))
  rw [hpois2, cpow_half_ofReal_pos ha2, mul_left_comm, ← tsum_mul_left]
  congr 1; congr 1; ext l
  rw [thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  exact theta_S_alg2 hy hy' k l

private lemma Theta_S_imag {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Theta (I / (y : ℂ)) (I / (y' : ℂ)) =
      (Real.sqrt y : ℂ) * (Real.sqrt y' : ℂ) * Theta (I * (y : ℂ)) (I * (y' : ℂ)) := by
  set S : ℝ := (y + y') / 2
  have hS : 0 < S := by simp only [S]; linarith
  set a1 : ℝ := S * s2 / 2
  have ha1 : 0 < a1 := by simp only [a1]; have := s2_pos; positivity
  set a2 : ℝ := 2 * y * y' / (S * s2)
  have ha2 : 0 < a2 := by simp only [a2]; have := s2_pos; positivity
  rw [Theta_S_step1 hy hy']
  simp_rw [Theta_S_step2 hy hy']
  rw [tsum_mul_left]
  have hsum_inv : Summable (thetaTerm (I / (y : ℂ)) (I / (y' : ℂ))) := by
    have h1 : 0 < (I / (y : ℂ)).im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      simpa using inv_pos.mpr hy
    have h2 : 0 < (I / (y' : ℂ)).im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      simpa using inv_pos.mpr hy'
    exact (summable_norm_thetaTerm h1 h2).of_norm
  have hTheta_inv : (∑' k : ℤ, ∑' l : ℤ, thetaTerm (I / (y : ℂ)) (I / (y' : ℂ)) (l, k)) =
      Theta (I / (y : ℂ)) (I / (y' : ℂ)) := by
    have hsw : Summable (fun kl : ℤ × ℤ => thetaTerm (I / (y : ℂ)) (I / (y' : ℂ)) (kl.2, kl.1)) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsum_inv
    rw [← hsw.tsum_prod' (fun k => hsw.comp_injective (fun a b h => by simpa using h)), Theta]
    exact (Equiv.prodComm ℤ ℤ).tsum_eq (thetaTerm (I / (y : ℂ)) (I / (y' : ℂ)))
  rw [hTheta_inv]
  have ha1a2 : Real.sqrt a1 * Real.sqrt a2 = Real.sqrt y * Real.sqrt y' := by
    rw [← Real.sqrt_mul ha1.le, ← Real.sqrt_mul hy.le]
    congr 1
    simp only [a1, a2]
    field_simp [hS.ne', s2_pos.ne']
  have hprod_C : (Real.sqrt a1 : ℂ) * (Real.sqrt a2 : ℂ) = (Real.sqrt y : ℂ) * (Real.sqrt y' : ℂ) := by
    exact_mod_cast ha1a2
  have ha1_ne : (Real.sqrt a1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha1).ne'
  have ha2_ne : (Real.sqrt a2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha2).ne'
  calc
    Theta (I / (y : ℂ)) (I / (y' : ℂ))
        = ((Real.sqrt a1 : ℂ) * (Real.sqrt a2 : ℂ)) *
          ((1 / (Real.sqrt a1 : ℂ)) * ((1 / (Real.sqrt a2 : ℂ)) * Theta (I / (y : ℂ)) (I / (y' : ℂ)))) := by
          field_simp [ha1_ne, ha2_ne]
    _ = (Real.sqrt y : ℂ) * (Real.sqrt y' : ℂ) *
          ((1 / (Real.sqrt a1 : ℂ)) * ((1 / (Real.sqrt a2 : ℂ)) * Theta (I / (y : ℂ)) (I / (y' : ℂ)))) := by
          rw [hprod_C]

private lemma csqrt_I_mul_pos {y : ℝ} (hy : 0 < y) :
    Complex.sqrt (I * (y : ℂ)) = (Real.sqrt y : ℂ) * Complex.sqrt I := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖I * (y : ℂ)‖ = y := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hre : (I * (y : ℂ)).re = 0 := by simp
  have him : (I * (y : ℂ)).im = y := by simp
  rw [hnorm, hre, him]
  simp only [Complex.norm_I, Complex.I_re, Complex.I_im, add_zero, sub_zero,
    zero_le_one, hy.le, ↓reduceIte, one_mul]
  have h1 : Real.sqrt (y / 2) = Real.sqrt y * Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_mul hy.le]
    congr 1; ring
  rw [h1]
  push_cast
  ring

private lemma eta_S_imag {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (I / (y : ℂ)) = (Real.sqrt y : ℂ) * ModularForm.eta (I * (y : ℂ)) := by
  have hmem : I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (I * (y : ℂ)).im
    simpa using hy
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hmem
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have harg : -1 / (I * (y : ℂ)) = I / (y : ℂ) := by
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp [Complex.I_ne_zero, hy_ne]
    rw [Complex.I_sq]
  rw [harg, csqrt_I_mul_pos hy] at h
  have hsqrtI_ne : Complex.sqrt I ≠ 0 := by
    intro h0
    have := congrArg (· ^ 2) h0
    rw [zero_pow (by norm_num)] at this
    rw [Complex.sqrt, ← Complex.cpow_nat_mul] at this
    norm_num at this
  rw [h]
  field_simp [hsqrtI_ne]

private lemma Zbos_S_imag {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Zbos (-1 / (I * (y : ℂ))) (-1 / (I * (y' : ℂ))) = Zbos (I * (y : ℂ)) (I * (y' : ℂ)) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hy'_ne : (y' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy'.ne'
  have harg1 : -1 / (I * (y : ℂ)) = I / (y : ℂ) := by
    field_simp [Complex.I_ne_zero, hy_ne]; rw [Complex.I_sq]
  have harg2 : -1 / (I * (y' : ℂ)) = I / (y' : ℂ) := by
    field_simp [Complex.I_ne_zero, hy'_ne]; rw [Complex.I_sq]
  rw [Zbos, Zbos, harg1, harg2, Theta_S_imag hy hy', eta_S_imag hy, eta_S_imag hy']
  have hsy : (Real.sqrt y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  have hsy' : (Real.sqrt y' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy').ne'
  have he1 : ModularForm.eta (I * (y : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using hy)
  have he2 : ModularForm.eta (I * (y' : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using hy')
  field_simp [hsy, hsy', he1, he2]

private lemma differentiableOn_Theta_left {τ' : ℂ} (hτ' : 0 < τ'.im) :
    DifferentiableOn ℂ (fun τ => Theta τ τ') UpperHalfPlane.upperHalfPlaneSet := by
  intro τ hτ
  have hτ_pos : 0 < τ.im := hτ
  set c : ℝ := min (τ.im / 2) τ'.im
  have hc : 0 < c := lt_min (half_pos hτ_pos) hτ'
  set U : Set ℂ := {w : ℂ | c < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : τ ∈ U := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hτ_pos)
  have hα : 0 < Real.pi * c * s2 / 2 := by
    have := Real.pi_pos; have := s2_pos; positivity
  have hu : Summable (fun mw : ℤ × ℤ =>
      Real.exp (-(Real.pi * c * s2 / 2) * (mw.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi * c * s2 / 2) * (mw.2 : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq hα).mul_of_nonneg (summable_exp_neg_mul_int_sq hα)
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hdiffU : DifferentiableOn ℂ (fun w => Theta w τ') U := by
    refine differentiableOn_tsum_of_summable_norm hu (fun mw => ?_) hU_open (fun mw w hw => ?_)
    · unfold thetaTerm
      fun_prop
    · exact norm_thetaTerm_le_of_im_ge hc (le_of_lt hw) (min_le_right _ _) mw
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hτU)).differentiableWithinAt

private lemma differentiableOn_Theta_right {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (fun τ' => Theta τ τ') UpperHalfPlane.upperHalfPlaneSet := by
  intro τ' hτ'
  have hτ'_pos : 0 < τ'.im := hτ'
  set c : ℝ := min τ.im (τ'.im / 2)
  have hc : 0 < c := lt_min hτ (half_pos hτ'_pos)
  set U : Set ℂ := {w : ℂ | c < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτ'U : τ' ∈ U := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hτ'_pos)
  have hα : 0 < Real.pi * c * s2 / 2 := by
    have := Real.pi_pos; have := s2_pos; positivity
  have hu : Summable (fun mw : ℤ × ℤ =>
      Real.exp (-(Real.pi * c * s2 / 2) * (mw.1 : ℝ) ^ 2) *
        Real.exp (-(Real.pi * c * s2 / 2) * (mw.2 : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq hα).mul_of_nonneg (summable_exp_neg_mul_int_sq hα)
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have hdiffU : DifferentiableOn ℂ (fun w => Theta τ w) U := by
    refine differentiableOn_tsum_of_summable_norm hu (fun mw => ?_) hU_open (fun mw w hw => ?_)
    · unfold thetaTerm
      fun_prop
    · exact norm_thetaTerm_le_of_im_ge hc (min_le_left _ _) (le_of_lt hw) mw
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hτ'U)).differentiableWithinAt

private lemma neg_one_div_mem_uhp {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    -1 / z ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (-1 / z).im
  have hz_pos : 0 < z.im := hz
  have hne : z ≠ 0 := fun h0 => by simp [h0] at hz_pos
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz_pos (Complex.normSq_pos.mpr hne)

private lemma frequently_eq_at_I_of_imag {f g : ℂ → ℂ}
    (h : ∀ y : ℝ, 0 < y → f (I * (y : ℂ)) = g (I * (y : ℂ))) :
    ∃ᶠ z in 𝓝[≠] (I : ℂ), f z = g z := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  rcases hU with ⟨V, hV_open, hIV, hVU⟩
  rcases Metric.isOpen_iff.mp hV_open I hIV with ⟨ε, hε, hball⟩
  set y : ℝ := 1 + ε / 2
  have hy : 0 < y := by simp only [y]; linarith
  refine ⟨I * (y : ℂ), hVU ⟨hball ?_, ?_⟩, h y hy⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : I * (y : ℂ) - I = I * ((ε / 2 : ℝ) : ℂ) := by
      simp only [y]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  · intro heq
    have := congrArg Complex.im heq
    simp [y] at this
    linarith

private lemma analyticOnNhd_Zbos_left {τ' : ℂ} (hτ' : 0 < τ'.im) :
    AnalyticOnNhd ℂ (fun τ => Zbos τ τ') UpperHalfPlane.upperHalfPlaneSet := by
  refine DifferentiableOn.analyticOnNhd ?_ UpperHalfPlane.isOpen_upperHalfPlaneSet
  intro τ hτ
  have h1 : DifferentiableWithinAt ℂ (fun w => Theta w τ') UpperHalfPlane.upperHalfPlaneSet τ :=
    differentiableOn_Theta_left hτ' τ hτ
  have h2 : DifferentiableWithinAt ℂ (fun w => ModularForm.eta w * ModularForm.eta τ')
      UpperHalfPlane.upperHalfPlaneSet τ :=
    ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ).differentiableWithinAt).mul_const _
  have hne : ModularForm.eta τ * ModularForm.eta τ' ≠ 0 :=
    mul_ne_zero (ModularForm.eta_ne_zero hτ) (ModularForm.eta_ne_zero hτ')
  exact h1.div h2 hne

private lemma analyticOnNhd_Zbos_right {τ : ℂ} (hτ : 0 < τ.im) :
    AnalyticOnNhd ℂ (fun τ' => Zbos τ τ') UpperHalfPlane.upperHalfPlaneSet := by
  refine DifferentiableOn.analyticOnNhd ?_ UpperHalfPlane.isOpen_upperHalfPlaneSet
  intro τ' hτ'
  have h1 : DifferentiableWithinAt ℂ (fun w => Theta τ w) UpperHalfPlane.upperHalfPlaneSet τ' :=
    differentiableOn_Theta_right hτ τ' hτ'
  have h2 : DifferentiableWithinAt ℂ (fun w => ModularForm.eta τ * ModularForm.eta w)
      UpperHalfPlane.upperHalfPlaneSet τ' :=
    ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ').differentiableWithinAt).const_mul _
  have hne : ModularForm.eta τ * ModularForm.eta τ' ≠ 0 :=
    mul_ne_zero (ModularForm.eta_ne_zero hτ) (ModularForm.eta_ne_zero hτ')
  exact h1.div h2 hne

private lemma analyticOnNhd_neg_one_div :
    AnalyticOnNhd ℂ (fun z : ℂ => -1 / z) UpperHalfPlane.upperHalfPlaneSet := by
  refine DifferentiableOn.analyticOnNhd ?_ UpperHalfPlane.isOpen_upperHalfPlaneSet
  intro z hz
  have hne : z ≠ 0 := fun h0 => by
    have : 0 < z.im := hz
    simp [h0] at this
  exact (differentiableWithinAt_const (-1 : ℂ)).div differentiableWithinAt_id hne

private lemma Zbos_S_inv {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    Zbos (-1 / τ) (-1 / τ') = Zbos τ τ' := by
  have hpre : IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hI : (I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < I.im; simp
  have hstep1 : ∀ y' : ℝ, 0 < y' → ∀ τ ∈ UpperHalfPlane.upperHalfPlaneSet,
      Zbos (-1 / τ) (-1 / (I * (y' : ℂ))) = Zbos τ (I * (y' : ℂ)) := by
    intro y' hy'
    have hIy' : I * (y' : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (I * (y' : ℂ)).im; simpa using hy'
    have hf : AnalyticOnNhd ℂ (fun w => Zbos (-1 / w) (-1 / (I * (y' : ℂ))))
        UpperHalfPlane.upperHalfPlaneSet :=
      (analyticOnNhd_Zbos_left (neg_one_div_mem_uhp hIy')).comp analyticOnNhd_neg_one_div
        (fun _ hz => neg_one_div_mem_uhp hz)
    have hg : AnalyticOnNhd ℂ (fun w => Zbos w (I * (y' : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet :=
      analyticOnNhd_Zbos_left hIy'
    exact hf.eqOn_of_preconnected_of_frequently_eq hg hpre hI
      (frequently_eq_at_I_of_imag (fun y hy => Zbos_S_imag hy hy'))
  have hf2 : AnalyticOnNhd ℂ (fun w => Zbos (-1 / τ) (-1 / w))
      UpperHalfPlane.upperHalfPlaneSet :=
    (analyticOnNhd_Zbos_right (neg_one_div_mem_uhp hτ)).comp analyticOnNhd_neg_one_div
      (fun _ hz => neg_one_div_mem_uhp hz)
  have hg2 : AnalyticOnNhd ℂ (fun w => Zbos τ w) UpperHalfPlane.upperHalfPlaneSet :=
    analyticOnNhd_Zbos_right hτ
  exact hf2.eqOn_of_preconnected_of_frequently_eq hg2 hpre hI
    (frequently_eq_at_I_of_imag (fun y' hy' => hstep1 y' hy' τ hτ)) hτ'

/-! ### Section 3: Full diagonal SL(2, Z) invariance -/

private def conjSL : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun g :=
    ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
      have hdet := g.prop
      rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    apply Subtype.ext
    change !![(g * h : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 0,
              -(g * h : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 1;
              -(g * h : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 1 0,
              (g * h : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 1 1] =
      !![g.1 0 0, -g.1 0 1; -g.1 1 0, g.1 1 1] * !![h.1 0 0, -h.1 0 1; -h.1 1 0, h.1 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma conjSL_coe (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((conjSL g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = g 0 0) ∧
    ((conjSL g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -g 0 1) ∧
    ((conjSL g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -g 1 0) ∧
    ((conjSL g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = g 1 1) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private lemma Zbos_SL2Z_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ τ' : ℂ)
    (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    Zbos ((g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1))
        ((g 0 0 * τ' - g 0 1) / (-(g 1 0) * τ' + g 1 1)) = Zbos τ τ' := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    { carrier := {γ | ∀ z z' : UpperHalfPlane,
        Zbos ((γ • z : UpperHalfPlane) : ℂ) (((conjSL γ) • z' : UpperHalfPlane) : ℂ) = Zbos z z'}
      one_mem' := fun z z' => by simp
      mul_mem' := fun {a b} ha hb z z' => by
        rw [mul_smul, map_mul, mul_smul, ha (b • z) ((conjSL b) • z'), hb z z']
      inv_mem' := fun {a} ha z z' => by
        have h := ha (a⁻¹ • z) ((conjSL a)⁻¹ • z')
        rw [smul_inv_smul, smul_inv_smul] at h
        rw [map_inv]
        exact h.symm }
  have hS : ModularGroup.S ∈ H := by
    intro z z'
    have h1 : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = -1 / (z : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [ModularGroup.S, neg_div, one_div]
    have h2 : (((conjSL ModularGroup.S) • z' : UpperHalfPlane) : ℂ) = -1 / (z' : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      rcases conjSL_coe ModularGroup.S with ⟨c00, c01, c10, c11⟩
      rw [c00, c01, c10, c11]
      simp [ModularGroup.S, neg_div]
    rw [h1, h2]
    exact Zbos_S_inv z.im_pos z'.im_pos
  have hT : ModularGroup.T ∈ H := by
    intro z z'
    have h1 : ((ModularGroup.T • z : UpperHalfPlane) : ℂ) = (z : ℂ) + 1 := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [ModularGroup.T]
    have h2 : (((conjSL ModularGroup.T) • z' : UpperHalfPlane) : ℂ) = (z' : ℂ) - 1 := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      rcases conjSL_coe ModularGroup.T with ⟨c00, c01, c10, c11⟩
      rw [c00, c01, c10, c11]
      simp [ModularGroup.T, sub_eq_add_neg]
    rw [h1, h2]
    exact Zbos_T_inv z z'
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  have hg : g ∈ H := by rw [htop]; trivial
  have happ := hg ⟨τ, hτ⟩ ⟨τ', hτ'⟩
  have h1 : ((g • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
      (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  have h2 : (((conjSL g) • (⟨τ', hτ'⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
      (g 0 0 * τ' - g 0 1) / (-(g 1 0) * τ' + g 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    rcases conjSL_coe g with ⟨c00, c01, c10, c11⟩
    rw [c00, c01, c10, c11]
    simp [sub_eq_add_neg]
  rw [h1, h2] at happ
  exact happ

/-! ### Section 4: Fourier coefficients aCoeff and Zfun aCoeff = Zbos -/

private abbrev Idx := ℤ × ℤ × ℕ × ℕ

private noncomputable def expMap (u : Idx) : ℝ × ℝ :=
  (hL u.1 u.2.1 + (u.2.2.1 : ℝ) - 1 / 24, hR u.1 u.2.1 + (u.2.2.2 : ℝ) - 1 / 24)

private def weight (u : Idx) : ℝ :=
  (part u.2.2.1 : ℝ) * (part u.2.2.2 : ℝ)

private lemma weight_nonneg (u : Idx) : 0 ≤ weight u :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private noncomputable def aCoeff (hh : ℝ × ℝ) : ℝ :=
  ∑' u : Idx, if expMap u = hh then weight u else 0

private lemma aCoeff_nonneg (hh : ℝ × ℝ) : 0 ≤ aCoeff hh :=
  tsum_nonneg (fun u => by split_ifs; exact weight_nonneg u; exact le_rfl)

private lemma finite_boxSet (R : ℝ) :
    {u : Idx | (expMap u).1 ≤ R ∧ (expMap u).2 ≤ R}.Finite := by
  set B : ℝ := max (2 * R + 1 / 12) 0
  have hB : 0 ≤ B := le_max_right _ _
  set K : ℕ := Nat.ceil B
  set M : ℤ := Int.ceil (4 * B / s2) + 1
  have hfin : ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M ×ˢ
      Finset.range (K + 1) ×ˢ Finset.range (K + 1) : Finset Idx) : Set Idx).Finite :=
    Finset.finite_toSet _
  refine hfin.subset (fun u hu => ?_)
  rcases u with ⟨m, w, r, s⟩
  rcases hu with ⟨hu1, hu2⟩
  simp only [expMap] at hu1 hu2
  have hsum : hL m w + hR m w + (r : ℝ) + (s : ℝ) ≤ B := by
    have h1 : hL m w + hR m w + (r : ℝ) + (s : ℝ) ≤ 2 * R + 1 / 12 := by linarith
    exact le_trans h1 (le_max_left _ _)
  have hLR_nonneg : 0 ≤ hL m w + hR m w := add_nonneg (hL_nonneg m w) (hR_nonneg m w)
  have hr_le : (r : ℝ) ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hs_le : (s : ℝ) ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hrK : r < K + 1 := Nat.lt_succ_of_le
    (Nat.cast_le (α := ℝ).mp (le_trans hr_le (Nat.le_ceil B)))
  have hsK : s < K + 1 := Nat.lt_succ_of_le
    (Nat.cast_le (α := ℝ).mp (le_trans hs_le (Nat.le_ceil B)))
  have hquad : ((m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2) * s2 / 4 ≤ B := by
    rw [← hL_add_hR]
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
  have hsq_bound : (m : ℝ) ^ 2 + 2 * (w : ℝ) ^ 2 ≤ 4 * B / s2 := by
    rw [le_div_iff₀ s2_pos]
    linarith
  have hm_abs : |(m : ℝ)| ≤ (M : ℝ) := by
    have h1 : |(m : ℝ)| ≤ (m : ℝ) ^ 2 + 1 := by nlinarith [sq_abs (m : ℝ)]
    have h2 : (m : ℝ) ^ 2 ≤ 4 * B / s2 := by nlinarith [sq_nonneg (w : ℝ)]
    have h3 : 4 * B / s2 + 1 ≤ (M : ℝ) := by
      simp only [M, Int.cast_add, Int.cast_one]
      linarith [Int.le_ceil (4 * B / s2)]
    linarith
  have hw_abs : |(w : ℝ)| ≤ (M : ℝ) := by
    have h1 : |(w : ℝ)| ≤ (w : ℝ) ^ 2 + 1 := by nlinarith [sq_abs (w : ℝ)]
    have h2 : (w : ℝ) ^ 2 ≤ 4 * B / s2 := by nlinarith [sq_nonneg (m : ℝ)]
    have h3 : 4 * B / s2 + 1 ≤ (M : ℝ) := by
      simp only [M, Int.cast_add, Int.cast_one]
      linarith [Int.le_ceil (4 * B / s2)]
    linarith
  have hm_Icc : m ∈ Finset.Icc (-M) M := by
    rw [Finset.mem_Icc]
    have ⟨h1, h2⟩ := abs_le.mp hm_abs
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hw_Icc : w ∈ Finset.Icc (-M) M := by
    rw [Finset.mem_Icc]
    have ⟨h1, h2⟩ := abs_le.mp hw_abs
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨hm_Icc, hw_Icc, hrK, hsK⟩

private lemma finite_fiber (hh : ℝ × ℝ) : {u : Idx | expMap u = hh}.Finite := by
  refine (finite_boxSet (max hh.1 hh.2)).subset (fun u hu => ?_)
  change expMap u = hh at hu
  change (expMap u).1 ≤ max hh.1 hh.2 ∧ (expMap u).2 ≤ max hh.1 hh.2
  rw [hu]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma aCoeff_ne_zero_exists {hh : ℝ × ℝ} (h : aCoeff hh ≠ 0) :
    ∃ u : Idx, expMap u = hh := by
  by_contra hnone
  push Not at hnone
  apply h
  rw [aCoeff]
  convert tsum_zero with u
  simp [hnone u]

private lemma aCoeff_support_ge {hh : ℝ × ℝ} (h : aCoeff hh ≠ 0) :
    -(1 / 24 : ℝ) ≤ hh.1 ∧ -(1 / 24 : ℝ) ≤ hh.2 := by
  rcases aCoeff_ne_zero_exists h with ⟨⟨m, w, r, s⟩, hu⟩
  rw [← hu]
  simp only [expMap]
  constructor
  · linarith [hL_nonneg m w, Nat.cast_nonneg (α := ℝ) r]
  · linarith [hR_nonneg m w, Nat.cast_nonneg (α := ℝ) s]

private lemma aCoeff_support_finite (R : ℝ) :
    {hh : ℝ × ℝ | aCoeff hh ≠ 0 ∧ hh.1 ≤ R ∧ hh.2 ≤ R}.Finite := by
  refine ((finite_boxSet R).image expMap).subset (fun hh hhh => ?_)
  rcases hhh with ⟨hne, h1, h2⟩
  rcases aCoeff_ne_zero_exists hne with ⟨u, rfl⟩
  exact ⟨u, ⟨h1, h2⟩, rfl⟩

private lemma aCoeff_ground : aCoeff (-(1 / 24 : ℝ), -(1 / 24 : ℝ)) = 1 := by
  rw [aCoeff, tsum_eq_single ((0, 0, 0, 0) : Idx)]
  · simp [expMap, weight, hL_zero_zero, hR_zero_zero, part_zero]
  · rintro ⟨m, w, r, s⟩ hne
    have hnot : expMap (m, w, r, s) ≠ (-(1 / 24 : ℝ), -(1 / 24 : ℝ)) := by
      intro heq
      have h1 : hL m w + (r : ℝ) = 0 := by
        have := congrArg Prod.fst heq
        simp only [expMap] at this; linarith
      have h2 : hR m w + (s : ℝ) = 0 := by
        have := congrArg Prod.snd heq
        simp only [expMap] at this; linarith
      have hr0 : r = 0 := by
        have : (r : ℝ) = 0 := by linarith [hL_nonneg m w, Nat.cast_nonneg (α := ℝ) r]
        exact Nat.cast_eq_zero.mp this
      have hs0 : s = 0 := by
        have : (s : ℝ) = 0 := by linarith [hR_nonneg m w, Nat.cast_nonneg (α := ℝ) s]
        exact Nat.cast_eq_zero.mp this
      subst hr0; subst hs0
      have hLR0 : hL m w + hR m w = 0 := by simp only [Nat.cast_zero, add_zero] at h1 h2; linarith
      rcases eq_zero_of_hL_add_hR_eq_zero hLR0 with ⟨rfl, rfl⟩
      exact hne rfl
    exact if_neg hnot

private noncomputable def uTerm (τ τ' : ℂ) (u : Idx) : ℂ :=
  (weight u : ℂ) * Complex.exp (2 * Real.pi * I * ((expMap u).1 : ℂ) * τ) *
    Complex.exp (2 * Real.pi * I * ((expMap u).2 : ℂ) * τ')

private lemma uTerm_eq_prod (τ τ' : ℂ) (u : Idx) :
    uTerm τ τ' u = thetaTerm τ τ' (u.1, u.2.1) * invEtaTerm τ u.2.2.1 * invEtaTerm τ' u.2.2.2 := by
  rcases u with ⟨m, w, r, s⟩
  simp only [uTerm, weight, expMap, thetaTerm, invEtaTerm]
  push_cast
  have h1 : Complex.exp (2 * Real.pi * I * (hL m w + (r : ℂ) - 1 / 24) * τ) =
      Complex.exp (2 * Real.pi * I * hL m w * τ) *
        Complex.exp (2 * Real.pi * I * ((r : ℂ) - 1 / 24) * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (2 * Real.pi * I * (hR m w + (s : ℂ) - 1 / 24) * τ') =
      Complex.exp (2 * Real.pi * I * hR m w * τ') *
        Complex.exp (2 * Real.pi * I * ((s : ℂ) - 1 / 24) * τ') := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2]
  ring

private lemma summable_norm_uTerm {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    Summable (fun u : Idx => ‖uTerm τ τ' u‖) := by
  have h1 : Summable (fun mw : ℤ × ℤ => ‖thetaTerm τ τ' mw‖) := summable_norm_thetaTerm hτ hτ'
  have h2 : Summable (fun r : ℕ => ‖invEtaTerm τ r‖) := summable_norm_invEtaTerm hτ
  have h3 : Summable (fun s : ℕ => ‖invEtaTerm τ' s‖) := summable_norm_invEtaTerm hτ'
  have h23 : Summable (fun rs : ℕ × ℕ => ‖invEtaTerm τ rs.1‖ * ‖invEtaTerm τ' rs.2‖) :=
    h2.mul_of_nonneg h3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h123 : Summable (fun p : (ℤ × ℤ) × (ℕ × ℕ) =>
      ‖thetaTerm τ τ' p.1‖ * (‖invEtaTerm τ p.2.1‖ * ‖invEtaTerm τ' p.2.2‖)) :=
    h1.mul_of_nonneg h23 (fun _ => norm_nonneg _)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let e : Idx ≃ (ℤ × ℤ) × (ℕ × ℕ) :=
    { toFun := fun u => ((u.1, u.2.1), (u.2.2.1, u.2.2.2))
      invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  refine (e.summable_iff.mpr h123).congr (fun u => ?_)
  rw [uTerm_eq_prod, norm_mul, norm_mul, mul_assoc]
  rfl

private lemma tsum_uTerm_eq_Zbos {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    (∑' u : Idx, uTerm τ τ' u) = Zbos τ τ' := by
  let e : Idx ≃ (ℤ × ℤ) × (ℕ × ℕ) :=
    { toFun := fun u => ((u.1, u.2.1), (u.2.2.1, u.2.2.2))
      invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have h1 := summable_norm_thetaTerm hτ hτ'
  have h2 := summable_norm_invEtaTerm hτ
  have h3 := summable_norm_invEtaTerm hτ'
  have h23_norm : Summable (fun rs : ℕ × ℕ => ‖invEtaTerm τ rs.1 * invEtaTerm τ' rs.2‖) := by
    simp_rw [norm_mul]
    exact h2.mul_of_nonneg h3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  calc
    (∑' u : Idx, uTerm τ τ' u)
        = ∑' p : (ℤ × ℤ) × (ℕ × ℕ), thetaTerm τ τ' p.1 * (invEtaTerm τ p.2.1 * invEtaTerm τ' p.2.2) := by
          rw [← e.tsum_eq]
          congr 1; ext ⟨m, w, r, s⟩
          rw [uTerm_eq_prod, mul_assoc]; rfl
    _ = (∑' mw : ℤ × ℤ, thetaTerm τ τ' mw) *
          (∑' rs : ℕ × ℕ, invEtaTerm τ rs.1 * invEtaTerm τ' rs.2) :=
          (tsum_mul_tsum_of_summable_norm h1 h23_norm).symm
    _ = Theta τ τ' * ((∑' r : ℕ, invEtaTerm τ r) * (∑' s : ℕ, invEtaTerm τ' s)) := by
          rw [Theta, tsum_mul_tsum_of_summable_norm h2 h3]
    _ = Theta τ τ' * ((ModularForm.eta τ)⁻¹ * (ModularForm.eta τ')⁻¹) := by
          rw [inv_eta_eq_tsum hτ, inv_eta_eq_tsum hτ']
    _ = Zbos τ τ' := by
          rw [Zbos, div_eq_mul_inv, mul_inv]

private lemma aCoeff_eq_tsum_fiber (hh : ℝ × ℝ) :
    aCoeff hh = ∑' u : {u : Idx // expMap u = hh}, weight u.1 := by
  rw [aCoeff]
  have h := tsum_subtype (s := {u : Idx | expMap u = hh}) (f := weight)
  have h2 : (∑' u : Idx, Set.indicator {u : Idx | expMap u = hh} weight u) =
      ∑' u : Idx, if expMap u = hh then weight u else 0 := by
    congr 1; ext u; simp [Set.indicator_apply]
  rw [← h2, ← h]
  rfl

private lemma summable_norm_term_aCoeff {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    Summable (fun hh : ℝ × ℝ => ‖term aCoeff τ τ' hh‖) := by
  have hU : Summable (fun u : Idx => ‖uTerm τ τ' u‖) := summable_norm_uTerm hτ hτ'
  have hSig : Summable (fun x : (hh : ℝ × ℝ) × {u : Idx // expMap u = hh} => ‖uTerm τ τ' x.2.1‖) :=
    (Equiv.sigmaFiberEquiv expMap).summable_iff.mpr hU
  have hBase : Summable (fun hh : ℝ × ℝ => ∑' u : {u : Idx // expMap u = hh}, ‖uTerm τ τ' u.1‖) :=
    ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hSig).2
  refine hBase.congr (fun hh => ?_)
  have h1 : ∀ u : {u : Idx // expMap u = hh},
      ‖uTerm τ τ' u.1‖ = weight u.1 *
        ‖Complex.exp (2 * Real.pi * I * (hh.1 : ℂ) * τ) *
          Complex.exp (2 * Real.pi * I * (hh.2 : ℂ) * τ')‖ := by
    intro ⟨u, hu⟩
    rw [uTerm, hu, mul_assoc (weight u : ℂ), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg u)]
  simp_rw [h1, tsum_mul_right, ← aCoeff_eq_tsum_fiber]
  rw [term, mul_assoc (aCoeff hh : ℂ), norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (aCoeff_nonneg hh), norm_mul]

private lemma Zfun_aCoeff_eq_Zbos {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    Zfun aCoeff τ τ' = Zbos τ τ' := by
  have hU : Summable (fun u : Idx => uTerm τ τ' u) := (summable_norm_uTerm hτ hτ').of_norm
  have hSig : Summable (fun x : (hh : ℝ × ℝ) × {u : Idx // expMap u = hh} => uTerm τ τ' x.2.1) :=
    (Equiv.sigmaFiberEquiv expMap).summable_iff.mpr hU
  rw [← tsum_uTerm_eq_Zbos hτ hτ', ← (Equiv.sigmaFiberEquiv expMap).tsum_eq]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [hSig.tsum_sigma' (fun hh => by
      have : Finite {u : Idx // expMap u = hh} := (finite_fiber hh).to_subtype
      exact Summable.of_finite), Zfun]
  congr 1
  ext hh
  have : Finite {u : Idx // expMap u = hh} := (finite_fiber hh).to_subtype
  have h1 : ∀ u : {u : Idx // expMap u = hh},
      uTerm τ τ' u.1 = (weight u.1 : ℂ) *
        (Complex.exp (2 * Real.pi * I * (hh.1 : ℂ) * τ) *
          Complex.exp (2 * Real.pi * I * (hh.2 : ℂ) * τ')) := by
    intro ⟨u, hu⟩
    rw [uTerm, hu, mul_assoc (weight u : ℂ)]
  simp_rw [h1, tsum_mul_right]
  rw [term, mul_assoc (aCoeff hh : ℂ), aCoeff_eq_tsum_fiber, Complex.ofReal_tsum]

/-! ### Section 5: Unboundedness on pairs of Ford circles -/

private lemma exists_int_approx_mod_one (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℤ, |(x + (M : ℝ)) * (s2 / 4) - (N : ℝ)| < ε := by
  set α : ℝ := s2 / 4
  have hα_irr : Irrational α := by
    have h4 : (4 : ℚ) ≠ 0 := by norm_num
    simpa [α, s2] using irrational_sqrt_two.div_ratCast h4
  -- Step A: pigeonhole finds nonzero small |d * α - c| < ε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQ_pos : 0 < Q := by
    have : (0 : ℝ) < Q := lt_trans (one_div_pos.mpr hε) hQ
    exact Nat.cast_pos.mp this
  have hQ_inv : 1 / (Q : ℝ) < ε := (div_lt_iff₀ (Nat.cast_pos.mpr hQ_pos)).mpr
    (by have := (div_lt_iff₀ hε).mp hQ; linarith)
  let f : Fin (Q + 1) → Fin Q := fun j =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((j.1 : ℝ) * α)), by
      have hfr : Int.fract ((j.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
      have hmul : (Q : ℝ) * Int.fract ((j.1 : ℝ) * α) < (Q : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨j1, j2, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hfloor_eq : Nat.floor ((Q : ℝ) * Int.fract ((j1.1 : ℝ) * α)) =
      Nat.floor ((Q : ℝ) * Int.fract ((j2.1 : ℝ) * α)) := congrArg Fin.val hfeq
  set d : ℤ := (j1.1 : ℤ) - (j2.1 : ℤ)
  set c : ℤ := Int.floor ((j1.1 : ℝ) * α) - Int.floor ((j2.1 : ℝ) * α)
  set δ : ℝ := (d : ℝ) * α - (c : ℝ)
  have hd_ne : d ≠ 0 := by
    intro h0
    have : (j1.1 : ℤ) = (j2.1 : ℤ) := sub_eq_zero.mp h0
    exact hjne (Fin.ext (Int.ofNat.inj this))
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hrat : α = ((c / d : ℚ) : ℝ) := by
      have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
      push_cast
      rw [eq_div_iff hdR]
      linarith
    exact hα_irr ⟨c / d, hrat.symm⟩
  have hδ_eq : δ = Int.fract ((j1.1 : ℝ) * α) - Int.fract ((j2.1 : ℝ) * α) := by
    simp only [δ, d, c, Int.fract]
    push_cast
    ring
  have hδ_lt : |δ| < ε := by
    set m : ℕ := Nat.floor ((Q : ℝ) * Int.fract ((j1.1 : ℝ) * α))
    have h1a : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((j1.1 : ℝ) * α) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))
    have h1b : (Q : ℝ) * Int.fract ((j1.1 : ℝ) * α) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2a : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((j2.1 : ℝ) * α) := by
      rw [hfloor_eq]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))
    have h2b : (Q : ℝ) * Int.fract ((j2.1 : ℝ) * α) < (m : ℝ) + 1 := by
      rw [hfloor_eq]
      exact Nat.lt_floor_add_one _
    have hQδ : |(Q : ℝ) * δ| < 1 := by
      rw [hδ_eq, abs_lt]
      constructor <;> linarith
    have hQposR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
    rw [abs_mul, abs_of_pos hQposR] at hQδ
    have : |δ| < 1 / (Q : ℝ) := (lt_div_iff₀' hQposR).mpr hQδ
    exact lt_trans this hQ_inv
  -- Step B: orient step positive and floor-shift to approximate -x * α
  obtain ⟨d', c', δ', hδ'_pos, hδ'_lt, hδ'_def⟩ :
      ∃ (d' c' : ℤ) (δ' : ℝ), 0 < δ' ∧ δ' < ε ∧ δ' = (d' : ℝ) * α - (c' : ℝ) := by
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · refine ⟨-d, -c, -δ, neg_pos.mpr hneg, ?_, ?_⟩
      · rwa [abs_of_neg hneg] at hδ_lt
      · simp only [δ]; push_cast; ring
    · refine ⟨d, c, δ, hpos, ?_, rfl⟩
      rwa [abs_of_pos hpos] at hδ_lt
  set k : ℤ := Int.floor ((-x * α) / δ')
  refine ⟨k * d', k * c', ?_⟩
  have hfl1 : (k : ℝ) ≤ (-x * α) / δ' := Int.floor_le _
  have hfl2 : (-x * α) / δ' < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (k : ℝ) * δ' ≤ -x * α := (le_div_iff₀ hδ'_pos).mp hfl1
  have hhi : -x * α < ((k : ℝ) + 1) * δ' := (div_lt_iff₀ hδ'_pos).mp hfl2
  have hrew : (x + ((k * d' : ℤ) : ℝ)) * α - ((k * c' : ℤ) : ℝ) = x * α + (k : ℝ) * δ' := by
    rw [hδ'_def]; push_cast; ring
  rw [hrew, abs_lt]
  constructor <;> linarith

private lemma sum_half_pow_le_one (N : ℕ) :
    ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ (n + 1)) ≤ 1 := by
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ (n + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h N]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma norm_eta_le_three_of_im_eq_one {z : ℂ} (hz : z.im = 1) :
    ‖ModularForm.eta z‖ ≤ 3 := by
  rw [ModularForm.eta, norm_mul]
  have hq24 : ‖Function.Periodic.qParam 24 z‖ ≤ 1 := by
    rw [Function.Periodic.qParam]
    have hrew : 2 * (Real.pi : ℂ) * I * z / ((24 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * I * ((1 / 24 : ℝ) : ℂ) * z := by
      push_cast; ring
    rw [hrew, norm_exp_two_pi_I_mul_real, hz]
    exact Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
  have hz_uhp : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z.im; linarith
  have hmult : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n z) :=
    ModularForm.multipliableLocallyUniformlyOn_eta.multipliable hz_uhp
  have htend : Tendsto (fun N : ℕ => ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n z)‖)
      atTop (𝓝 ‖∏' n : ℕ, (1 - ModularForm.eta_q n z)‖) :=
    continuous_norm.continuousAt.tendsto.comp hmult.hasProd.tendsto_prod_nat
  have hexp_le : Real.exp (-2 * Real.pi) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have h3 : Real.exp (-2 * Real.pi) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    exact le_trans h3 h2
  have hfin_le : ∀ N : ℕ, ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n z)‖ ≤ 3 := by
    intro N
    rw [norm_prod]
    have hstep : ∀ n : ℕ, ‖1 - ModularForm.eta_q n z‖ ≤ Real.exp ((1 / 2 : ℝ) ^ (n + 1)) := by
      intro n
      have hnorm_q : ‖ModularForm.eta_q n z‖ = (Real.exp (-2 * Real.pi)) ^ (n + 1) := by
        rw [ModularForm.eta_q_eq_pow, norm_pow]
        congr 1
        have h1 := norm_exp_two_pi_I_mul_real 1 z
        simpa [hz] using h1
      calc
        ‖1 - ModularForm.eta_q n z‖
            ≤ ‖(1 : ℂ)‖ + ‖ModularForm.eta_q n z‖ := norm_sub_le _ _
        _ = (Real.exp (-2 * Real.pi)) ^ (n + 1) + 1 := by rw [norm_one, hnorm_q, add_comm]
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) + 1 := by
              gcongr
        _ ≤ Real.exp ((1 / 2 : ℝ) ^ (n + 1)) := Real.add_one_le_exp _
    calc
      ∏ n ∈ Finset.range N, ‖1 - ModularForm.eta_q n z‖
          ≤ ∏ n ∈ Finset.range N, Real.exp ((1 / 2 : ℝ) ^ (n + 1)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun n _ => hstep n)
      _ = Real.exp (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (sum_half_pow_le_one N)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have htprod_le : ‖∏' n : ℕ, (1 - ModularForm.eta_q n z)‖ ≤ 3 :=
    le_of_tendsto htend (Eventually.of_forall hfin_le)
  calc
    ‖Function.Periodic.qParam 24 z‖ * ‖∏' n : ℕ, (1 - ModularForm.eta_q n z)‖
        ≤ 1 * 3 := mul_le_mul hq24 htprod_le (norm_nonneg _) zero_le_one
    _ = 3 := one_mul 3

private lemma norm_csqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have hsq : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
    rw [← norm_pow]
    by_cases hz : z = 0
    · simp [hz]
    · rw [Complex.sqrt, ← Complex.cpow_nat_mul]
      norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_eta_ford_le {t : ℝ} (ht : 1 ≤ t) :
    ‖ModularForm.eta (-1 / ((t : ℂ) + I))‖ ≤ 3 * Real.sqrt (t + 1) := by
  have hmem : (t : ℂ) + I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((t : ℂ) + I).im; simp
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hmem
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [h, norm_mul, norm_mul, norm_inv, norm_csqrt, norm_csqrt, Complex.norm_I,
    Real.sqrt_one, inv_one, one_mul]
  have h1 : ‖(t : ℂ) + I‖ ≤ t + 1 := by
    calc
      ‖(t : ℂ) + I‖ ≤ ‖(t : ℂ)‖ + ‖I‖ := norm_add_le _ _
      _ = t + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), Complex.norm_I]
  have h2 : Real.sqrt ‖(t : ℂ) + I‖ ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt h1
  have h3 : ‖ModularForm.eta ((t : ℂ) + I)‖ ≤ 3 :=
    norm_eta_le_three_of_im_eq_one (by simp)
  calc
    Real.sqrt ‖(t : ℂ) + I‖ * ‖ModularForm.eta ((t : ℂ) + I)‖
        ≤ Real.sqrt (t + 1) * 3 := mul_le_mul h2 h3 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt (t + 1) := mul_comm _ _

private lemma onFordCircle_zero_one (t : ℝ) : OnFordCircle (-1 / ((t : ℂ) + I)) := by
  right
  refine ⟨0, 1, Nat.one_pos, by decide, ?_, ?_⟩
  · simp only [Int.cast_zero, Nat.cast_one, zero_div]
    have hne : (t : ℂ) + I ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp at this
    exact div_ne_zero (by norm_num) hne
  · simp only [Int.cast_zero, Nat.cast_one, zero_div, zero_add, one_pow, mul_one]
    have hden : (t : ℂ) + I ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp at this
    have hrew : -1 / ((t : ℂ) + I) - I / 2 =
        (-((t : ℂ) * I + 1)) / (2 * ((t : ℂ) + I)) := by
      field_simp [hden]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hrew, norm_div, norm_neg, norm_mul, Complex.norm_ofNat]
    have hnum_eq : ‖(t : ℂ) * I + 1‖ = ‖(t : ℂ) + I‖ := by
      have hmul : (t : ℂ) * I + 1 = I * ((t : ℂ) - I) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hmul, norm_mul, Complex.norm_I, one_mul]
      rw [Complex.norm_def, Complex.norm_def]
      congr 1
      simp [Complex.normSq_apply]
    rw [hnum_eq]
    have hpos : 0 < ‖(t : ℂ) + I‖ := norm_pos_iff.mpr hden
    field_simp [hpos.ne']

private lemma neg_one_div_add_I_re_im (t : ℝ) :
    (-1 / ((t : ℂ) + I)).re = -t / (t ^ 2 + 1) ∧
      (-1 / ((t : ℂ) + I)).im = 1 / (t ^ 2 + 1) := by
  have hden : (t : ℂ) + I ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
  have hdenR : t ^ 2 + 1 ≠ 0 := by positivity
  have hdenC : (t : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hdenR
  have hrew : -1 / ((t : ℂ) + I) = ((-t / (t ^ 2 + 1) : ℝ) : ℂ) + ((1 / (t ^ 2 + 1) : ℝ) : ℂ) * I := by
    push_cast
    field_simp [hden, hdenC]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hrew]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, and_self]

private lemma Theta_imag_re_ge {y : ℝ} (hy : 0 < y) :
    (∑' mw : ℤ × ℤ, Real.exp (-2 * Real.pi * (hL mw.1 mw.2 * y + hR mw.1 mw.2))) ≥
      1 / Real.sqrt y := by
  have h1 := Theta_S_imag hy one_pos
  simp only [Complex.ofReal_one, div_one, mul_one, Real.sqrt_one] at h1
  have hre_left : (Theta (I / (y : ℂ)) I).re =
      ∑' mw : ℤ × ℤ, Real.exp (-2 * Real.pi * (hL mw.1 mw.2 / y + hR mw.1 mw.2)) := by
    have hy_pos : 0 < (I / (y : ℂ)).im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      simpa using inv_pos.mpr hy
    have hsum : Summable (thetaTerm (I / (y : ℂ)) I) :=
      (summable_norm_thetaTerm hy_pos (by simp)).of_norm
    rw [Theta, Complex.re_tsum hsum]
    congr 1; ext mw
    have hval : thetaTerm (I / (y : ℂ)) I mw =
        ((Real.exp (-2 * Real.pi * (hL mw.1 mw.2 / y + hR mw.1 mw.2)) : ℝ) : ℂ) := by
      rw [thetaTerm, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      push_cast
      field_simp [hy_ne]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hval, Complex.ofReal_re]
  have hre_right : (Theta (I * (y : ℂ)) I).re =
      ∑' mw : ℤ × ℤ, Real.exp (-2 * Real.pi * (hL mw.1 mw.2 * y + hR mw.1 mw.2)) := by
    have hsum : Summable (thetaTerm (I * (y : ℂ)) I) :=
      (summable_norm_thetaTerm (by simp [hy]) (by simp)).of_norm
    rw [Theta, Complex.re_tsum hsum]
    congr 1; ext mw
    have hval : thetaTerm (I * (y : ℂ)) I mw =
        ((Real.exp (-2 * Real.pi * (hL mw.1 mw.2 * y + hR mw.1 mw.2)) : ℝ) : ℂ) := by
      rw [thetaTerm, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hval, Complex.ofReal_re]
  have hge1 : (1 : ℝ) ≤ (Theta (I / (y : ℂ)) I).re := by
    rw [hre_left]
    have hy_pos : 0 < (I / (y : ℂ)).im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      simpa using inv_pos.mpr hy
    have hsumR : Summable (fun mw : ℤ × ℤ =>
        Real.exp (-2 * Real.pi * (hL mw.1 mw.2 / y + hR mw.1 mw.2))) := by
      refine (summable_norm_thetaTerm hy_pos (by simp : (0 : ℝ) < I.im)).congr (fun mw => ?_)
      rw [norm_thetaTerm]
      have him : (I / (y : ℂ)).im = 1 / y := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul,
          Complex.I_im, mul_one, one_div]
      rw [him, Complex.I_im, mul_one, mul_one_div]
    have h0 : Real.exp (-2 * Real.pi * (hL 0 0 / y + hR 0 0)) = 1 := by
      simp [hL_zero_zero, hR_zero_zero]
    rw [← h0]
    exact hsumR.le_tsum (0, 0) (fun _ _ => Real.exp_nonneg _)
  have hrel : (Theta (I / (y : ℂ)) I).re = Real.sqrt y * (Theta (I * (y : ℂ)) I).re := by
    have := congrArg Complex.re h1
    simpa [Complex.re_ofReal_mul] using this
  rw [← hre_right]
  rw [ge_iff_le, div_le_iff₀ (Real.sqrt_pos.mpr hy), mul_comm]
  linarith

private lemma cos_ge_half_of_abs_le {u : ℝ} (hu : |u| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos u := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg u, le_trans hu (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu

private lemma exists_ford_pair_large (C : ℝ) :
    ∃ τ τ' : ℂ, OnFordCircle τ ∧ OnFordCircle τ' ∧ C < ‖Zfun aCoeff τ τ'‖ := by
  set u : ℝ := max C 1 + 1
  have hu2 : 2 ≤ u := by simp only [u]; linarith [le_max_right C 1]
  have hCu : max C 0 < u := by
    simp only [u]
    have : max C 0 ≤ max C 1 := max_le_max_left C (by norm_num)
    linarith
  set t : ℝ := (20 * u) ^ 2
  have ht1 : 1 ≤ t := by simp only [t]; nlinarith
  set τ : ℂ := -1 / ((t : ℂ) + I)
  set x : ℝ := τ.re
  set y : ℝ := τ.im
  have hx : x = -t / (t ^ 2 + 1) := (neg_one_div_add_I_re_im t).1
  have hy : y = 1 / (t ^ 2 + 1) := (neg_one_div_add_I_re_im t).2
  have hy_pos : 0 < y := by rw [hy]; positivity
  set rTerm : ℤ × ℤ → ℝ := fun mw => Real.exp (-2 * Real.pi * (hL mw.1 mw.2 * y + hR mw.1 mw.2))
  have hr_nonneg : ∀ mw, 0 ≤ rTerm mw := fun mw => Real.exp_nonneg _
  have hr_sum : Summable rTerm := by
    refine (summable_norm_thetaTerm hy_pos (by simp : (0 : ℝ) < I.im)).congr (fun mw => ?_)
    rw [norm_thetaTerm]
    simp [rTerm, y]
  have hr_tsum_ge : t ≤ ∑' mw, rTerm mw := by
    have h1 : 1 / Real.sqrt y ≤ ∑' mw, rTerm mw := Theta_imag_re_ge hy_pos
    have h2 : t ≤ 1 / Real.sqrt y := by
      rw [hy, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
      calc
        t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    exact le_trans h2 h1
  -- Pick finite box F capturing all but < 1 of the nonnegative sum rTerm
  have hhas : Tendsto (fun s : Finset (ℤ × ℤ) => ∑ mw ∈ s, rTerm mw) atTop (𝓝 (∑' mw, rTerm mw)) :=
    hr_sum.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas 1 one_pos
  have hF_dist : |(∑ mw ∈ F, rTerm mw) - (∑' mw, rTerm mw)| < 1 := by
    simpa [Real.dist_eq] using hF F le_rfl
  have hF_le : ∑ mw ∈ F, rTerm mw ≤ ∑' mw, rTerm mw :=
    hr_sum.sum_le_tsum F (fun mw _ => hr_nonneg mw)
  have hF_ge : (∑' mw, rTerm mw) - 1 ≤ ∑ mw ∈ F, rTerm mw := by
    linarith [(abs_lt.mp hF_dist).1]
  -- Choose M, N by Dirichlet approximation to align phases on F
  set Bnat : ℕ := F.sup (fun mw : ℤ × ℤ => mw.1.natAbs ^ 2 + 2 * mw.2.natAbs ^ 2)
  set B : ℝ := (Bnat : ℝ) + 1
  have hB_pos : 0 < B := by simp only [B]; positivity
  obtain ⟨M, N, hMN⟩ := exists_int_approx_mod_one x (ε := 1 / (12 * B)) (by positivity)
  set τ' : ℂ := ((x + 2 * (M : ℝ)) : ℂ) + I
  have hτ'_im : τ'.im = 1 := by simp [τ']
  have hτ'_re : τ'.re = x + 2 * (M : ℝ) := by simp [τ']
  have hτ'_pos : 0 < τ'.im := by linarith
  -- Lower bound Re(Theta τ τ')
  have hTheta_re : t / 2 - 2 ≤ (Theta τ τ').re := by
    have hsumC : Summable (thetaTerm τ τ') := (summable_norm_thetaTerm hy_pos hτ'_pos).of_norm
    have hsumRe : Summable (fun mw => (thetaTerm τ τ' mw).re) :=
      Complex.reCLM.summable hsumC
    rw [Theta, Complex.re_tsum hsumC]
    have hre_term : ∀ mw : ℤ × ℤ, (thetaTerm τ τ' mw).re =
        rTerm mw * Real.cos (2 * Real.pi * ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) *
          ((x + (M : ℝ)) * (s2 / 4) - (N : ℝ))) := by
      intro mw
      rw [thetaTerm, ← Complex.exp_add, Complex.exp_re]
      have hre_exp : (2 * (Real.pi : ℂ) * I * (hL mw.1 mw.2 : ℂ) * τ +
          2 * (Real.pi : ℂ) * I * (hR mw.1 mw.2 : ℂ) * τ').re =
          -2 * Real.pi * (hL mw.1 mw.2 * y + hR mw.1 mw.2) := by
        simp [Complex.add_re, Complex.mul_re, Complex.mul_im, y, hτ'_im]
        ring
      have him_exp : (2 * (Real.pi : ℂ) * I * (hL mw.1 mw.2 : ℂ) * τ +
          2 * (Real.pi : ℂ) * I * (hR mw.1 mw.2 : ℂ) * τ').im =
          2 * Real.pi * ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) *
            ((x + (M : ℝ)) * (s2 / 4) - (N : ℝ)) +
          (((mw.1 ^ 2 + 2 * mw.2 ^ 2) * N - mw.1 * mw.2 * M : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
          mul_zero, sub_zero, add_zero, mul_one, hτ'_re]
        have hL_eq : hL mw.1 mw.2 = ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) * s2 / 8 + (mw.1 : ℝ) * (mw.2 : ℝ) / 2 := rfl
        have hR_eq : hR mw.1 mw.2 = ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) * s2 / 8 - (mw.1 : ℝ) * (mw.2 : ℝ) / 2 := rfl
        have hτx : τ.re = x := rfl
        rw [hτx, hL_eq, hR_eq]
        push_cast
        ring
      rw [hre_exp, him_exp, Real.cos_add_int_mul_two_pi]
    have hF_term : ∀ mw ∈ F, (1 / 2 : ℝ) * rTerm mw ≤ (thetaTerm τ τ' mw).re := by
      intro mw hmw
      rw [hre_term mw]
      have hquad_le : (mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2 ≤ B := by
        have hnat : mw.1.natAbs ^ 2 + 2 * mw.2.natAbs ^ 2 ≤ Bnat :=
          Finset.le_sup (f := fun p : ℤ × ℤ => p.1.natAbs ^ 2 + 2 * p.2.natAbs ^ 2) hmw
        have hcast : ((mw.1.natAbs ^ 2 + 2 * mw.2.natAbs ^ 2 : ℕ) : ℝ) ≤ (Bnat : ℝ) :=
          Nat.cast_le.mpr hnat
        have h1 : (mw.1 : ℝ) ^ 2 = (mw.1.natAbs : ℝ) ^ 2 := by
          rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; norm_cast
        have h2 : (mw.2 : ℝ) ^ 2 = (mw.2.natAbs : ℝ) ^ 2 := by
          rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; norm_cast
        simp only [B]
        push_cast at hcast
        linarith
      have hangle : |2 * Real.pi * ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) *
          ((x + (M : ℝ)) * (s2 / 4) - (N : ℝ))| ≤ Real.pi / 3 := by
        have hnonneg : 0 ≤ 2 * Real.pi * ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) := by
          have := Real.pi_pos; positivity
        rw [abs_mul, abs_of_nonneg hnonneg]
        calc
          2 * Real.pi * ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) *
              |(x + (M : ℝ)) * (s2 / 4) - (N : ℝ)|
              ≤ 2 * Real.pi * B * (1 / (12 * B)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hquad_le (by positivity))
                  hMN.le (abs_nonneg _) (by positivity)
          _ = Real.pi / 6 := by field_simp [hB_pos.ne']; ring
          _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
      have hcos := cos_ge_half_of_abs_le hangle
      nlinarith [hr_nonneg mw]
    have htail_term : ∀ mw, -rTerm mw ≤ (thetaTerm τ τ' mw).re := by
      intro mw
      rw [hre_term mw]
      nlinarith [Real.neg_one_le_cos (2 * Real.pi * ((mw.1 : ℝ) ^ 2 + 2 * (mw.2 : ℝ) ^ 2) *
        ((x + (M : ℝ)) * (s2 / 4) - (N : ℝ))), hr_nonneg mw]
    have hcomp_sum : Summable (fun mw => if mw ∈ F then (1 / 2 : ℝ) * rTerm mw else -rTerm mw) := by
      have hneg : Summable (fun mw => -rTerm mw) := hr_sum.neg
      refine hneg.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      exact (Finset.finite_toSet F).subset (fun mw hmw => by
        by_contra hnot
        have hnotF : mw ∉ F := hnot
        exact hmw (by simp [hnotF]))
    have htsum_ge : (∑' mw, if mw ∈ F then (1 / 2 : ℝ) * rTerm mw else -rTerm mw) ≤
        ∑' mw, (thetaTerm τ τ' mw).re := by
      refine hcomp_sum.tsum_le_tsum (fun mw => ?_) hsumRe
      split_ifs with hmw
      · exact hF_term mw hmw
      · exact htail_term mw
    have hdiff_eq : (∑' mw, if mw ∈ F then (1 / 2 : ℝ) * rTerm mw else -rTerm mw) =
        (3 / 2 : ℝ) * (∑ mw ∈ F, rTerm mw) - (∑' mw, rTerm mw) := by
      have h1 : ∀ mw, (if mw ∈ F then (1 / 2 : ℝ) * rTerm mw else -rTerm mw) =
          (if mw ∈ F then (3 / 2 : ℝ) * rTerm mw else 0) + (-rTerm mw) := by
        intro mw
        split_ifs <;> ring
      simp_rw [h1]
      have hfin_s : Summable (fun mw => if mw ∈ F then (3 / 2 : ℝ) * rTerm mw else 0) :=
        summable_of_ne_finset_zero (s := F) (fun mw hmw => by simp [hmw])
      have hsumF : (∑ mw ∈ F, if mw ∈ F then (3 / 2 : ℝ) * rTerm mw else 0) =
          (3 / 2 : ℝ) * ∑ mw ∈ F, rTerm mw := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun mw hmw => by simp [hmw])
      rw [hfin_s.tsum_add hr_sum.neg, tsum_neg,
        tsum_eq_sum (s := F) (fun mw hmw => by simp [hmw]), hsumF]
      ring
    rw [hdiff_eq] at htsum_ge
    linarith
  -- Combine numerator lower bound and denominator upper bound
  refine ⟨τ, τ', onFordCircle_zero_one t, Or.inl hτ'_im, ?_⟩
  rw [Zfun_aCoeff_eq_Zbos hy_pos hτ'_pos, Zbos, norm_div, norm_mul]
  have hden_pos : 0 < ‖ModularForm.eta τ‖ * ‖ModularForm.eta τ'‖ :=
    mul_pos (norm_pos_iff.mpr (ModularForm.eta_ne_zero hy_pos))
      (norm_pos_iff.mpr (ModularForm.eta_ne_zero hτ'_pos))
  have hden_le : ‖ModularForm.eta τ‖ * ‖ModularForm.eta τ'‖ ≤ 9 * Real.sqrt (t + 1) := by
    have h1 := norm_eta_ford_le ht1
    have h2 := norm_eta_le_three_of_im_eq_one hτ'_im
    calc
      ‖ModularForm.eta τ‖ * ‖ModularForm.eta τ'‖
          ≤ (3 * Real.sqrt (t + 1)) * 3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 9 * Real.sqrt (t + 1) := by ring
  have hnum_ge : t / 2 - 2 ≤ ‖Theta τ τ'‖ :=
    le_trans hTheta_re (Complex.re_le_norm _)
  have hsqrt_le : Real.sqrt (t + 1) ≤ 21 * u := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 21 * u)]
    exact Real.sqrt_le_sqrt (by simp only [t]; nlinarith)
  have hC_lt_num : max C 0 * (‖ModularForm.eta τ‖ * ‖ModularForm.eta τ'‖) < ‖Theta τ τ'‖ := by
    calc
      max C 0 * (‖ModularForm.eta τ‖ * ‖ModularForm.eta τ'‖)
          ≤ max C 0 * (9 * Real.sqrt (t + 1)) :=
            mul_le_mul_of_nonneg_left hden_le (le_max_right C 0)
      _ ≤ u * (9 * (21 * u)) := by
            refine mul_le_mul hCu.le (by linarith) (by positivity) (by linarith)
      _ = 189 * u ^ 2 := by ring
      _ < t / 2 - 2 := by simp only [t]; nlinarith
      _ ≤ ‖Theta τ τ'‖ := hnum_ge
  have hdiv : max C 0 < ‖Theta τ τ'‖ / (‖ModularForm.eta τ‖ * ‖ModularForm.eta τ'‖) :=
    (lt_div_iff₀ hden_pos).mpr hC_lt_num
  exact lt_of_le_of_lt (le_max_left C 0) hdiv

end MO481413Disproof

/-! ### Section 6: Final Disproof -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481413.main) := by
  intro hmain
  obtain ⟨C, hC⟩ := hmain MO481413Disproof.aCoeff (-(1 / 24 : ℝ)) (by norm_num)
    MO481413Disproof.aCoeff_nonneg
    MO481413Disproof.aCoeff_ground
    (fun _ hne => MO481413Disproof.aCoeff_support_ge hne)
    MO481413Disproof.aCoeff_support_finite
    (fun _ _ hτ hτ' => MO481413Disproof.summable_norm_term_aCoeff hτ hτ')
    (fun g τ τ' hτ hτ' => by
      have h1 : 0 < (((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1)).im := by
        have h : ((g • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
            ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
        have him : 0 < ((g • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ).im :=
          (g • (⟨τ, hτ⟩ : UpperHalfPlane)).im_pos
        rwa [h] at him
      have h2 : 0 < (((g 0 0 : ℂ) * τ' - g 0 1) / (-(g 1 0 : ℂ) * τ' + g 1 1)).im := by
        have h : (((MO481413Disproof.conjSL g) • (⟨τ', hτ'⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
            ((g 0 0 : ℂ) * τ' - g 0 1) / (-(g 1 0 : ℂ) * τ' + g 1 1) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply]
          rcases MO481413Disproof.conjSL_coe g with ⟨c00, c01, c10, c11⟩
          rw [c00, c01, c10, c11]
          simp [sub_eq_add_neg]
        have him : 0 < (((MO481413Disproof.conjSL g) • (⟨τ', hτ'⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ).im :=
          ((MO481413Disproof.conjSL g) • (⟨τ', hτ'⟩ : UpperHalfPlane)).im_pos
        rwa [h] at him
      rw [MO481413Disproof.Zfun_aCoeff_eq_Zbos h1 h2,
        MO481413Disproof.Zfun_aCoeff_eq_Zbos hτ hτ',
        MO481413Disproof.Zbos_SL2Z_inv g τ τ' hτ hτ'])
  obtain ⟨τ, τ', hτ, hτ', hgt⟩ := MO481413Disproof.exists_ford_pair_large C
  exact not_lt_of_ge (hC τ τ' hτ hτ') hgt
