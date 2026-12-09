import OMAStatements.S_oeis_a274600
import Mathlib

-- Problem: A274600: Coefficients in an asymptotic expansion of sequence A002893.
-- Upstream: formal-conjectures statements/oeis-a274600.lean:0 (declaration OMA.S_oeis_a274600.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The telescoping certificate gives the recurrence for A002893.
section

open OMA.S_oeis_a274600

private def Pc (n k : ℚ) : ℚ := (8) * n ^ 0 * k ^ 3 + (-3) * n ^ 0 * k ^ 4 + (20) * n ^ 1 * k ^ 3 + (-6) * n ^ 1 * k ^ 4 + (16) * n ^ 2 * k ^ 3 + (-3) * n ^ 2 * k ^ 4 + (4) * n ^ 3 * k ^ 3

private def H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) /
  (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 2

private lemma c1 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
  have h := Nat.choose_mul_succ_eq (n + 1) k
  have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  field_simp; linarith

private lemma c0 (n k : ℕ) (hk : k ≤ n + 2) :
    (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · have hk2 : k = n + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; ring
  · have h1 := Nat.choose_mul_succ_eq n k
    have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [c1 n k hk] at h'
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at h' ⊢; linear_combination h'

private lemma cs (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) k
  have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma cb (k : ℕ) : ((2 * (k + 1)).choose (k + 1) : ℚ) = ((2 * k).choose k : ℚ) * (4 * k + 2) / (k + 1) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) = 2 * (2 * k + 1) * ((2 * k).choose k : ℚ) := by
    exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma term (n k : ℕ) (hk : k ≤ n + 2) :
    -9 * ((n : ℚ) + 1) ^ 2 * ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      + (10 * (n : ℚ) ^ 2 + 30 * n + 23) * (((n + 1).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      - ((n : ℚ) + 2) ^ 2 * (((n + 2).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ)) = H n (k + 1) - H n k := by
  unfold H
  rw [cs n k hk, c0 n k hk, c1 n k hk, cb k]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  unfold Pc
  push_cast
  field_simp
  ring

private lemma ext_sum (n e : ℕ) : (A002893 n : ℚ) =
    ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ)) := by
  induction e with
  | zero => unfold A002893; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem a002893_recurrence (n : ℕ) : ((n : ℚ) + 2) ^ 2 * A002893 (n + 2) =
    (10 * (n : ℚ) ^ 2 + 30 * n + 23) * A002893 (n + 1) - 9 * ((n : ℚ) + 1) ^ 2 * A002893 n := by
  have htel := Finset.sum_range_sub (H n) (n + 3)
  have hsum : ∑ k ∈ Finset.range (n + 3), (-9 * ((n : ℚ) + 1) ^ 2 * ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      + (10 * (n : ℚ) ^ 2 + 30 * n + 23) * (((n + 1).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      - ((n : ℚ) + 2) ^ 2 * (((n + 2).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))) = H n (n + 3) - H n 0 := by
    rw [← htel]
    exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
  have h0 : H n 0 = 0 := by simp [H, Pc]
  have h3 : H n (n + 3) = 0 := by simp [H]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h3] at hsum
  rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
    show n + 2 + 1 + 0 = n + 3 by omega]
  linarith

end

-- The expansion hypothesis identifies each coefficient by a limit.
section

open Filter Asymptotics
open scoped Topology

namespace OMA.S_oeis_a274600

theorem expansion_coeff_limit {c : ℕ → ℝ} (hc : IsExpansion c) (k : ℕ) :
    Tendsto (fun n : ℕ => (4 * (n : ℝ)) ^ k *
      ((A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) -
        ∑ j ∈ Finset.range k, c j / (4 * (n : ℝ)) ^ j)) atTop (𝓝 (c k)) := by
  let r : ℕ → ℝ := fun n =>
    (A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) -
      ∑ j ∈ Finset.range (k + 1), c j / (4 * (n : ℝ)) ^ j
  have hbig := (isBigO_refl (fun n : ℕ => (4 * (n : ℝ)) ^ k) atTop).mul (hc (k + 1))
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hs : (fun n : ℕ => (4 * (n : ℝ)) ^ k * r n) =O[atTop]
      (fun n : ℕ => (4 : ℝ) ^ k * (n : ℝ)⁻¹) := by
    refine hbig.congr' EventuallyEq.rfl ?_
    filter_upwards [hn] with n hn
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_pow, pow_succ]
    field_simp
  have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hz' : Tendsto (fun n : ℕ => (4 : ℝ) ^ k * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ) ^ k)).mul hz
  have hzero := (isLittleO_one_iff ℝ).mp (hs.trans_isLittleO ((isLittleO_one_iff ℝ).mpr hz'))
  apply (tendsto_congr' ?_).mp (by simpa using hzero.add (tendsto_const_nhds (x := c k)))
  filter_upwards [hn] with n hn
  dsimp [r]
  rw [Finset.sum_range_succ]
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : (4 * (n : ℝ)) ^ k ≠ 0 := by positivity
  field_simp
  ring

end OMA.S_oeis_a274600

end

-- A logarithmic Abelian limit identifies the limit of the normalized coefficients.
section

open Filter Topology Set Asymptotics Finset

namespace A274600

theorem tendsto_neg_log_one_sub :
    Tendsto (fun x : ℝ => -Real.log (1 - x)) (𝓝[<] 1) atTop := by
  apply tendsto_neg_atBot_atTop.comp
  apply Real.tendsto_log_nhdsGT_zero.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (mem_Iio.mp hx)

theorem log_series_limit {f : ℕ → ℝ} {l : ℝ}
    (hf : Tendsto (fun n : ℕ => (n + 1 : ℝ) * f (n + 1)) atTop (𝓝 l)) :
    Tendsto (fun x : ℝ => (∑' n : ℕ, f n * x ^ n) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 l) := by
  have hf' : Tendsto (fun n : ℕ => (n + 1 : ℝ) * f (n + 1) - l) atTop (𝓝 0) := by
    simpa using hf.sub_const l
  have hxs : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hlog := tendsto_neg_log_one_sub
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : ∀ᶠ n : ℕ in atTop, ‖(n + 1 : ℝ) * f (n + 1) - l‖ ≤ δ :=
    ((Metric.tendsto_nhds.mp hf') δ hδ).mono fun n hn => by
      simpa [Real.dist_eq] using hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  let e : ℕ → ℝ := fun n => f (n + 1) - l / (n + 1 : ℝ)
  have htail (n : ℕ) (hn : N ≤ n) : ‖e n‖ ≤ δ / (n + 1 : ℝ) := by
    have hn' : 0 < (n + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hn', ← Real.norm_of_nonneg hn'.le, ← norm_mul]
    suffices heq : e n * (n + 1 : ℝ) = (n + 1 : ℝ) * f (n + 1) - l by rw [heq]; exact hN n hn
    change (f (n+1) - l / (n + 1 : ℝ)) * (n + 1) = (n + 1 : ℝ) * f (n+1) - l
    field_simp
  let M : ℝ := ‖f 0‖ + ∑ n ∈ range N, ‖e n‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlarge : ∀ᶠ x : ℝ in 𝓝[<] 1, M / δ < -Real.log (1 - x) :=
    hlog (eventually_gt_atTop _)
  filter_upwards [hxs, hlarge] with x hx hxl
  have hlogpos : 0 < -Real.log (1 - x) :=
    neg_pos.mpr (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
  let g : ℕ → ℝ := fun n => x ^ (n + 1) / (n + 1 : ℝ)
  have hg : HasSum g (-Real.log (1 - x)) := by
    simpa [g, Nat.cast_add] using Real.hasSum_pow_div_log_of_abs_lt_one
      (by simpa [abs_of_pos hx.1] using hx.2)
  have hg0 (n) : 0 ≤ g n := by dsimp [g]; exact div_nonneg (pow_nonneg hx.1.le _) (by positivity)
  have hbound (n : ℕ) (hn : N ≤ n) : ‖e n * x ^ (n + 1)‖ ≤ δ * g n := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
    calc
      _ ≤ (δ / (n + 1 : ℝ)) * x ^ (n + 1) := mul_le_mul_of_nonneg_right (htail n hn) (pow_nonneg hx.1.le _)
      _ = _ := by dsimp [g]; ring
  have he : Summable (fun n => e n * x ^ (n + 1)) :=
    (hg.summable.mul_left δ).of_norm_bounded_eventually_nat
      (eventually_atTop.mpr ⟨N, hbound⟩)
  have hsum : ∑' n, ‖e (n + N) * x ^ (n + N + 1)‖ ≤ δ * (-Real.log (1 - x)) := by
    have h1 := Summable.tsum_le_tsum (fun n => hbound (n + N) (by omega))
      (by
        apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => hbound (n + N) (by omega))
          ((hg.summable.mul_left δ).comp_injective (add_left_injective N)))
      ((hg.summable.mul_left δ).comp_injective (add_left_injective N))
    apply h1.trans
    rw [← (hg.mul_left δ).tsum_eq, ← (hg.summable.mul_left δ).sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (sum_nonneg fun n _ => mul_nonneg hδ.le (hg0 n))
  have hfin : ‖∑ n ∈ range N, e n * x ^ (n + 1)‖ ≤ ∑ n ∈ range N, ‖e n‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro n _
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have hrem : ‖f 0 + ∑' n, e n * x ^ (n + 1)‖ ≤ M + δ * (-Real.log (1 - x)) := by
    have hn : Summable (fun n => ‖e (n + N) * x ^ (n + N + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound (n + N) (by omega))
        ((hg.summable.mul_left δ).comp_injective (add_left_injective N))
    rw [← he.sum_add_tsum_nat_add N, ← add_assoc]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add_right hfin _))
      ((norm_tsum_le_tsum_norm hn).trans hsum))
  have hf_eq (n : ℕ) : f (n + 1) * x ^ (n + 1) = e n * x ^ (n + 1) + l * g n := by
    dsimp [e, g]; ring
  have hfx : Summable (fun n : ℕ => f n * x ^ n) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hf_eq]
    exact he.add (hg.summable.mul_left l)
  rw [Real.dist_eq, sub_zero, abs_norm, ← hfx.sum_add_tsum_nat_add 1]
  simp only [sum_range_one, pow_zero, mul_one, hf_eq]
  rw [he.tsum_add (hg.summable.mul_left l), (hg.mul_left l).tsum_eq, ← add_assoc,
    add_div, mul_div_cancel_right₀ _ hlogpos.ne', add_sub_cancel_right, norm_div,
    Real.norm_of_nonneg hlogpos.le, div_lt_iff₀ hlogpos]
  apply hrem.trans_lt
  have hlt : M < δ * (-Real.log (1 - x)) := by linarith [(div_lt_iff₀ hδ).mp hxl]
  dsimp [δ] at *
  linarith

end A274600

end

section

open Filter Topology FormalMultilinearSeries Finset
open scoped PowerSeries

namespace A274600

section Taylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

noncomputable def Taylor (f : 𝕜 → 𝕜) : 𝕜⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : 𝕜)

@[simp] theorem coeff_Taylor (f : 𝕜 → 𝕜) (n : ℕ) :
    PowerSeries.coeff n (Taylor f) = iteratedDeriv n f 0 / (n.factorial : 𝕜) :=
  PowerSeries.coeff_mk n _

theorem taylor_congr {f g : 𝕜 → 𝕜} (h : f =ᶠ[𝓝 0] g) :
    Taylor f = Taylor g := by
  ext n
  simp [h.iteratedDeriv_eq n]

theorem taylor_mul [CompleteSpace 𝕜] [CharZero 𝕜] {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    Taylor (fun x => f x * g x) = Taylor f * Taylor g := by
  ext n
  rw [coeff_Taylor, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    show (∑ p ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (Taylor f) * PowerSeries.coeff p.2 (Taylor g)) =
      ∑ i ∈ range (n + 1), PowerSeries.coeff i (Taylor f) * PowerSeries.coeff (n-i) (Taylor g)
      from Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : 𝕜) * (i.factorial : 𝕜) * ((n-i).factorial : 𝕜) =
      (n.factorial : 𝕜) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  simp only [coeff_Taylor]
  field_simp [Nat.factorial_ne_zero]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

theorem taylor_add [CompleteSpace 𝕜] {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    Taylor (fun x => f x + g x) = Taylor f + Taylor g := by
  ext n
  simp [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem taylor_sub [CompleteSpace 𝕜] {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    Taylor (fun x => f x - g x) = Taylor f - Taylor g := by
  ext n
  simp [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem taylor_const (c : 𝕜) : Taylor (fun _ : 𝕜 => c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [iteratedDeriv_succ', PowerSeries.coeff_C]

theorem taylor_id [CharZero 𝕜] : Taylor (fun x : 𝕜 => x) = PowerSeries.X := by
  ext n
  simp only [coeff_Taylor, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split <;> simp_all

theorem taylor_deriv [CharZero 𝕜] (f : 𝕜 → 𝕜) : Taylor (deriv f) = PowerSeries.derivative 𝕜 (Taylor f) := by
  ext n
  simp only [coeff_Taylor, PowerSeries.coeff_derivative, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero, Nat.cast_add_one_ne_zero]

theorem taylor_eq_series [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} {a : ℕ → 𝕜}
    (h : HasFPowerSeriesAt f (ofScalars 𝕜 a) 0) : Taylor f = PowerSeries.mk a := by
  ext n
  obtain ⟨r, hr⟩ := h
  have heq := hr.factorial_smul (1 : 𝕜) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at heq
  rw [coeff_Taylor, PowerSeries.coeff_mk, ← heq]
  simp only [ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

theorem analytic_coeff_series [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} (h : AnalyticAt 𝕜 f 0) :
    HasFPowerSeriesAt f (ofScalars 𝕜 fun n => PowerSeries.coeff n (Taylor f)) 0 := by
  obtain ⟨p, hp⟩ := h
  have hform : ofScalars 𝕜 p.coeff = p := by
    ext n
    rw [ofScalars, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [p.apply_eq_prod_smul_coeff]
    simp [mul_comm]
  have ht := taylor_eq_series (hform ▸ hp)
  simpa [ht, hform] using hp

end Taylor

end A274600

end

-- The recurrence for the differentiated series gives summable coefficient differences.
section

open Finset Filter Topology

namespace A274600

private theorem sum_conv_le (a b : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable a) (m : ℕ) :
    (∑ n ∈ range m, ∑ p ∈ antidiagonal n, a p.1 * b p.2) ≤
      (∑' i, a i) * (∑ j ∈ range m, b j) := by
  let B : ℕ → ℝ := (↑(range m) : Set ℕ).indicator b
  have hB : Summable B := summable_of_ne_finset_zero (s := range m) fun _ h =>
    Set.indicator_of_notMem h _
  have hsum : (∑' j, B j) = ∑ j ∈ range m, b j := by
    rw [tsum_eq_sum (s := range m) (fun i hi => Set.indicator_of_notMem hi _)]
    exact sum_congr rfl (fun i hi => Set.indicator_of_mem hi _)
  have heq (n : ℕ) (hn : n ∈ range m) :
      (∑ p ∈ antidiagonal n, a p.1 * b p.2) =
        (∑ p ∈ antidiagonal n, a p.1 * B p.2) := by
    apply sum_congr rfl
    intro p hp
    have hp' := mem_antidiagonal.mp hp
    have hb' : p.2 ∈ range m := mem_range.mpr (by have := mem_range.mp hn; omega)
    rw [show B p.2 = b p.2 from Set.indicator_of_mem (show p.2 ∈ (↑(range m) : Set ℕ) from hb') _]
  rw [sum_congr rfl heq, ← hsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (by simpa [Real.norm_of_nonneg (ha0 _)] using ha)
      (by
        have hB0 : ∀ i, 0 ≤ B i := fun i => Set.indicator_nonneg (fun _ _ => hb0 _) _
        simpa only [Real.norm_of_nonneg (hB0 _)] using hB)]
  refine Summable.sum_le_tsum _ (fun n _ => ?_) ?_
  · exact sum_nonneg fun p _ => mul_nonneg (ha0 _) (Set.indicator_nonneg (fun _ _ => hb0 _) _)
  · apply summable_sum_mul_antidiagonal_of_summable_norm'
    · simpa only [Real.norm_of_nonneg (ha0 _)] using ha
    · exact ha
    · have hB0 : ∀ i, 0 ≤ B i := fun i => Set.indicator_nonneg (fun _ _ => hb0 _) _
      simpa only [Real.norm_of_nonneg (hB0 _)] using hB
    · exact hB

theorem normalized_coeff_converges {𝕜 : Type*} [RCLike 𝕜] (a b f : ℕ → 𝕜)
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hrec : ∀ n : ℕ, (n + 1 : 𝕜) * (((n+1 : ℕ) : 𝕜) * f (n+1) - (n : 𝕜) * f n) =
      ∑ p ∈ antidiagonal n, (a p.1 * (((p.2+1 : ℕ) : 𝕜) * f (p.2+1) - (p.2 : 𝕜) * f p.2) +
        b p.1 * f p.2)) :
    ∃ l : 𝕜, Tendsto (fun n : ℕ => (n : 𝕜) * f n) atTop (𝓝 l) := by
  let d : ℕ → 𝕜 := fun n => n * f n
  let u : ℕ → 𝕜 := fun n => d (n+1) - d n
  let U : ℕ → ℝ := fun m => ∑ i ∈ range m, ‖u i‖
  let A : ℝ := ∑' i, ‖a i‖
  let B : ℝ := ∑' i, ‖b i‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hU (m : ℕ) : 0 ≤ U m := sum_nonneg fun _ _ => norm_nonneg _
  have htel (n : ℕ) : ∑ i ∈ range n, u i = d n := by
    simpa [u, d] using sum_range_sub d n
  have hdn {n m : ℕ} (hn : n ≤ m) : ‖d n‖ ≤ U m := by
    rw [← htel]
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun _ _ _ => norm_nonneg _))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (A + B) + 1)
  have hN0 : 0 < (N : ℝ) := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  let v : ℕ → ℝ := fun j => ‖f j‖ / (j + 1)
  have hv0 (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  have hv (m : ℕ) (hm : N ≤ m) :
      (∑ j ∈ range m, v j) ≤ (∑ j ∈ range N, v j) + U m / N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [sum_range_add]
    apply add_le_add_right
    calc
      (∑ j ∈ range k, v (N+j)) ≤
          ∑ j ∈ range k, U (N+k) * ((↑(N+j) : ℝ)⁻¹ - ((↑(N+j) : ℝ)+1)⁻¹) := by
        apply sum_le_sum
        intro j hj
        have hjm : N+j ≤ N+k := Nat.add_le_add_left (Nat.le_of_lt (mem_range.mp hj)) N
        have hjp : 0 < (↑(N+j) : ℝ) := by exact_mod_cast (show 0 < N+j by omega)
        have hjd := hdn hjm
        simp only [d, norm_mul, RCLike.norm_natCast] at hjd
        dsimp [v]
        rw [div_le_iff₀ (by positivity : (0:ℝ)<(↑(N+j):ℝ)+1)]
        have heq : (U (N+k) * ((↑(N+j) : ℝ)⁻¹ - ((↑(N+j) : ℝ)+1)⁻¹)) *
            ((↑(N+j) : ℝ)+1) = U (N+k) / ↑(N+j) := by
          field_simp
          ring
        rw [heq, le_div_iff₀ hjp]
        simpa [mul_comm] using hjd
      _ = U (N+k) * ((N : ℝ)⁻¹ - ((↑(N+k) : ℝ))⁻¹) := by
        rw [← mul_sum]
        congr 1
        have ht := sum_range_sub (fun j : ℕ => -((↑(N+j) : ℝ))⁻¹) k
        simpa [Nat.cast_add, add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using ht
      _ ≤ U (N+k) / N := by
        rw [div_eq_mul_inv]
        gcongr
        exact sub_le_self _ (by positivity)
  let av : ℕ → ℝ := fun n => ∑ p ∈ antidiagonal n, ‖a p.1‖ * ‖u p.2‖
  let bv : ℕ → ℝ := fun n => ∑ p ∈ antidiagonal n, ‖b p.1‖ * v p.2
  have hav (n : ℕ) : 0 ≤ av n := sum_nonneg fun _ _ => by positivity
  have hbv (n : ℕ) : 0 ≤ bv n := sum_nonneg fun _ _ => by dsimp [v]; positivity
  have hu (n : ℕ) (hn : N ≤ n) : ‖u n‖ ≤ av n / (N : ℝ) + bv n := by
    have hpos : 0 < (n + 1 : ℝ) := by positivity
    have h := congrArg norm (hrec n)
    have h' : (n+1 : ℝ) * ‖u n‖ ≤
        ∑ p ∈ antidiagonal n, (‖a p.1‖ * ‖u p.2‖ + ‖b p.1‖ * ‖f p.2‖) := by
      rw [← Nat.cast_add_one, norm_mul, RCLike.norm_natCast] at h
      change (↑(n+1) : ℝ) * ‖u n‖ = _ at h
      rw [← Nat.cast_add_one, h]
      exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => by
        simpa [u, d, norm_mul] using
          (norm_add_le (a p.1 * u p.2) (b p.1 * f p.2)))
    calc
      ‖u n‖ ≤ (∑ p ∈ antidiagonal n,
          (‖a p.1‖ * ‖u p.2‖ + ‖b p.1‖ * ‖f p.2‖)) / (n+1 : ℝ) :=
        (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using h')
      _ ≤ av n / (N : ℝ) + bv n := by
        rw [sum_add_distrib, add_div]
        apply add_le_add
        · exact div_le_div_of_nonneg_left (hav n) hN0 (by exact_mod_cast (show N ≤ n+1 by omega))
        · rw [sum_div]
          apply sum_le_sum
          intro p hp
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          dsimp [v]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (by have := mem_antidiagonal.mp hp; exact_mod_cast (show p.2+1 ≤ n+1 by omega))
  have hmajor (m : ℕ) (hm : N ≤ m) :
      U m ≤ U N + (A * U m) / N + B * ((∑ j ∈ range N, v j) + U m / N) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have ht : (∑ j ∈ range k, ‖u (N+j)‖) ≤
        (∑ j ∈ range k, (av (N+j) / (N : ℝ) + bv (N+j))) :=
      sum_le_sum fun j _ => hu _ (by omega)
    have htail : (∑ j ∈ range k, (av (N+j) / (N : ℝ) + bv (N+j))) ≤
        (∑ j ∈ range m, (av j / (N : ℝ) + bv j)) := by
      rw [hk, sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ =>
        add_nonneg (div_nonneg (hav _) hN0.le) (hbv _))
    have hs : U m ≤ U N + ∑ j ∈ range m, (av j / (N : ℝ) + bv j) := by
      have h := add_le_add_right (ht.trans htail) (U N)
      change (∑ i ∈ range m, ‖u i‖) ≤ _
      rw [hk, sum_range_add]
      simpa only [hk] using h
    refine hs.trans ?_
    rw [sum_add_distrib, ← sum_div, add_assoc]
    apply add_le_add_right
    exact add_le_add
      (div_le_div_of_nonneg_right (sum_conv_le _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ha m) hN0.le)
      ((sum_conv_le _ _ (fun _ => norm_nonneg _) hv0 hb m).trans
        (mul_le_mul_of_nonneg_left (hv m hm) hB))
  have hfactor : (A+B) / (N : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hN0]; linarith
  have hbounded (m : ℕ) : U m ≤ 2 * (U N + B * (∑ j ∈ range N, v j)) := by
    by_cases hm : N ≤ m
    · have h := hmajor m hm
      have hmul := mul_le_mul_of_nonneg_right hfactor (hU m)
      linarith only [h, hmul, show (A+B) / (N : ℝ) * U m = A * U m / (N : ℝ) + B * (U m / N) by ring,
        mul_add B (∑ j ∈ range N, v j) (U m / N)]
    · have hp : U m ≤ U N :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _
      have := mul_nonneg hB (sum_nonneg (s := range N) fun j _ => hv0 j)
      linarith [hU N]
  have hs : Summable fun n => ‖u n‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hbounded
  refine ⟨∑' n, u n, ?_⟩
  simpa only [htel, d] using hs.of_norm.hasSum.tendsto_sum_nat

end A274600

end

-- Stirling gives the logarithmic asymptotic of the hypergeometric kernel.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries

namespace A274600

noncomputable def hgCoeff (n : ℕ) : ℝ :=
  ((3*n).factorial : ℝ) / (27^n * (n.factorial : ℝ)^3)

theorem hgCoeff_succ (n : ℕ) :
    ((n : ℝ) + 1)^2 * hgCoeff (n + 1) =
      ((n : ℝ) + 1/3) * ((n : ℝ) + 2/3) * hgCoeff n := by
  unfold hgCoeff
  rw [show 3*(n+1) = 3*n+1+1+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (27 : ℝ)]
  field_simp
  ring

theorem hgCoeff_nonneg (n : ℕ) : 0 ≤ hgCoeff n := by unfold hgCoeff; positivity

theorem hgCoeff_le_one (n : ℕ) : hgCoeff n ≤ 1 := by
  induction n with
  | zero => norm_num [hgCoeff]
  | succ n ih =>
    have hp : 0 < ((n : ℝ) + 1)^2 := by positivity
    rw [← mul_le_mul_iff_right₀ hp, hgCoeff_succ]
    calc
      _ ≤ ((n : ℝ) + 1/3) * ((n : ℝ) + 2/3) * 1 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem hgCoeff_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * hgCoeff n) atTop
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  have h3 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hlim := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp h3).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 3) (pow_ne_zero 3 hp.ne')
  have ht := (tendsto_const_nhds (x := Real.sqrt 3 / 2)).mul hlim
  have ht' : Tendsto (fun n : ℕ => (Real.sqrt 3 / 2) *
      (Stirling.stirlingSeq (3*n) / Stirling.stirlingSeq n ^ 3)) atTop
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
    have heq : Real.sqrt 3 / 2 * (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 3) =
        Real.sqrt 3 / (2 * Real.pi) := by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
      field_simp
    simpa [Function.comp_def, heq] using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)
  have hsqrt : Real.sqrt (2 * (↑(3*n) : ℝ)) = Real.sqrt 3 * Real.sqrt (2 * n) := by
    push_cast
    rw [show 2 * (3 * (n : ℝ)) = 3 * (2*n) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hpow : ((↑(3*n) : ℝ) / Real.exp 1) ^ (3*n) =
      27^n * ((((n : ℝ) / Real.exp 1)^n) ^ 3) := by
    push_cast
    rw [show 3 * (n : ℝ) / Real.exp 1 = 3 * ((n : ℝ) / Real.exp 1) by ring,
      Nat.mul_comm 3 n, pow_mul, mul_pow, mul_pow, ← pow_mul (3 : ℝ), Nat.mul_comm n 3, pow_mul (3 : ℝ)]
    norm_num
  simp only [Stirling.stirlingSeq, hgCoeff, hsqrt, hpow]
  have hs2 : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  let u := ((n : ℝ) / Real.exp 1)^n
  have hu : 0 < u := by dsimp [u]; positivity
  change Real.sqrt 3 / 2 * (↑(3*n).factorial / (Real.sqrt 3 * Real.sqrt (2*n) * (27^n * u^3)) /
    (↑n.factorial / (Real.sqrt (2*n) * u))^3) = ↑n * (↑(3*n).factorial / (27^n * ↑n.factorial^3))
  field_simp
  nlinarith only [hsq]

noncomputable def HG (z : ℂ) : ℂ :=
  ofScalarsSum (𝕜 := ℂ) (fun n => (hgCoeff n : ℂ)) z

noncomputable def HGR (x : ℝ) : ℝ := ∑' n, hgCoeff n * x^n

theorem hg_real (x : ℝ) : HG x = (HGR x : ℂ) := by
  rw [HG, ofScalars_sum_eq, HGR, Complex.ofReal_tsum]
  simp [smul_eq_mul]

theorem series_radius_of_bound {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a : ℕ → 𝕜} {C : ℝ} (h : ∀ n, ‖a n‖ ≤ C) :
    1 ≤ (ofScalars 𝕜 a).radius := by
  simpa using (ofScalars 𝕜 a).le_radius_of_bound C (r := 1) (by
    intro n
    simpa [ofScalars_norm] using h n)

theorem hg_radius : 1 ≤ (ofScalars ℂ fun n => (hgCoeff n : ℂ)).radius :=
  series_radius_of_bound (fun n => by
    simpa [Real.norm_of_nonneg (hgCoeff_nonneg n)] using hgCoeff_le_one n)

theorem hg_hasSeries :
    HasFPowerSeriesAt HG (ofScalars ℂ (fun n => (hgCoeff n : ℂ))) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := ofScalars ℂ (fun n => (hgCoeff n : ℂ))
  have hpos : 0 < p.radius := zero_lt_one.trans_le hg_radius
  exact (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt

theorem hg_analytic : AnalyticOnNhd ℂ HG (Metric.ball 0 1) := by
  intro z hz
  apply FormalMultilinearSeries.analyticOnNhd
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [Metric.mem_eball, edist_zero_right]
  exact (by rw [← ofReal_norm, ENNReal.ofReal_lt_one]; exact hz' : ‖z‖ₑ < (1 : ENNReal)).trans_le hg_radius

theorem hg_log_limit :
    Tendsto (fun x : ℝ => HGR x / (-Real.log (1 - x))) (𝓝[<] 1)
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) :=
  log_series_limit (by
    simpa [Function.comp_def, Nat.cast_add_one] using hgCoeff_limit.comp (tendsto_add_atTop_nat 1))

theorem hg_value_zero : HG 0 = 1 := by simp [HG, hgCoeff]

private theorem hg_series_ode :
    let p := PowerSeries.mk fun n => (hgCoeff n : ℂ)
    let D := PowerSeries.derivative ℂ
    D (X * (1 - X) * D p) - C (2/9) * p = 0 := by
  dsimp
  ext n
  rw [map_sub, map_zero, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  rw [show X * (1 - X) * PowerSeries.derivative ℂ (PowerSeries.mk (fun n => (hgCoeff n : ℂ))) =
      X * ((1 - X) * PowerSeries.derivative ℂ (PowerSeries.mk (fun n => (hgCoeff n : ℂ)))) by ring,
      PowerSeries.coeff_succ_X_mul, sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative]
  have heq : (PowerSeries.coeff n) (X * PowerSeries.derivative ℂ
      (PowerSeries.mk fun n => (hgCoeff n : ℂ))) = (n : ℂ) * hgCoeff n := by
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]
  rw [heq]
  simp only [PowerSeries.coeff_mk]
  have h : ((n : ℂ) + 1)^2 * (hgCoeff (n+1) : ℂ) =
      ((n : ℂ) + 1/3) * ((n : ℂ) + 2/3) * (hgCoeff n : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using congrArg Complex.ofReal (hgCoeff_succ n)
  linear_combination h

theorem hg_ode :
    ∀ᶠ z : ℂ in 𝓝 0, z * (1-z) * deriv (deriv HG) z +
      (1-2*z) * deriv HG z - (2/9) * HG z = 0 := by
  have hh := hg_hasSeries.analyticAt
  let f : ℂ → ℂ := fun z => z * (1-z) * deriv HG z
  let g : ℂ → ℂ := fun z => deriv f z - (2/9) * HG z
  have hprod : AnalyticAt ℂ (fun z : ℂ => z*(1-z)) 0 := by fun_prop
  have hsub : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
  have hf : AnalyticAt ℂ f 0 := hprod.mul hh.deriv
  have hHg : AnalyticAt ℂ (fun z : ℂ => (2/9) * HG z) 0 := analyticAt_const.mul hh
  have hg : AnalyticAt ℂ g 0 := hf.deriv.sub hHg
  have ht : Taylor g = 0 := by
    have h1 : Taylor (fun z : ℂ => z * (1-z)) = X * (1-X) := by
      rw [taylor_mul (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z) 0) hsub, taylor_id,
        taylor_sub (by fun_prop : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0)
          (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z) 0), taylor_id, taylor_const, map_one]
    change Taylor (fun z => deriv f z - (fun w => (2/9) * HG w) z) = 0
    rw [taylor_sub hf.deriv hHg, taylor_mul (by fun_prop : AnalyticAt ℂ (fun _ : ℂ => (2/9 : ℂ)) 0) hh,
      taylor_const, taylor_deriv, show Taylor f = X * (1-X) * PowerSeries.derivative ℂ (Taylor HG) by
        dsimp [f]
        rw [taylor_mul hprod hh.deriv, h1, taylor_deriv],
      taylor_eq_series hg_hasSeries]
    exact hg_series_ode
  have h := hasFPowerSeriesAt_iff.mp (analytic_coeff_series hg)
  filter_upwards [h, hh.eventually_analyticAt] with z hz hz'
  have hgz : g z = 0 := by simpa [ht] using hz.tsum_eq.symm
  have hz1 := hz'.deriv.differentiableAt
  have hdf : deriv f z = z*(1-z)*deriv (deriv HG) z + (1-2*z)*deriv HG z := by
    dsimp [f]
    rw [deriv_fun_mul (by fun_prop) hz1, deriv_fun_mul (by fun_prop) (by fun_prop),
      deriv_fun_sub (by fun_prop) (by fun_prop)]
    simp
    ring
  simpa [g, hdf] using hgz

end A274600

end

-- Two substitutions in the hypergeometric equation give the generating equations.
section

open Filter Topology Set

namespace A274600

theorem deriv2_mul_comp {q v H q₁ v₁ : ℂ → ℂ} {x q₂ v₂ : ℂ}
    (hq : ∀ᶠ z in 𝓝 x, HasDerivAt q (q₁ z) z)
    (hv : ∀ᶠ z in 𝓝 x, HasDerivAt v (v₁ z) z)
    (hq' : HasDerivAt q₁ q₂ x) (hv' : HasDerivAt v₁ v₂ x)
    (hH : AnalyticAt ℂ H (v x)) :
    deriv (fun z => q z * H (v z)) x =
      q₁ x * H (v x) + q x * (deriv H (v x) * v₁ x) ∧
    deriv (deriv (fun z => q z * H (v z))) x =
      q₂*H (v x) + (2*q₁ x*v₁ x + q x*v₂)*deriv H (v x) +
        q x*(v₁ x)^2*deriv (deriv H) (v x) := by
  have hq0 := hq.self_of_nhds
  have hv0 := hv.self_of_nhds
  have hHV := hH.differentiableAt.hasDerivAt.comp x hv0
  have hDV := hH.deriv.differentiableAt.hasDerivAt.comp x hv0
  have hall : deriv (fun z => q z * H (v z)) =ᶠ[𝓝 x]
      (fun z => q₁ z * H (v z) + q z * (deriv H (v z) * v₁ z)) := by
    have hH' := hv0.continuousAt hH.eventually_analyticAt
    filter_upwards [hq, hv, hH'] with z hqz hvz hHz
    have hh := hqz.mul (hHz.differentiableAt.hasDerivAt.comp z hvz)
    exact hh.deriv
  refine ⟨hall.self_of_nhds, ?_⟩
  rw [hall.deriv_eq]
  have h := (hq'.mul hHV).add (hq0.mul (hDV.mul hv'))
  erw [h.deriv]
  simp [Function.comp_def]
  ring

noncomputable def generatingArgument (z : ℂ) : ℂ :=
  27*z^2*(1-z)/(1-3*z)^3

noncomputable def generatingWeight (z : ℂ) : ℂ := 1/(1-3*z)

noncomputable def generating (z : ℂ) : ℂ :=
  generatingWeight z * HG (generatingArgument z)

private theorem gen_weight_deriv {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt generatingWeight (3/(1-3*z)^2) z := by
  unfold generatingWeight
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  convert (hasDerivAt_const z (1:ℂ)).div hl hz using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem gen_weight_deriv2 {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt (fun w : ℂ => 3/(1-3*w)^2) (18/(1-3*z)^3) z := by
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  convert (hasDerivAt_const z (3:ℂ)).div (hl.pow 2) (pow_ne_zero 2 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem gen_arg_deriv {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt generatingArgument (54*z/(1-3*z)^4) z := by
  unfold generatingArgument
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  have hn := (((hasDerivAt_id z).pow 2).const_mul (27:ℂ)).mul
    ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z))
  convert hn.div (hl.pow 3) (pow_ne_zero 3 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem gen_arg_deriv2 {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt (fun w : ℂ => 54*w/(1-3*w)^4) (54*(1+9*z)/(1-3*z)^5) z := by
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  have hn := (hasDerivAt_id z).const_mul (54:ℂ)
  convert hn.div (hl.pow 4) (pow_ne_zero 4 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

theorem generatingArgument_zero : generatingArgument 0 = 0 := by simp [generatingArgument]

theorem generatingArgument_analytic {z : ℂ} (hz : 1-3*z ≠ 0) :
    AnalyticAt ℂ generatingArgument z := by
  unfold generatingArgument
  fun_prop (disch := positivity)

theorem generating_analytic {z : ℂ} (hz : 1-3*z ≠ 0)
    (hv : generatingArgument z ∈ Metric.ball 0 1) : AnalyticAt ℂ generating z := by
  have hq : AnalyticAt ℂ generatingWeight z := by unfold generatingWeight; fun_prop
  exact hq.mul ((hg_analytic _ hv).comp (generatingArgument_analytic hz))

theorem generating_ode :
    ∀ᶠ z : ℂ in 𝓝 0,
      (z*(1-z)*(1-9*z))*deriv (deriv generating) z +
      (1-20*z+27*z^2)*deriv generating z + (9*z-3)*generating z = 0 := by
  have hden : ∀ᶠ z : ℂ in 𝓝 0, 1-3*z ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1-3*z) 0 by fun_prop).eventually_ne
      (by norm_num : (1-3*(0:ℂ)) ≠ 0)
  have ha := generatingArgument_analytic (by norm_num : 1-3*(0:ℂ) ≠ 0)
  have hcont : Tendsto generatingArgument (𝓝 0) (𝓝 0) := by
    simpa [generatingArgument_zero] using ha.continuousAt.tendsto
  have hODE := hcont hg_ode
  have hball := hcont (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1))
  filter_upwards [hden, hODE, hball] with z hz hODEz hzball
  have hzd : ∀ᶠ w : ℂ in 𝓝 z, 1-3*w ≠ 0 :=
    (show ContinuousAt (fun w : ℂ => 1-3*w) z by fun_prop).eventually_ne hz
  obtain ⟨h1,h2⟩ := deriv2_mul_comp (hzd.mono fun _ => gen_weight_deriv)
    (hzd.mono fun _ => gen_arg_deriv) (gen_weight_deriv2 hz) (gen_arg_deriv2 hz) (hg_analytic _ hzball)
  change deriv generating z = _ at h1
  change deriv (deriv generating) z = _ at h2
  rw [h1,h2]
  unfold generating
  have heq : (z*(1-z)*(1-9*z))*(
      (18/(1-3*z)^3)*HG (generatingArgument z) +
      (2*(3/(1-3*z)^2)*(54*z/(1-3*z)^4) + generatingWeight z*(54*(1+9*z)/(1-3*z)^5))*
        deriv HG (generatingArgument z) +
      generatingWeight z*(54*z/(1-3*z)^4)^2*deriv (deriv HG) (generatingArgument z)) +
      (1-20*z+27*z^2)*((3/(1-3*z)^2)*HG (generatingArgument z) +
        generatingWeight z*(deriv HG (generatingArgument z)*(54*z/(1-3*z)^4))) +
      (9*z-3)*(generatingWeight z * HG (generatingArgument z)) =
      (108*z/(1-3*z)^3) * (generatingArgument z*(1-generatingArgument z)*
        deriv (deriv HG) (generatingArgument z) + (1-2*generatingArgument z)*
        deriv HG (generatingArgument z) - (2/9)*HG (generatingArgument z)) := by
    generalize HG (generatingArgument z) = a
    generalize deriv HG (generatingArgument z) = b
    generalize deriv (deriv HG) (generatingArgument z) = c
    unfold generatingArgument generatingWeight
    generalize hd : 1-3*z = d at hz ⊢
    field_simp [hz]
    rw [← hd]
    ring
  change _ * _ + _ * _ - _ * _ = 0 at hODEz
  rw [heq, hODEz, mul_zero]

noncomputable def densityArgument (y : ℂ) : ℂ :=
  y*(9-y)^2/(y+3)^3

noncomputable def densityWeight (y : ℂ) : ℂ := 1/(y+3)

noncomputable def density (y : ℂ) : ℂ := densityWeight y * HG (densityArgument y)

theorem densityArgument_nine : densityArgument 9 = 0 := by norm_num [densityArgument]

private theorem density_weight_deriv {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt densityWeight (-1/(z+3)^2) z := by
  unfold densityWeight
  convert (hasDerivAt_const z (1:ℂ)).div ((hasDerivAt_id z).add_const 3) hz using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem density_weight_deriv2 {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt (fun w : ℂ => -1/(w+3)^2) (2/(z+3)^3) z := by
  convert (hasDerivAt_const z (-1:ℂ)).div (((hasDerivAt_id z).add_const 3).pow 2)
    (pow_ne_zero 2 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem density_arg_deriv {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt densityArgument (27*(z-1)*(z-9)/(z+3)^4) z := by
  unfold densityArgument
  have hn := (hasDerivAt_id z).mul
    (((hasDerivAt_const z (9:ℂ)).sub (hasDerivAt_id z)).pow 2)
  convert hn.div (((hasDerivAt_id z).add_const 3).pow 3) (pow_ne_zero 3 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem density_arg_deriv2 {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt (fun w : ℂ => 27*(w-1)*(w-9)/(w+3)^4)
      (-54*(z^2-18*z+33)/(z+3)^5) z := by
  have hi := hasDerivAt_id z
  have hn := ((hi.sub_const 1).const_mul (27:ℂ)).mul (hi.sub_const 9)
  convert hn.div ((hi.add_const 3).pow 4) (pow_ne_zero 4 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

theorem densityArgument_analytic {z : ℂ} (hz : z+3 ≠ 0) :
    AnalyticAt ℂ densityArgument z := by
  unfold densityArgument
  fun_prop (disch := positivity)

theorem density_analytic {z : ℂ} (hz : z+3 ≠ 0)
    (hv : densityArgument z ∈ Metric.ball 0 1) : AnalyticAt ℂ density z := by
  have hq : AnalyticAt ℂ densityWeight z := by unfold densityWeight; fun_prop
  exact hq.mul ((hg_analytic _ hv).comp (densityArgument_analytic hz))

theorem density_ode :
    ∀ᶠ z : ℂ in 𝓝 9,
      (z*(z-1)*(z-9))*deriv (deriv density) z +
      (3*z^2-20*z+9)*deriv density z + (z-3)*density z = 0 := by
  have hden : ∀ᶠ z : ℂ in 𝓝 9, z+3 ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => z+3) 9 by fun_prop).eventually_ne
      (by norm_num : ((9:ℂ)+3) ≠ 0)
  have ha := densityArgument_analytic (by norm_num : (9:ℂ)+3 ≠ 0)
  have hcont : Tendsto densityArgument (𝓝 9) (𝓝 0) := by
    simpa [densityArgument_nine] using ha.continuousAt.tendsto
  have hODE := hcont hg_ode
  have hball := hcont (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1))
  filter_upwards [hden, hODE, hball] with z hz hODEz hzball
  have hzd : ∀ᶠ w : ℂ in 𝓝 z, w+3 ≠ 0 :=
    (show ContinuousAt (fun w : ℂ => w+3) z by fun_prop).eventually_ne hz
  obtain ⟨h1,h2⟩ := deriv2_mul_comp (hzd.mono fun _ => density_weight_deriv)
    (hzd.mono fun _ => density_arg_deriv) (density_weight_deriv2 hz)
    (density_arg_deriv2 hz) (hg_analytic _ hzball)
  change deriv density z = _ at h1
  change deriv (deriv density) z = _ at h2
  rw [h1,h2]
  unfold density
  have heq : (z*(z-1)*(z-9))*(
      (2/(z+3)^3)*HG (densityArgument z) +
      (2*(-1/(z+3)^2)*(27*(z-1)*(z-9)/(z+3)^4) +
        densityWeight z*(-54*(z^2-18*z+33)/(z+3)^5))*deriv HG (densityArgument z) +
      densityWeight z*(27*(z-1)*(z-9)/(z+3)^4)^2*deriv (deriv HG) (densityArgument z)) +
      (3*z^2-20*z+9)*((-1/(z+3)^2)*HG (densityArgument z) +
        densityWeight z*(deriv HG (densityArgument z)*(27*(z-1)*(z-9)/(z+3)^4))) +
      (z-3)*(densityWeight z * HG (densityArgument z)) =
      (27*(z-1)*(z-9)/(z+3)^3) * (densityArgument z*(1-densityArgument z)*
        deriv (deriv HG) (densityArgument z) + (1-2*densityArgument z)*
        deriv HG (densityArgument z) - (2/9)*HG (densityArgument z)) := by
    generalize HG (densityArgument z) = a
    generalize deriv HG (densityArgument z) = b
    generalize deriv (deriv HG) (densityArgument z) = c
    unfold densityArgument densityWeight
    field_simp
    ring
  change _ * _ + _ * _ - _ * _ = 0 at hODEz
  rw [heq, hODEz, mul_zero]

end A274600

end

-- The rescaled Borel equation has singular points at zero and one.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries NNReal ENNReal

namespace A274600

noncomputable def L : ℝ := Real.log 9

theorem L_pos : 0 < L := Real.log_pos (by norm_num)

theorem L_lt_four : L < 4 := by
  have h : Real.log (3 : ℝ) < 2 := by
    calc
      Real.log 3 < Real.log 4 := Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      _ < 2 := by have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith
  unfold L
  rw [show (9 : ℝ) = 3^2 by norm_num, Real.log_pow]
  norm_num
  linarith

noncomputable def E (z : ℂ) : ℂ := Complex.exp (-(L : ℂ) * z)

theorem E_analytic (z : ℂ) : AnalyticAt ℂ E z := by unfold E; fun_prop

theorem E_zero : E 0 = 1 := by simp [E]

theorem E_one : E 1 = 1 / 9 := by
  simp only [E, mul_one]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, L,
    Real.exp_log (by norm_num : (0:ℝ) < 9)]
  norm_num

theorem E_hasDeriv (z : ℂ) : HasDerivAt E (-(L : ℂ) * E z) z := by
  have hh : HasDerivAt E (E z * (-(L:ℂ))) z := by
    unfold E
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (-(L : ℂ))).cexp
  exact hh.congr_deriv (mul_comm _ _)

theorem E_deriv (z : ℂ) : deriv E z = -(L : ℂ) * E z := (E_hasDeriv z).deriv

private theorem exp_eq_one_small {z : ℂ} (hz : |z.im| < 2 * Real.pi)
    (h : Complex.exp z = 1) : z = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have h_im := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at h_im
  rw [h_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hz
  have h_n : |(n : ℝ)| < 1 := by
    by_contra! hcontra
    have h := mul_le_mul_of_nonneg_right hcontra (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith
  have hlo : -(1:ℤ) < n := by exact_mod_cast (abs_lt.mp h_n).1
  have hhi : n < (1:ℤ) := by exact_mod_cast (abs_lt.mp h_n).2
  have : n = 0 := by omega
  simp [hn, this]

private theorem E_eq_imp {z : ℂ} (hz : ‖z‖ < 3/2) {c : ℂ} (hc : c.im = 0)
    (h : E z = E c) : z = c := by
  have hsmall : |( -(L : ℂ) * z - (-(L : ℂ) * c)).im| < 2 * Real.pi := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, add_zero, hc, mul_zero, sub_zero,
      abs_mul, abs_neg, abs_of_pos L_pos]
    calc
      L * |z.im| ≤ L * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) L_pos.le
      _ < 4 * (3/2) := (mul_lt_mul_of_pos_left hz L_pos).trans
        (mul_lt_mul_of_pos_right L_lt_four (by norm_num))
      _ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he := exp_eq_one_small hsmall (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp h)
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast L_pos.ne'
  exact (mul_left_cancel₀ (neg_ne_zero.mpr hL)) (sub_eq_zero.mp he)

noncomputable def borelP (z : ℂ) := (E z - 1) * (9 * E z - 1)
noncomputable def borelQ (z : ℂ) := (L : ℂ) * (2 - 10 * E z)
noncomputable def borelR (z : ℂ) := (L : ℂ)^2 * (1 - 3 * E z)

theorem borelP_analytic (z : ℂ) : AnalyticAt ℂ borelP z := by
  unfold borelP
  apply ((E_analytic z).sub analyticAt_const).mul
  exact (analyticAt_const.mul (E_analytic z)).sub analyticAt_const

theorem borelP_prime (z : ℂ) : deriv borelP z = borelQ z - 2 * (L : ℂ) * borelP z := by
  have h := E_hasDeriv z
  have hh := (h.sub_const 1).mul ((h.const_mul 9).sub_const 1)
  unfold borelP
  erw [hh.deriv]
  unfold borelQ
  ring

private noncomputable def K (z : ℂ) := dslope E 0 z * (9 * dslope E 1 z)

private theorem K_analytic (z : ℂ) : AnalyticAt ℂ K z := by
  apply Differentiable.analyticAt
  have h (c : ℂ) : Differentiable ℂ (dslope E c) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (univ_mem : (Set.univ : Set ℂ) ∈ 𝓝 c)]
    exact fun x _ => (E_analytic x).differentiableAt.differentiableWithinAt
  exact (h 0).mul ((h 1).const_mul 9)

private theorem K_nonzero (z : ℂ) (hz : ‖z‖ < 3/2) : K z ≠ 0 := by
  have h (c : ℂ) (hc : c.im = 0) : dslope E c z ≠ 0 := by
    by_cases hzc : z = c
    · subst z
      rw [dslope_same, E_deriv]
      exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast L_pos.ne'))
        (Complex.exp_ne_zero _)
    · rw [dslope_of_ne _ hzc, slope_def_field]
      exact div_ne_zero (sub_ne_zero.mpr (fun he => hzc (E_eq_imp hz hc he))) (sub_ne_zero.mpr hzc)
  exact mul_ne_zero (h 0 (by simp)) (mul_ne_zero (by norm_num) (h 1 (by simp)))

private theorem P_K (z : ℂ) : borelP z = z * (z-1) * K z := by
  have hs (a : ℂ) : (z-a) * dslope E a z = E z - E a := by
    by_cases hza : z = a
    · simp [hza]
    · rw [dslope_of_ne _ hza, slope_def_field]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr hza)
  have h0 := hs 0
  have h1 := hs 1
  rw [sub_zero, E_zero] at h0
  rw [E_one] at h1
  unfold borelP K
  linear_combination -9 * (E z - 1) * h1 - 9 * ((z-1)* dslope E 1 z) * h0

theorem ode_coeff_summable {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 (3/2))) :
    Summable fun n => ‖PowerSeries.coeff n (Taylor f)‖ := by
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 ((5 : ℝ≥0)/4)) :=
    fun z hz => (hf z (Metric.closedBall_subset_ball (by norm_num) hz)).differentiableAt.differentiableWithinAt
  have hs := hd.hasFPowerSeriesOnBall (by norm_num : 0 < (5 : ℝ≥0)/4)
  have ha := analytic_coeff_series hs.analyticAt
  have hsame := ha.eq_formalMultilinearSeries hs.hasFPowerSeriesAt
  have hr := hs.r_le
  rw [← hsame] at hr
  have hsum := (ofScalars ℂ (fun n => PowerSeries.coeff n (Taylor f))).summable_norm_mul_pow
    (r := 1) (lt_of_lt_of_le (by exact_mod_cast (show (1:ℝ≥0) < 5/4 by norm_num)) hr)
  simpa using hsum

theorem borel_coeff_converges {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hode : ∀ᶠ z in 𝓝 (0 : ℂ), borelP z * deriv (deriv f) z +
      borelQ z * deriv f z + borelR z * f z = 0) :
    ∃ lim : ℂ, Tendsto (fun n : ℕ => (n : ℂ) * PowerSeries.coeff n (Taylor f)) atTop (𝓝 lim) := by
  let a : ℂ → ℂ := fun z => -z * (2 * (L : ℂ) + deriv K z / K z)
  let b : ℂ → ℂ := fun z => borelR z / K z
  let u : ℂ → ℂ := fun z => (1-z) * deriv f z
  have ha : AnalyticOnNhd ℂ a (Metric.ball 0 (3/2)) := by
    intro z hz
    have hk := K_nonzero z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    exact analyticAt_id.neg.mul (analyticAt_const.add ((K_analytic z).deriv.div (K_analytic z) hk))
  have hb : AnalyticOnNhd ℂ b (Metric.ball 0 (3/2)) := by
    intro z hz
    have hk := K_nonzero z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    exact ((analyticAt_const.pow 2).mul (analyticAt_const.sub (analyticAt_const.mul (E_analytic z)))).div
      (K_analytic z) hk
  have ha0 := ha 0 (Metric.mem_ball_self (by norm_num))
  have hb0 := hb 0 (Metric.mem_ball_self (by norm_num))
  have hu : AnalyticAt ℂ u 0 := (analyticAt_const.sub analyticAt_id).mul hf.deriv
  have hp : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 3/2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 3/2)] with z hz
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have heq : (fun z : ℂ => deriv (fun w => w * u w) z) =ᶠ[𝓝 0]
      (fun z => a z * u z + b z * f z) := by
    filter_upwards [hode, hp, hf.eventually_analyticAt] with z hz hz' hzA
    have hk := K_nonzero z hz'
    have hzD := hzA.deriv.differentiableAt
    have h1 : deriv (fun w : ℂ => w * u w) z =
        (1-2*z) * deriv f z + z*(1-z)*deriv (deriv f) z := by
      unfold u
      rw [deriv_fun_mul (by fun_prop) (by fun_prop),
        deriv_fun_mul (by fun_prop) hzD, deriv_fun_sub (by fun_prop) (by fun_prop)]
      simp
      ring
    have h2 : borelQ z =
        ((2*z-1)*K z + z*(z-1)*deriv K z) + 2*(L : ℂ)*(z*(z-1)*K z) := by
      have hp' := borelP_prime z
      rw [show borelP = fun w => w*(w-1)*K w from funext P_K] at hp'
      rw [deriv_fun_mul (by fun_prop) (K_analytic z).differentiableAt,
        deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop)] at hp'
      simp at hp'
      linear_combination -hp'
    rw [P_K, h2] at hz
    rw [h1]
    dsimp [a, b, u]
    field_simp
    linear_combination -hz
  have he := taylor_congr heq
  have hId : AnalyticAt ℂ (fun z : ℂ => z) 0 := by fun_prop
  have hSub : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
  erw [taylor_deriv, taylor_mul hId hu, taylor_id, taylor_add (ha0.mul hu) (hb0.mul hf),
    taylor_mul ha0 hu, taylor_mul hb0 hf] at he
  have huCoeff (n : ℕ) : PowerSeries.coeff n (Taylor u) =
      ((n+1 : ℕ) : ℂ) * PowerSeries.coeff (n+1) (Taylor f) -
        (n : ℂ) * PowerSeries.coeff n (Taylor f) := by
    unfold u
    erw [taylor_mul hSub hf.deriv, taylor_deriv,
      taylor_sub (analyticAt_const (v := (1:ℂ))) hId, taylor_const, taylor_id, map_one, sub_mul, one_mul,
      map_sub, PowerSeries.coeff_derivative]
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]
  apply normalized_coeff_converges (fun n => PowerSeries.coeff n (Taylor a))
    (fun n => PowerSeries.coeff n (Taylor b)) _ (ode_coeff_summable ha) (ode_coeff_summable hb)
  intro n
  have h := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← sum_add_distrib] at h
  rw [mul_comm] at h
  simpa only [huCoeff, Nat.cast_succ] using h

end A274600

end

section

open Filter Topology Set Asymptotics

namespace A274600

theorem pullback_log_limit {v a : ℝ → ℝ} {a0 : ℝ} (k : ℕ)
    (ha : Tendsto a (𝓝[<] 1) (𝓝 a0)) (ha0 : 0 < a0)
    (hv : Tendsto v (𝓝[<] 1) (𝓝[<] 1))
    (heq : ∀ᶠ x : ℝ in 𝓝[<] 1, 1 - v x = (1-x)^k * a x) :
    Tendsto (fun x : ℝ => HGR (v x) / (-Real.log (1-x))) (𝓝[<] 1)
      (𝓝 (Real.sqrt 3 / (2 * Real.pi) * k)) := by
  have hapos : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < a x := ha.eventually_const_lt ha0
  have hx : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hlog := (Real.continuousAt_log ha0.ne').tendsto.comp ha
  have hquot : Tendsto (fun x : ℝ => Real.log (a x) / Real.log (1-x)) (𝓝[<] 1) (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp tendsto_neg_log_one_sub
    have h := hlog.mul hinv.neg
    simpa [Function.comp_def, ← div_eq_mul_inv] using h
  have hp : Tendsto (fun x : ℝ => (-Real.log (1-v x)) / (-Real.log (1-x))) (𝓝[<] 1) (𝓝 (k:ℝ)) := by
    apply (show Tendsto (fun x : ℝ => (k:ℝ) + Real.log (a x) / Real.log (1-x)) _ _ from
      by simpa using tendsto_const_nhds.add hquot).congr'
    filter_upwards [heq, hapos, hx] with x hxv hax hxx
    have hp : 0 < 1-x := sub_pos.mpr hxx.2
    have hne : Real.log (1-x) ≠ 0 := (Real.log_neg hp (by linarith [hxx.1])).ne
    rw [hxv, Real.log_mul (pow_ne_zero _ hp.ne') hax.ne', Real.log_pow, neg_div_neg_eq]
    field_simp
  have h := (hg_log_limit.comp hv).mul hp
  apply h.congr'
  have hv' : ∀ᶠ x in 𝓝[<] (1:ℝ), v x ∈ Ioo (0:ℝ) 1 :=
    hv (Ioo_mem_nhdsLT (by norm_num))
  filter_upwards [hv'] with x hvx
  have hn : -Real.log (1-v x) ≠ 0 := (neg_pos.mpr
    (Real.log_neg (by linarith [hvx.2]) (by linarith [hvx.1]))).ne'
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

noncomputable def genArgumentR (x : ℝ) : ℝ := 27*x^2*(1-x)/(1-3*x)^3
noncomputable def genR (x : ℝ) : ℝ := (1/(1-3*x)) * HGR (genArgumentR x)

theorem generating_real (x : ℝ) : generating x = (genR x : ℂ) := by
  have hv : generatingArgument (x:ℂ) = (genArgumentR x : ℂ) := by
    simp [generatingArgument, genArgumentR]
  simp [generating, generatingWeight, genR, hv, hg_real]

theorem genArgumentR_id (x : ℝ) (hx : 1-3*x ≠ 0) :
    1-genArgumentR x = (1-9*x)/(1-3*x)^3 := by
  unfold genArgumentR
  generalize hd : 1-3*x = d at hx ⊢
  field_simp [hx]
  rw [← hd]
  ring

theorem genArgumentR_mem {x : ℝ} (hx : x ∈ Ico (0:ℝ) (1/9)) :
    genArgumentR x ∈ Ico (0:ℝ) 1 := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hden : 0 < 1-3*x := by linarith
  refine ⟨?_, ?_⟩
  · unfold genArgumentR
    have h1 : 0 ≤ 1-x := by linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) h1) (by positivity)
  · apply sub_pos.mp
    rw [genArgumentR_id x hden.ne']
    exact div_pos (by linarith) (by positivity)

private theorem gen_argument_left :
    Tendsto (fun x : ℝ => genArgumentR (x/9)) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (show ContinuousAt (fun x : ℝ => genArgumentR (x/9)) 1 by
        unfold genArgumentR
        fun_prop (disch := norm_num)).tendsto
    have heq : genArgumentR (1/9) = 1 := by norm_num [genArgumentR]
    rw [heq] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    exact (genArgumentR_mem ⟨by positivity [hx.1], div_lt_div_of_pos_right hx.2 (by norm_num)⟩).2

theorem gen_log_limit :
    Tendsto (fun x : ℝ => genR (x/9) / (-Real.log (1-x))) (𝓝[<] 1)
      (𝓝 (3*Real.sqrt 3/(4*Real.pi))) := by
  let a : ℝ → ℝ := fun x => 1/(1-3*(x/9))^3
  have ha : Tendsto a (𝓝[<] 1) (𝓝 (a 1)) :=
    (show ContinuousAt a 1 by unfold a; fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have hv := pullback_log_limit 1 ha (by norm_num [a]) gen_argument_left (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [genArgumentR_id _ (by have := mem_Iio.mp hx; linarith), pow_one, div_eq_mul_inv]
    dsimp [a]
    rw [show (1-9*(x/9)) = 1-x by ring]
    ring)
  have hw := (show ContinuousAt (fun x : ℝ => 1/(1-3*(x/9))) 1 by
    fun_prop (disch := norm_num)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
  convert hw.mul hv using 1
  · ext x
    rw [genR, mul_div_assoc]
  · norm_num
    ring

noncomputable def YR (x : ℝ) : ℝ := Real.exp (L*(1-x))
noncomputable def densityArgumentR (y : ℝ) : ℝ := y*(9-y)^2/(y+3)^3
noncomputable def borelValueR (x : ℝ) : ℝ :=
  ((4/3)*YR x/(YR x+3)) * HGR (densityArgumentR (YR x))

theorem yr_one : YR 1 = 1 := by simp [YR]

theorem yr_gt_one {x : ℝ} (hx : x < 1) : 1 < YR x := by
  exact Real.one_lt_exp_iff.mpr (mul_pos L_pos (sub_pos.mpr hx))

theorem densityArgumentR_id (y : ℝ) (hy : y+3 ≠ 0) :
    1 - densityArgumentR y = 27*(y-1)^2/(y+3)^3 := by
  unfold densityArgumentR
  field_simp
  ring

theorem densityArgumentR_mem {y : ℝ} (hy : 1 < y) :
    densityArgumentR y ∈ Ico (0:ℝ) 1 := by
  have hp : 0 < y := by linarith
  have hd : 0 < y+3 := by positivity
  refine ⟨?_, ?_⟩
  · unfold densityArgumentR
    positivity
  · apply sub_pos.mp
    rw [densityArgumentR_id y hd.ne']
    exact div_pos (by have := sub_pos.mpr hy; positivity) (by positivity)

theorem yr_deriv_one : HasDerivAt YR (-L) 1 := by
  unfold YR
  convert (((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (hasDerivAt_id (1:ℝ))).const_mul L).exp using 1
  · funext x; rfl
  · change -L = Real.exp (L*(1-1)) * (L*(0-1))
    norm_num

theorem borel_log_limit :
    Tendsto (fun x : ℝ => borelValueR x / (-Real.log (1-x))) (𝓝[<] 1)
      (𝓝 (1/(Real.pi * Real.sqrt 3))) := by
  have hy : Tendsto YR (𝓝[<] 1) (𝓝 1) := by
    simpa [yr_one] using yr_deriv_one.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
  have hv : Tendsto (fun x => densityArgumentR (YR x)) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt densityArgumentR 1 := by unfold densityArgumentR; fun_prop (disch := norm_num)
      have hh := h.tendsto.comp hy
      rw [show densityArgumentR 1 = 1 by norm_num [densityArgumentR]] at hh
      exact hh
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (densityArgumentR_mem (yr_gt_one (mem_Iio.mp hx))).2
  have hds : Tendsto (dslope YR 1) (𝓝[<] 1) (𝓝 (-L)) := by
    have h := (continuousAt_dslope_same.mpr yr_deriv_one.differentiableAt).tendsto
    rw [dslope_same, yr_deriv_one.deriv] at h
    exact h.mono_left nhdsWithin_le_nhds
  let a : ℝ → ℝ := fun x => 27*(dslope YR 1 x)^2/(YR x+3)^3
  have ha : Tendsto a (𝓝[<] 1) (𝓝 (27*(-L)^2/((1:ℝ)+3)^3)) :=
    (tendsto_const_nhds.mul (hds.pow 2)).div ((hy.add_const 3).pow 3) (by norm_num)
  have heq : ∀ᶠ x : ℝ in 𝓝[<] 1, 1 - densityArgumentR (YR x) = (1-x)^2*a x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hlt := mem_Iio.mp hx
    have hne := hlt.ne
    have hy0 := yr_gt_one hlt
    have hd : 0 < YR x+3 := by linarith
    rw [densityArgumentR_id _ hd.ne']
    unfold a
    rw [dslope_of_ne _ hne, slope_def_field, yr_one]
    have hn : x-1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp
    ring
  have hpos := L_pos
  have hp : 0 < (27:ℝ)*(-L)^2/((1:ℝ)+3)^3 :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (neg_ne_zero.mpr hpos.ne'))) (by norm_num)
  have hh := pullback_log_limit 2 ha hp hv heq
  have hw := ((tendsto_const_nhds (x := (4/3:ℝ))).mul hy).div (hy.add_const 3) (by norm_num)
  convert hw.mul hh using 1
  · ext x
    rw [borelValueR, mul_div_assoc]
    rfl
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    norm_num
    field_simp [Real.pi_ne_zero, show Real.sqrt 3 ≠ 0 by positivity]
    nlinarith only [h]

end A274600

end

-- Finite inverse-power expansions satisfy the recurrence to their asserted order.
section

open Filter Topology Asymptotics Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a274600

namespace A274600

noncomputable def invNat (n : ℕ) : ℝ := (n : ℝ)⁻¹

theorem invNat_limit : Tendsto invNat atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

noncomputable def scale : ℝ := 4 * Real.pi / (3 * Real.sqrt 3)

noncomputable def moments (n : ℕ) : ℝ :=
  scale * (A002893 n : ℝ) / 9^n

noncomputable def expandedTerm (c : ℕ → ℝ) (k : ℕ) : ℝ := c k / 4^k

noncomputable def truncLap (c : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range K, expandedTerm c j * x^(j+1)

theorem truncLap_analytic (c : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    AnalyticAt ℝ (truncLap c K) x := by
  unfold truncLap
  fun_prop

theorem normalized_moments (n : ℕ) :
    (A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) =
      (n : ℝ) * moments n := by
  have hr : (3 : ℝ) ^ ((2 : ℝ) * n + 3/2) = (9 : ℝ)^n * (3 * Real.sqrt 3) := by
    rw [Real.rpow_add (by norm_num), show (2 : ℝ) * n = ((2*n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, show (3:ℝ)^2 = 9 by norm_num,
      show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hr]
  simp only [moments, scale, div_div_eq_mul_div]
  ring

theorem expansion_moments {c : ℕ → ℝ} (hc : IsExpansion c) (K : ℕ) :
    (fun n : ℕ => moments n - truncLap c K (invNat n))
      =O[atTop] (fun n : ℕ => invNat n ^ (K+1)) := by
  have hh := (isBigO_refl invNat atTop).mul (hc K)
  refine hh.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [normalized_moments, mul_sub, show invNat n * ((n : ℝ) * moments n) = moments n by
      simp [invNat, hn']]
    rw [mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [invNat, expandedTerm, pow_succ, mul_pow, inv_pow]
    ring
  · exact Eventually.of_forall fun n => by simp [invNat, pow_succ, inv_pow, mul_comm, one_div]

theorem moments_recurrence (n : ℕ) :
    9 * ((n : ℝ)+2)^2 * moments (n+2) -
        (10*(n:ℝ)^2+30*n+23) * moments (n+1) +
        ((n:ℝ)+1)^2 * moments n = 0 := by
  have hrec : ((n : ℝ) + 2)^2 * (A002893 (n+2) : ℝ) =
      (10 * (n : ℝ)^2 + 30*n + 23) * A002893 (n+1) -
        9 * ((n : ℝ)+1)^2 * A002893 n := by exact_mod_cast a002893_recurrence n
  simp only [moments, pow_succ (9 : ℝ) n, pow_succ (9 : ℝ) (n+1)]
  field_simp
  linear_combination scale * hrec

noncomputable def shiftX (j : ℝ) (x : ℝ) := x / (1 + j*x)

theorem shiftX_analytic (j : ℝ) : AnalyticAt ℝ (shiftX j) 0 := by
  unfold shiftX
  fun_prop (disch := norm_num)

theorem shiftX_invNat (j n : ℕ) (hn : 0 < n) :
    shiftX j (invNat n) = invNat (n+j) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [shiftX, invNat, Nat.cast_add]
  field_simp

theorem shifted_expansion {c : ℕ → ℝ} (hc : IsExpansion c) (K j : ℕ) :
    (fun n : ℕ => moments (n+j) - truncLap c K (shiftX j (invNat n)))
      =O[atTop] (fun n : ℕ => invNat n ^ (K+1)) := by
  have hh := (expansion_moments hc K).comp_tendsto (tendsto_add_atTop_nat j)
  have hpow : (fun n : ℕ => invNat (n+j) ^ (K+1))
      =O[atTop] (fun n : ℕ => invNat n ^ (K+1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [one_mul, invNat, norm_pow, Nat.cast_add, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)+(j:ℝ))⁻¹),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg j)
  refine (hh.trans hpow).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [shiftX_invNat j n hn]

noncomputable def recurrenceResidual (c : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
    9*(1+2*x)^2 * truncLap c K (shiftX 2 x) -
      (10+30*x+23*x^2) * truncLap c K (shiftX 1 x) +
      (1+x)^2 * truncLap c K x

theorem residual_analytic (c : ℕ → ℝ) (K : ℕ) :
    AnalyticAt ℝ (recurrenceResidual c K) 0 := by
  unfold recurrenceResidual
  have h1 := (truncLap_analytic c K (shiftX 1 0)).comp (shiftX_analytic 1)
  have h2 := (truncLap_analytic c K (shiftX 2 0)).comp (shiftX_analytic 2)
  change AnalyticAt ℝ (fun x => 9*(1+2*x)^2 * (truncLap c K ∘ shiftX 2) x -
    (10+30*x+23*x^2) * (truncLap c K ∘ shiftX 1) x + (1+x)^2 * truncLap c K x) 0
  have h0 := truncLap_analytic c K 0
  fun_prop

theorem residual_small {c : ℕ → ℝ} (hc : IsExpansion c) (K : ℕ) :
    (fun n : ℕ => recurrenceResidual c K (invNat n))
      =O[atTop] (fun n : ℕ => invNat n^(K+1)) := by
  have hm (p : ℝ → ℝ) (hp : ContinuousAt p 0)
      {f : ℕ → ℝ} (hf : f =O[atTop] fun n => invNat n ^ (K+1)) :
      (fun n : ℕ => p (invNat n) * f n) =O[atTop] fun n => invNat n^(K+1) := by
    have h := isBigO_const_of_tendsto (hp.tendsto.comp invNat_limit) (one_ne_zero : (1:ℝ) ≠ 0)
    simpa [Function.comp_def] using h.mul hf
  have h2 := hm (fun x => 9*(1+2*x)^2) (by fun_prop) (shifted_expansion hc K 2)
  have h1 := hm (fun x => 10+30*x+23*x^2) (by fun_prop) (shifted_expansion hc K 1)
  have h0 := hm (fun x => (1+x)^2) (by fun_prop) (expansion_moments hc K)
  refine ((h2.sub h1).add h0).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hh := moments_recurrence n
  dsimp [recurrenceResidual, invNat]
  push_cast
  field_simp
  linear_combination -hh

theorem small_analytic_coeff_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {K : ℕ}
    (hsmall : (fun n => f (invNat n)) =O[atTop] fun n => invNat n ^ K)
    (k : ℕ) (hk : k < K) : PowerSeries.coeff k (Taylor f) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let a := fun j => PowerSeries.coeff j (Taylor f)
    have h0 (x : ℝ) : (ofScalars ℝ a).partialSum (k+1) x = a k * x^k := by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      simp only [ofScalars_apply_eq, smul_eq_mul, a]
      rw [Finset.sum_eq_zero, zero_add]
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hk), zero_mul]
    have ht : (fun n : ℕ => f (invNat n) - a k * invNat n ^ k)
        =O[atTop] (fun n : ℕ => invNat n ^ (k+1)) := by
      have hh := ((analytic_coeff_series hf).isBigO_sub_partialSum_pow (k+1)).comp_tendsto invNat_limit
      change (fun n => f (0 + invNat n) - (ofScalars ℝ a).partialSum (k+1) (invNat n)) =O[atTop] (fun n => ‖invNat n‖^(k+1)) at hh
      simpa only [zero_add, h0, Real.norm_of_nonneg
        ((show ∀ n, 0 ≤ invNat n from fun n => by unfold invNat; positivity) _)] using hh
    have hp : (fun n : ℕ => invNat n ^ K) =O[atTop] (fun n : ℕ => invNat n^(k+1)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hinv : 0 ≤ invNat n := by unfold invNat; positivity
      have hinv1 : invNat n ≤ 1 := inv_le_one_of_one_le₀ hn'
      simp only [one_mul, Real.norm_of_nonneg (pow_nonneg hinv _)]
      exact pow_le_pow_of_le_one hinv hinv1 (by omega)
    have hs := ((hsmall.trans hp).sub ht).congr_left
      (fun n => by ring : ∀ n : ℕ, f (invNat n) - (f (invNat n) - a k * invNat n^k) =
        a k * invNat n^k)
    have hsc := hs.mul (isBigO_refl (fun n : ℕ => (n:ℝ)^k) atTop)
    have hcst : (fun _ : ℕ => a k) =O[atTop] invNat := by
      refine hsc.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp [invNat, inv_pow, hn']
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp [invNat, inv_pow, pow_succ', hn']
    exact tendsto_nhds_unique tendsto_const_nhds (hcst.trans_tendsto invNat_limit)

end A274600

end

-- The formal Laplace transform turns shifts into exponential factors.
section

open Filter Topology Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a274600

namespace A274600

noncomputable def lap : ℝ⟦X⟧ →ₗ[ℝ] ℝ⟦X⟧ where
  toFun p := X * PowerSeries.mk fun n => (n.factorial : ℝ) * PowerSeries.coeff n p
  map_add' p q := by
    ext n
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, map_add, mul_add]
  map_smul' r p := by
    ext n
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, mul_left_comm]

@[simp] theorem lap_coeff_zero (p : ℝ⟦X⟧) : PowerSeries.coeff 0 (lap p) = 0 := by
  change PowerSeries.coeff 0 ((X : ℝ⟦X⟧) * _) = 0
  exact PowerSeries.coeff_zero_X_mul _

theorem lap_coeff_succ (p : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n+1) (lap p) = (n.factorial : ℝ) * PowerSeries.coeff n p := by
  change PowerSeries.coeff (n+1) ((X : ℝ⟦X⟧) * _) = _
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

noncomputable def shiftExp (j : ℝ) : ℝ⟦X⟧ := (PowerSeries.exp ℝ).rescale (-j)

theorem shiftExp_coeff (j : ℝ) (n : ℕ) :
    PowerSeries.coeff n (shiftExp j) = (-j)^n / (n.factorial : ℝ) := by
  simp [shiftExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem taylor_pow (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    Taylor (fun x => f x ^ k) = (Taylor f)^k := by
  induction k with
  | zero => simp [taylor_const]
  | succ k ih =>
    simp_rw [pow_succ]
    erw [taylor_mul (hf.pow k) hf, ih]

theorem taylor_inv_nat_pow (j : ℝ) (hj : j ≠ 0) (k n : ℕ) :
    PowerSeries.coeff n (Taylor (fun x => 1 / (1+j*x)^(k+1))) =
      (-j)^n * (Nat.choose (k+n) k : ℝ) := by
  let r := (-j)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hj)
  have hx (x : ℝ) : 1+j*x = (r-x) * (-j) := by
    dsimp [r]
    calc
      _ = (-j)⁻¹*(-j) - x*(-j) := by rw [inv_mul_cancel₀ (neg_ne_zero.mpr hj)]; ring
      _ = _ := by ring
  have hfun : (fun x => 1 / (1+j*x)^(k+1)) =
      (fun x => r^(k+1) * (1 / (r-x)^(k+1))) := by
    funext x
    rw [hx, mul_pow, one_div, mul_inv_rev, ← inv_pow]
    simp only [one_div, r]
  have H := (Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero k hr).hasFPowerSeriesAt.const_smul
    (c := r^(k+1))
  rw [← ofScalars_smul] at H
  rw [hfun]
  erw [taylor_eq_series H, PowerSeries.coeff_mk]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show n+k+1 = (k+1)+n by omega]
  have hpow : r^(k+1) * (r^((k+1)+n))⁻¹ = (-j)^n := by
    rw [pow_add r (k+1) n, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hr), mul_one, ← inv_pow, show r⁻¹ = -j by simp [r]]
  rw [← mul_assoc, hpow]

theorem shiftMon_taylor (j : ℝ) (k : ℕ) :
    Taylor (fun x : ℝ => shiftX j x ^ (k+1)) =
      lap (shiftExp j * (C (1 / ((k.factorial : ℕ) : ℝ)) * X^k)) := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => x^(k+1)) 0 := by fun_prop
  have h2 : AnalyticAt ℝ (fun x : ℝ => 1/(1+j*x)^(k+1)) 0 := by fun_prop (disch := norm_num)
  have hf : (fun x : ℝ => shiftX j x ^ (k+1)) =
      (fun x => x^(k+1) * (1/(1+j*x)^(k+1))) := by funext x; simp [shiftX, div_eq_mul_inv, mul_pow, inv_pow]
  rw [hf, taylor_mul h1 h2, taylor_pow _ (by fun_prop), taylor_id]
  ext n
  cases n with
  | zero => simp [pow_succ, ← mul_assoc, ← mul_rotate]
  | succ n =>
    rw [lap_coeff_succ, show (X : ℝ⟦X⟧)^(k+1) * Taylor (fun x => 1/(1+j*x)^(k+1)) =
      X * (Taylor (fun x => 1/(1+j*x)^(k+1)) * X^k) by ring,
      PowerSeries.coeff_succ_X_mul, show shiftExp j * (C (1 / ((k.factorial : ℕ) : ℝ)) * X^k) =
        ((shiftExp j) * C (1 / ((k.factorial : ℕ) : ℝ))) * X^k by ring]
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    by_cases hn : k ≤ n
    · rw [if_pos hn, if_pos hn, PowerSeries.coeff_mul_C, shiftExp_coeff]
      by_cases hj : j = 0
      · subst j
        simp only [zero_mul, add_zero, one_pow, div_one, Taylor, PowerSeries.coeff_mk, neg_zero]
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
        cases n' with
        | zero => simp [Nat.factorial_ne_zero]
        | succ n' =>
          rw [Nat.add_sub_cancel_left, iteratedDeriv_succ']
          simp
      · rw [taylor_inv_nat_pow j hj]
        have hchoose : (Nat.choose (k+(n-k)) k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
            (n.factorial : ℝ) := by
          rw [Nat.add_sub_of_le hn]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
        field_simp
        linear_combination (-j)^(n-k) * hchoose
    · simp [hn]

theorem taylor_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) :
    Taylor (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Taylor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylor_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (mem_insert_self ..)
    have hfs : ∀ j ∈ s, AnalyticAt ℝ (f j) 0 := fun j hj => hf j (mem_insert_of_mem hj)
    have hsum : AnalyticAt ℝ (fun x => ∑ j ∈ s, f j x) 0 := by fun_prop
    rw [taylor_add hfi hsum, ih hfs]

noncomputable def borelTrunc (c : ℕ → ℝ) (K : ℕ) : ℝ⟦X⟧ :=
  ∑ j ∈ range K, C (expandedTerm c j / (j.factorial : ℝ)) * X^j

theorem borelTrunc_coeff (c : ℕ → ℝ) (K n : ℕ) :
    PowerSeries.coeff n (borelTrunc c K) = if n < K then expandedTerm c n / (n.factorial : ℝ) else 0 := by
  simp [borelTrunc, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    mul_ite, Finset.mem_range]

theorem taylor_shifted_truncLap (c : ℕ → ℝ) (K : ℕ) (j : ℝ) :
    Taylor (fun x => truncLap c K (shiftX j x)) = lap (shiftExp j * borelTrunc c K) := by
  unfold truncLap
  have h (k : ℕ) : AnalyticAt ℝ (fun x => expandedTerm c k * shiftX j x ^ (k+1)) 0 := by
    have hS := shiftX_analytic j
    fun_prop
  rw [taylor_finset_sum _ _ (fun k _ => h k), borelTrunc, mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hp : AnalyticAt ℝ (fun x => shiftX j x ^ (k+1)) 0 := (shiftX_analytic j).pow _
  rw [taylor_mul (by fun_prop : AnalyticAt ℝ (fun _ : ℝ => expandedTerm c k) 0) hp,
    taylor_const, shiftMon_taylor]
  have hmul (r : ℝ) (p : ℝ⟦X⟧) : C r * p = r • p := by
    ext n
    simp [PowerSeries.coeff_C_mul]
  rw [hmul, ← map_smul, ← hmul]
  rw [show expandedTerm c k / (k.factorial : ℝ) = expandedTerm c k * (1 / (k.factorial : ℝ)) by ring,
    show C (expandedTerm c k * (1 / (k.factorial : ℝ))) =
      C (expandedTerm c k) * C (1 / (k.factorial : ℝ)) from map_mul _ _ _]
  congr 1
  ring

end A274600

end

-- Taking Taylor coefficients of the residual gives the formal Borel equation.
section

open Filter Topology Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a274600

namespace A274600

private theorem lap_C_mul (a : ℝ) (p : ℝ⟦X⟧) : lap (C a * p) = C a * lap p := by
  ext n
  cases n <;> simp [PowerSeries.coeff_C_mul, lap_coeff_succ, mul_left_comm]

private theorem lap_derivative (p : ℝ⟦X⟧) :
    X^2 * lap (PowerSeries.derivative ℝ p) =
      X * lap p - X^2 * C (PowerSeries.coeff 0 p) := by
  ext n
  cases n with
  | zero => simp [pow_two, mul_assoc]
  | succ n =>
    cases n with
    | zero => simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ n =>
      cases n <;> simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, lap_coeff_succ,
        PowerSeries.coeff_X, PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]

private theorem lap_derivative₂ (p : ℝ⟦X⟧) :
    X^2 * lap (PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p)) =
      lap p - X * C (PowerSeries.coeff 0 p) - X^2 * C (PowerSeries.coeff 1 p) := by
  ext n
  cases n with
  | zero =>
    simp [pow_two, mul_assoc, show constantCoeff (lap p) = 0 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lap_coeff_zero]]
  | succ n =>
    cases n with
    | zero => simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, lap_coeff_succ]
    | succ n =>
      cases n <;> simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, lap_coeff_succ,
        PowerSeries.coeff_X, PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
        mul_comm, mul_left_comm]

private theorem shifted_exp_derivative (j : ℝ) :
    PowerSeries.derivative ℝ (shiftExp j) = C (-j) * shiftExp j := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, shiftExp_coeff, shiftExp_coeff]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp [Nat.factorial_ne_zero, Nat.cast_add_one_ne_zero]

private theorem shifted_exp_zero (j : ℝ) : PowerSeries.coeff 0 (shiftExp j) = 1 := by
  simp [shiftExp_coeff]

private theorem shifted_exp_one (j : ℝ) : PowerSeries.coeff 1 (shiftExp j) = -j := by
  simp [shiftExp_coeff]

private theorem lap_poly_exp (a b c j : ℝ) (p : ℝ⟦X⟧) :
    let D := PowerSeries.derivative ℝ
    (C a + C b * X + C c * X^2) * lap (shiftExp j * p) =
      X^2 * lap (shiftExp j * (C a * D (D p) + C (b-2*a*j) * D p +
          C (c - b*j + a*j^2) * p)) +
        X * C (a * PowerSeries.coeff 0 p) +
        X^2 * C (a * PowerSeries.coeff 1 p + (b-a*j) * PowerSeries.coeff 0 p) := by
  dsimp
  let D := PowerSeries.derivative ℝ
  let e := shiftExp j
  have he0 : constantCoeff e = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact shifted_exp_zero j
  have h0 : PowerSeries.coeff 0 (e*p) = PowerSeries.coeff 0 p := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, he0, one_mul]
  have h1 : PowerSeries.coeff 1 (e*p) = PowerSeries.coeff 1 p - j * PowerSeries.coeff 0 p := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, he0, show PowerSeries.coeff 1 e = -j from shifted_exp_one j,
      sub_eq_add_neg]
  have hD : D (e*p) = e*(D p-C j*p) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, shifted_exp_derivative, map_neg]
    ring
  have hD₂ : D (D (e*p)) = e*(D (D p) - C (2*j)*D p + C (j^2)*p) := by
    rw [hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul, shifted_exp_derivative, map_sub,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
      map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hPoly : C a * D (D (e*p)) + C b * D (e*p) + C c * (e*p) =
      e*(C a * D (D p) + C (b-2*a*j) * D p + C (c-b*j+a*j^2)*p) := by
    rw [hD₂, hD]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]
    ring
  rw [← hPoly, map_add, map_add, lap_C_mul, lap_C_mul, lap_C_mul]
  rw [show X^2 * (C a * lap (D (D (e*p))) + C b * lap (D (e*p)) + C c * lap (e*p)) =
    C a * (X^2 * lap (D (D (e*p)))) + C b * (X^2 * lap (D (e*p))) + C c * X^2 * lap (e*p) by ring]
  rw [lap_derivative₂, lap_derivative, h0, h1]
  simp only [map_mul, map_add, map_sub]
  ring

noncomputable def borelSeries (c : ℕ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => expandedTerm c n / (n.factorial : ℝ)

noncomputable def odeP : ℝ⟦X⟧ := 9 * shiftExp 2 - 10 * shiftExp 1 + 1
noncomputable def odeQ : ℝ⟦X⟧ := 2 - 10 * shiftExp 1
noncomputable def odeR : ℝ⟦X⟧ := 1 - 3 * shiftExp 1

private theorem lap_recurrence (p : ℝ⟦X⟧) :
    let D := PowerSeries.derivative ℝ
    9*(1+2*X)^2*lap (shiftExp 2*p) -
      (10+30*X+23*X^2)*lap (shiftExp 1*p) +
      (1+X)^2*lap (shiftExp 0*p) =
      X^2 * lap (odeP*D (D p) + odeQ*D p + odeR*p) := by
  dsimp
  have h₁ := lap_poly_exp 9 36 36 2 p
  have h₂ := lap_poly_exp 10 30 23 1 p
  have h₃ := lap_poly_exp 1 2 1 0 p
  norm_num at h₁ h₂ h₃
  simp only [map_ofNat] at h₁ h₂ h₃
  rw [show (9*(1+2*X)^2 : ℝ⟦X⟧) = 9+36*X+36*X^2 by ring,
    show ((1+X)^2 : ℝ⟦X⟧) = 1+2*X+X^2 by ring, h₁, h₂, h₃]
  have h0 : shiftExp 0 = 1 := by
    ext n
    cases n <;> simp [shiftExp_coeff, PowerSeries.coeff_one]
  simp only [h0, one_mul, odeP, odeQ, odeR]
  rw [show (9*shiftExp 2 - 10*shiftExp 1 + 1) *
      PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p) +
      (2 - 10 * shiftExp 1) * PowerSeries.derivative ℝ p +
      (1 - 3 * shiftExp 1) * p =
      shiftExp 2 * (9 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p)) -
      shiftExp 1 * (10 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p) +
        10 * PowerSeries.derivative ℝ p + 3*p) +
        (PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p) +
          2*PowerSeries.derivative ℝ p + p) by ring]
  simp only [map_add, map_sub]
  ring

private theorem residual_taylor_eq (c : ℕ → ℝ) (K : ℕ) :
    Taylor (recurrenceResidual c K) =
      X^2 * lap (odeP * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ (borelTrunc c K)) +
        odeQ * PowerSeries.derivative ℝ (borelTrunc c K) + odeR * borelTrunc c K) := by
  let p2 : ℝ → ℝ := fun x => 9*(1+2*x)^2
  let p1 : ℝ → ℝ := fun x => 10+30*x+23*x^2
  let p0 : ℝ → ℝ := fun x => (1+x)^2
  let q2 : ℝ → ℝ := fun x => truncLap c K (shiftX 2 x)
  let q1 : ℝ → ℝ := fun x => truncLap c K (shiftX 1 x)
  let q0 : ℝ → ℝ := fun x => truncLap c K (shiftX 0 x)
  have hp2 : AnalyticAt ℝ p2 0 := by dsimp [p2]; fun_prop
  have hp1 : AnalyticAt ℝ p1 0 := by dsimp [p1]; fun_prop
  have hp0 : AnalyticAt ℝ p0 0 := by dsimp [p0]; fun_prop
  have hq (j : ℝ) : AnalyticAt ℝ (fun x => truncLap c K (shiftX j x)) 0 :=
    (truncLap_analytic c K (shiftX j 0)).comp (shiftX_analytic j)
  have hx : AnalyticAt ℝ (fun x : ℝ => x) 0 := by fun_prop
  have hlin (a b : ℝ) : Taylor (fun x : ℝ => a+b*x) = C a+C b*X := by
    have hb : AnalyticAt ℝ (fun x : ℝ => b*x) 0 := by fun_prop
    rw [taylor_add analyticAt_const hb, taylor_mul analyticAt_const hx, taylor_const, taylor_const, taylor_id]
  have ht2 : Taylor p2 = 9*(1+2*X)^2 := by
    unfold p2
    have hp : AnalyticAt ℝ (fun x : ℝ => 1+2*x) 0 := by fun_prop
    erw [taylor_mul analyticAt_const (hp.pow 2), taylor_const, taylor_pow _ hp, hlin]
    simp only [map_one, map_ofNat]
  have ht1 : Taylor p1 = 10+30*X+23*X^2 := by
    unfold p1
    have hlin' : AnalyticAt ℝ (fun x : ℝ => 10+30*x) 0 := by fun_prop
    have hquad : AnalyticAt ℝ (fun x : ℝ => 23*x^2) 0 := by fun_prop
    erw [taylor_add hlin' hquad, hlin, taylor_mul analyticAt_const (hx.pow 2), taylor_const,
      taylor_pow _ hx, taylor_id]
    simp only [map_ofNat]
  have ht0 : Taylor p0 = (1+X)^2 := by
    unfold p0
    have hp : AnalyticAt ℝ (fun x : ℝ => 1+x) 0 := by fun_prop
    rw [taylor_pow _ hp, show (fun x : ℝ => 1+x) = (fun x : ℝ => 1+1*x) by simp, hlin]
    simp
  have htq2 : Taylor q2 = lap (shiftExp 2*borelTrunc c K) := taylor_shifted_truncLap c K 2
  have htq1 : Taylor q1 = lap (shiftExp 1*borelTrunc c K) := taylor_shifted_truncLap c K 1
  have htq0 : Taylor q0 = lap (shiftExp 0*borelTrunc c K) := taylor_shifted_truncLap c K 0
  have heq : recurrenceResidual c K = fun x => p2 x*q2 x-p1 x*q1 x+p0 x*q0 x := by
    funext x
    simp [recurrenceResidual, p2,p1,p0,q2,q1,q0,shiftX]
  erw [heq, taylor_add ((hp2.mul (hq 2)).sub (hp1.mul (hq 1))) (hp0.mul (hq 0)),
    taylor_sub (hp2.mul (hq 2)) (hp1.mul (hq 1)), taylor_mul hp2 (hq 2),
    taylor_mul hp1 (hq 1), taylor_mul hp0 (hq 0), ht2, ht1, ht0, htq2, htq1, htq0]
  exact lap_recurrence _

theorem formal_borel_ode {c : ℕ → ℝ} (hc : IsExpansion c) :
    let p := borelSeries c
    let D := PowerSeries.derivative ℝ
    odeP * D (D p) + odeQ * D p + odeR * p = 0 := by
  dsimp
  ext n
  rw [map_zero]
  let K := n+3
  have hzero := small_analytic_coeff_zero (residual_analytic c K) (residual_small hc K) (n+3)
    (by omega : n+3 < K+1)
  rw [residual_taylor_eq, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, lap_coeff_succ] at hzero
  have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hcoef := (mul_eq_zero.mp hzero).resolve_left hf0
  simp only [map_add, PowerSeries.coeff_mul, ← sum_add_distrib] at hcoef ⊢
  convert hcoef using 1
  apply sum_congr rfl
  intro p hp
  have hpp := mem_antidiagonal.mp hp
  have h0 : p.2 < K := by dsimp [K]; omega
  have h1 : p.2+1 < K := by dsimp [K]; omega
  have h2 : p.2+1+1 < K := by dsimp [K]; omega
  simp [PowerSeries.coeff_derivative, borelSeries, borelTrunc_coeff, h0, h1, h2]

end A274600

end

-- The ordinary generating function fixes the constant coefficient of the expansion.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries

namespace A274600

open OMA.S_oeis_a274600

theorem a002893_le (n : ℕ) : A002893 n ≤ 9^n := by
  let b : ℕ → ℕ := fun k => n.choose k * 2^k
  have hsum : ∑ k ∈ range (n+1), b k = 3^n := by
    simpa [b, mul_comm] using (add_pow (2:ℕ) 1 n).symm
  unfold A002893
  calc
    _ ≤ ∑ k ∈ range (n+1), (b k)^2 := by
      apply sum_le_sum
      intro k _
      have h := Nat.choose_le_two_pow (2*k) k
      rw [pow_mul] at h
      have h' := Nat.mul_le_mul_left (n.choose k ^ 2) h
      have h2 : ((2:ℕ)^k)^2 = (4:ℕ)^k := by
        rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
        rfl
      simpa [b, mul_pow, Nat.mul_comm, h2] using h'
    _ ≤ (∑ k ∈ range (n+1), b k)^2 := by
      rw [pow_two, sum_mul]
      apply sum_le_sum
      intro k hk
      rw [pow_two]
      apply Nat.mul_le_mul_left
      exact single_le_sum (fun _ _ => Nat.zero_le _) hk
    _ = 9^n := by rw [hsum, ← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num

noncomputable def aNorm (n : ℕ) : ℝ := (A002893 n : ℝ)/9^n

noncomputable def aSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun n => (A002893 n : ℂ))

private theorem aSeries_radius : (↑((1 : NNReal)/9) : ENNReal) ≤ aSeries.radius := by
  have h := aSeries.le_radius_of_bound 1 (r := (1:NNReal)/9) (by
    intro n
    have hn : (A002893 n : ℝ) ≤ (9:ℝ)^n := by exact_mod_cast a002893_le n
    rw [show ‖aSeries n‖ = (A002893 n : ℝ) by
      simp [aSeries], NNReal.coe_div]
    push_cast
    rw [div_pow, one_pow]
    simpa [div_eq_mul_inv] using (div_le_one (by positivity : 0 < (9:ℝ)^n)).mpr hn)
  exact h

private theorem aSeries_hfp : HasFPowerSeriesAt aSeries.sum aSeries 0 :=
  (aSeries.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) aSeries_radius)).hasFPowerSeriesAt

private theorem gen_analytic_zero : AnalyticAt ℂ generating 0 :=
  generating_analytic (by norm_num) (by rw [generatingArgument_zero]; exact Metric.mem_ball_self zero_lt_one)

private theorem gen_at_zero : generating 0 = 1 := by
  simp [generating, generatingWeight, generatingArgument_zero, hg_value_zero]

private theorem gen_poly_series :
    let P : ℂ⟦X⟧ := X - 10*X^2 + 9*X^3
    let D := PowerSeries.derivative ℂ
    let g := Taylor generating
    D (P * D g) + (9*X-3)*g = 0 := by
  dsimp
  let p : ℂ → ℂ := fun z => z*(1-z)*(1-9*z)
  let q : ℂ → ℂ := fun z => 9*z-3
  have ha := gen_analytic_zero
  have hP (z : ℂ) : AnalyticAt ℂ p z := by unfold p; fun_prop
  have hQ (z : ℂ) : AnalyticAt ℂ q z := by unfold q; fun_prop
  have hm : AnalyticAt ℂ (fun z => p z * deriv generating z) 0 := (hP 0).mul ha.deriv
  have hn : AnalyticAt ℂ (fun z => q z * generating z) 0 := (hQ 0).mul ha
  have heq : (fun z : ℂ => deriv (fun w => p w * deriv generating w) z + q z * generating z) =ᶠ[𝓝 0]
      (fun _ => 0) := by
    filter_upwards [generating_ode, ha.eventually_analyticAt] with z hz hz'
    have hdp : deriv p z = 1-20*z+27*z^2 := by
      unfold p
      rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_mul (by fun_prop) (by fun_prop),
        deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop)]
      simp
      ring
    rw [deriv_fun_mul (hP z).differentiableAt hz'.deriv.differentiableAt, hdp]
    dsimp [p,q]
    linear_combination hz
  have hs := taylor_congr heq
  have hId : AnalyticAt ℂ (fun z : ℂ => z) 0 := by fun_prop
  have h9 : AnalyticAt ℂ (fun z : ℂ => 9*z) 0 := by fun_prop
  have hL (a : ℂ) : Taylor (fun z : ℂ => 1 - a*z) = 1 - C a*X := by
    have h : AnalyticAt ℂ (fun z : ℂ => a*z) 0 := by fun_prop
    erw [taylor_sub (analyticAt_const (v := (1:ℂ))) h, taylor_mul analyticAt_const hId, taylor_id,
      taylor_const, taylor_const, map_one]
  have hp : Taylor p = X - 10*X^2 + 9*X^3 := by
    unfold p
    have hp1 : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
    have hp9 : AnalyticAt ℂ (fun z : ℂ => 1-9*z) 0 := by fun_prop
    erw [taylor_mul (hId.mul hp1) hp9, taylor_mul hId hp1, taylor_id,
      show (fun z : ℂ => 1-z) = (fun z : ℂ => 1-1*z) by simp, hL, hL]
    simp only [map_one, map_ofNat]
    ring
  have hq : Taylor q = 9*X-3 := by
    unfold q
    erw [taylor_sub h9 (analyticAt_const (v := (3:ℂ))), taylor_mul analyticAt_const hId,
      taylor_id, taylor_const, taylor_const]
    simp only [map_ofNat]
  erw [taylor_add hm.deriv hn, taylor_deriv, taylor_mul (hP 0) ha.deriv, taylor_deriv,
    taylor_mul (hQ 0) ha, hp, hq, taylor_const, map_zero] at hs
  exact hs

private theorem gen_coeff (n : ℕ) : PowerSeries.coeff n (Taylor generating) = (A002893 n : ℂ) := by
  let g := Taylor generating
  let D := PowerSeries.derivative ℂ
  have h := gen_poly_series
  dsimp at h
  change D ((X - 10*X^2 + 9*X^3) * D g) + (9*X-3)*g = 0 at h
  have hmul (n : ℕ) : PowerSeries.coeff (n+2) (X^3*D g) = (n : ℂ) * PowerSeries.coeff n g := by
    cases n with
    | zero => simp [pow_succ, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ n => simp [pow_succ, mul_assoc, PowerSeries.coeff_succ_X_mul,
        D, PowerSeries.coeff_derivative, Nat.cast_add_one, mul_comm]
  have hrec (m : ℕ) :
      ((m:ℂ)+2)^2 * PowerSeries.coeff (m+2) g =
        (10*(m:ℂ)^2+30*m+23)*PowerSeries.coeff (m+1) g -
          9*((m:ℂ)+1)^2*PowerSeries.coeff m g := by
    have hh := congrArg (PowerSeries.coeff (R := ℂ) (m+1)) h
    rw [map_add, map_zero, PowerSeries.coeff_derivative] at hh
    rw [add_mul, sub_mul, map_add, map_sub, mul_assoc 10, mul_assoc 9,
      show (10:ℂ⟦X⟧) = C 10 by simp only [map_ofNat], show (9:ℂ⟦X⟧) = C 9 by simp only [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hmul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      show (X:ℂ⟦X⟧)^2*D g = X*(X*D g) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hh
    rw [sub_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      show (3:ℂ⟦X⟧) = C 3 by simp only [map_ofNat], PowerSeries.coeff_C_mul] at hh
    push_cast at hh
    linear_combination hh
  have h0 : PowerSeries.coeff 0 g = 1 := by simp [g, gen_at_zero]
  have h1 : PowerSeries.coeff 1 g = 3 := by
    have hh := generating_ode.self_of_nhds
    have hz := gen_at_zero
    simp only [zero_mul, zero_pow (by decide : (2:ℕ)≠0), mul_zero, sub_zero, add_zero, one_mul,
      zero_sub, hz, mul_one, zero_add] at hh
    have h1' : deriv generating 0 = 3 := by linear_combination hh
    simpa [g, iteratedDeriv_succ'] using h1'
  induction n using Nat.twoStepInduction with
  | zero => simpa only [show A002893 0 = 1 by rfl, Nat.cast_one] using h0
  | one => simpa only [show A002893 1 = 3 by rfl, Nat.cast_ofNat] using h1
  | more n ih0 ih1 =>
    have hh := hrec n
    change PowerSeries.coeff n g = _ at ih0
    change PowerSeries.coeff (n+1) g = _ at ih1
    rw [ih0, ih1] at hh
    have hr : ((n:ℂ)+2)^2 * (A002893 (n+2) : ℂ) =
      (10*(n:ℂ)^2+30*n+23)*(A002893 (n+1) : ℂ) -
        9*((n:ℂ)+1)^2*(A002893 n : ℂ) := by
      simpa using congrArg (algebraMap ℚ ℂ) (a002893_recurrence n)
    change PowerSeries.coeff (n+2) g = _
    have hn : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    exact hh.trans hr.symm

private theorem gen_matches (x : ℝ) (hx : x ∈ Ico (0:ℝ) (1/9)) :
    generating (x:ℂ) = aSeries.sum (x:ℂ) := by
  have hpoly : Taylor generating = Taylor aSeries.sum := by
    rw [taylor_eq_series (aSeries_hfp : HasFPowerSeriesAt aSeries.sum
      (ofScalars ℂ (fun n => (A002893 n : ℂ))) 0)]
    ext n
    simpa only [PowerSeries.coeff_mk] using gen_coeff n
  have hh : generating =ᶠ[𝓝 (0:ℂ)] aSeries.sum := by
    have h1 := hasFPowerSeriesAt_iff.mp (analytic_coeff_series gen_analytic_zero)
    have h2 := hasFPowerSeriesAt_iff.mp (analytic_coeff_series aSeries_hfp.analyticAt)
    rw [hpoly] at h1
    filter_upwards [h1,h2] with z hz hw
    simpa using hz.unique hw
  let S := Complex.ofReal '' Ico (0:ℝ) (1/9)
  have hS : IsPreconnected S := (convex_Ico (0:ℝ) (1/9)).isPreconnected.image _
    Complex.continuous_ofReal.continuousOn
  have h0 : (0:ℂ) ∈ S := ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  have ha : AnalyticOnNhd ℂ generating S := by
    rintro z ⟨x,hx,rfl⟩
    have hp : 0 < 1-3*x := by linarith [hx.2]
    have hv := genArgumentR_mem hx
    apply generating_analytic
    · exact_mod_cast hp.ne'
    · rw [Metric.mem_ball, dist_zero_right, show generatingArgument (x:ℂ) = (genArgumentR x:ℂ) by
        simp [generatingArgument, genArgumentR], Complex.norm_real, Real.norm_of_nonneg hv.1]
      exact hv.2
  have hb : AnalyticOnNhd ℂ aSeries.sum S := by
    rintro z ⟨x,hx,rfl⟩
    apply FormalMultilinearSeries.analyticOnNhd
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hx.1]
    apply lt_of_lt_of_le _ aSeries_radius
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1]
    simpa [NNReal.coe_div] using hx.2
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb hS h0 hh ⟨x,hx,rfl⟩

theorem expansion_first {c : ℕ → ℝ} (hc : IsExpansion c) : c 0 = 1 := by
  have hscale : 0 < scale := by unfold scale; positivity
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)*moments n) atTop (𝓝 (c 0)) := by
    simpa [normalized_moments] using expansion_coeff_limit hc 0
  have h : Tendsto (fun n : ℕ => (n:ℝ)*aNorm n) atTop (𝓝 (c 0 / scale)) := by
    apply (h0.div_const scale).congr'
    filter_upwards with n
    dsimp [moments, aNorm]
    field_simp
  have hab := log_series_limit (by simpa [Function.comp_def] using h.comp (tendsto_add_atTop_nat 1))
  have hg := gen_log_limit
  have heq : (fun x => ∑' n : ℕ, aNorm n * x^n) =ᶠ[𝓝[<] (1:ℝ)]
      (fun x => genR (x/9)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hx' : x/9 ∈ Ico (0:ℝ) (1/9) :=
       ⟨by have := hx.1; positivity, div_lt_div_of_pos_right hx.2 (by norm_num)⟩
    apply Complex.ofReal_injective
    rw [← generating_real, gen_matches _ hx', aSeries, ← ofScalarsSum, ofScalars_sum_eq,
      Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp [aNorm, smul_eq_mul, div_pow]
    ring
  rw [tendsto_congr' (heq.fun_div EventuallyEq.rfl)] at hab
  have hh := tendsto_nhds_unique hab hg
  unfold scale at hh
  field_simp [Real.pi_ne_zero, show Real.sqrt 3 ≠ 0 by positivity] at hh
  linarith

end A274600

end

-- The Borel equation determines the remaining coefficients from the constant term.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries Asymptotics
open scoped PowerSeries

namespace A274600

open OMA.S_oeis_a274600

noncomputable def Y (z : ℂ) : ℂ := 9 * E z
noncomputable def borelValue (z : ℂ) : ℂ := (4/3)*Y z*density (Y z)

theorem Y_zero : Y 0 = 9 := by simp [Y, E_zero]
theorem Y_analytic (z : ℂ) : AnalyticAt ℂ Y z := analyticAt_const.mul (E_analytic z)

theorem Y_deriv (z : ℂ) : HasDerivAt Y (-(L:ℂ)*Y z) z := by
  have h := (E_hasDeriv z).const_mul (9:ℂ)
  apply h.congr_deriv
  unfold Y
  ring

theorem Y_real (x : ℝ) : Y x = (YR x : ℂ) := by
  have h : (9:ℂ)=Complex.exp (L:ℂ) := by
    rw [← Complex.ofReal_exp, L, Real.exp_log (by norm_num : 0 < (9:ℝ))]
    norm_num
  rw [Y, E, h, ← Complex.exp_add, YR, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem borelValue_real (x : ℝ) : borelValue x = (borelValueR x : ℂ) := by
  rw [borelValue, Y_real, density]
  have h : densityArgument (YR x : ℂ) = (densityArgumentR (YR x) : ℂ) := by
    simp [densityArgument, densityArgumentR]
  rw [h, hg_real]
  unfold densityWeight borelValueR
  push_cast
  ring

theorem borelValue_analytic_zero : AnalyticAt ℂ borelValue 0 := by
  have hd : AnalyticAt ℂ density (Y 0) := by
    rw [Y_zero]
    exact density_analytic (by norm_num) (by rw [densityArgument_nine]; exact Metric.mem_ball_self zero_lt_one)
  exact (analyticAt_const.mul (Y_analytic 0)).mul (hd.comp (Y_analytic 0))

theorem borelValue_zero : borelValue 0 = 1 := by
  norm_num [borelValue, Y_zero, density, densityWeight, densityArgument_nine, hg_value_zero]

theorem borelValue_ode : ∀ᶠ z in 𝓝 (0:ℂ),
    borelP z * deriv (deriv borelValue) z + borelQ z * deriv borelValue z +
      borelR z * borelValue z = 0 := by
  have hY : Tendsto Y (𝓝 (0:ℂ)) (𝓝 (9:ℂ)) := by
    simpa [Y_zero] using (Y_analytic 0).continuousAt.tendsto
  have hop : ∀ᶠ y in 𝓝 (9:ℂ), AnalyticAt ℂ density y :=
    (density_analytic (by norm_num : (9:ℂ)+3 ≠ 0)
      (by rw [densityArgument_nine]; exact Metric.mem_ball_self zero_lt_one)).eventually_analyticAt
  have hd := hY density_ode
  have ha := hY hop
  filter_upwards [hd, ha] with z hz hza
  change AnalyticAt ℂ density (Y z) at hza
  change (Y z*(Y z-1)*(Y z-9))*deriv (deriv density) (Y z) +
    (3*(Y z)^2-20*Y z+9)*deriv density (Y z) + (Y z-3)*density (Y z) = 0 at hz
  let q : ℂ → ℂ := fun w => (4/3)*Y w
  have hq (w : ℂ) : HasDerivAt q (-(L:ℂ)*q w) w := by
    apply ((Y_deriv w).const_mul (4/3:ℂ)).congr_deriv
    dsimp [q]
    ring
  have hq2 : HasDerivAt (fun w => -(L:ℂ)*q w) ((L:ℂ)^2*q z) z :=
    ((hq z).const_mul (-(L:ℂ))).congr_deriv (by ring)
  have hy2 : HasDerivAt (fun w => -(L:ℂ)*Y w) ((L:ℂ)^2*Y z) z :=
    ((Y_deriv z).const_mul (-(L:ℂ))).congr_deriv (by ring)
  obtain ⟨h1,h2⟩ := deriv2_mul_comp (Eventually.of_forall hq) (Eventually.of_forall Y_deriv) hq2 hy2 hza
  change deriv borelValue z = _ at h1
  change deriv (deriv borelValue) z = _ at h2
  have hE : E z = Y z/9 := by unfold Y; ring
  rw [h1,h2]
  unfold borelP borelQ borelR
  rw [hE]
  unfold borelValue q
  linear_combination ((L:ℂ)^2*(4/3)*(Y z)^2/9)*hz

private theorem cexp_taylor (a : ℂ) :
    Taylor (fun z : ℂ => Complex.exp (a*z)) = (PowerSeries.exp ℂ).rescale a := by
  let f : ℂ → ℂ := fun z => Complex.exp (a*z)
  have hd : deriv f = fun z => a*f z := by
    funext z
    have h := ((hasDerivAt_id z).const_mul a).cexp.deriv
    simpa [f, mul_comm] using h
  have hi (n : ℕ) : iteratedDeriv n f = fun z => a^n*f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      rw [deriv_const_mul_field, hd]
      simp [pow_succ]
      ring
  ext n
  change PowerSeries.coeff n (Taylor f) = _
  rw [coeff_Taylor, hi n, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [f, div_eq_mul_inv]

private theorem taylor_E : Taylor E = (PowerSeries.exp ℂ).rescale (-(L:ℂ)) :=
  cexp_taylor _

private theorem taylor_E2 :
    Taylor (fun z => E z * E z) = (PowerSeries.exp ℂ).rescale (-2*(L:ℂ)) := by
  convert cexp_taylor (-2*(L:ℂ)) using 2
  funext z
  rw [E, ← Complex.exp_add]
  congr 1
  ring

theorem derivative_rescale_map (a : ℝ) (p : ℝ⟦X⟧) :
    PowerSeries.derivative ℂ ((PowerSeries.map Complex.ofRealHom) (p.rescale a)) =
      C (a:ℂ) * (PowerSeries.map Complex.ofRealHom) ((PowerSeries.derivative ℝ p).rescale a) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
    PowerSeries.coeff_C_mul, Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, pow_succ]
  ring

noncomputable def normalizedFormal (c : ℕ → ℝ) : ℂ⟦X⟧ :=
  PowerSeries.map Complex.ofRealHom ((borelSeries c).rescale L)

private theorem map_rescale_exp (j : ℝ) :
    PowerSeries.map Complex.ofRealHom ((shiftExp j).rescale L) =
      (PowerSeries.exp ℂ).rescale (-(j:ℂ)*(L:ℂ)) := by
  ext n
  have he : PowerSeries.coeff n (PowerSeries.exp ℂ) = 1 / (n.factorial:ℂ) := by
    simp [PowerSeries.coeff_exp]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, shiftExp_coeff, he,
    Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_pow, div_eq_mul_inv, Complex.ofReal_inv]
  ring

private theorem normalized_ode_coeffs :
    let m := (PowerSeries.map Complex.ofRealHom).comp (PowerSeries.rescale L)
    Taylor borelP = m odeP ∧ Taylor borelQ = C (L:ℂ) * m odeQ ∧
      Taylor borelR = C ((L:ℂ)^2) * m odeR := by
  dsimp
  have h1 : AnalyticAt ℂ (fun z => E z - 1) 0 := (E_analytic 0).sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun z => 9 * E z - 1) 0 := (analyticAt_const.mul (E_analytic 0)).sub analyticAt_const
  have h9 : AnalyticAt ℂ (fun z => (9:ℂ)*E z) 0 := analyticAt_const.mul (E_analytic 0)
  have h10 : AnalyticAt ℂ (fun z => (10:ℂ)*E z) 0 := analyticAt_const.mul (E_analytic 0)
  have h3 : AnalyticAt ℂ (fun z => (3:ℂ)*E z) 0 := analyticAt_const.mul (E_analytic 0)
  have hprod : Taylor (fun z => E z * E z) = Taylor E * Taylor E :=
    taylor_mul (E_analytic 0) (E_analytic 0)
  rw [taylor_E2] at hprod
  refine ⟨?_, ?_, ?_⟩
  · unfold borelP odeP
    erw [taylor_mul h1 h2, taylor_sub (E_analytic 0) analyticAt_const,
      taylor_sub h9 analyticAt_const, taylor_mul analyticAt_const (E_analytic 0), taylor_const, taylor_const]
    simp only [map_add,map_mul,map_sub,map_one,map_ofNat]
    rw [map_rescale_exp, map_rescale_exp]
    norm_num
    rw [taylor_E] at hprod
    rw [taylor_E, show -((2:ℂ)*(L:ℂ)) = -2*(L:ℂ) by ring]
    linear_combination -9*hprod
  · unfold borelQ odeQ
    have hQ : AnalyticAt ℂ (fun z => (2:ℂ)-10*E z) 0 := analyticAt_const.sub h10
    erw [taylor_mul analyticAt_const hQ, taylor_sub analyticAt_const h10,
      taylor_mul analyticAt_const (E_analytic 0), taylor_const, taylor_const,taylor_const]
    simp only [map_sub,map_mul,map_ofNat,map_rescale_exp,taylor_E]
    norm_num
  · unfold borelR odeR
    have hR : AnalyticAt ℂ (fun z => (1:ℂ)-3*E z) 0 := analyticAt_const.sub h3
    erw [taylor_mul analyticAt_const hR, taylor_sub analyticAt_const h3,
      taylor_mul analyticAt_const (E_analytic 0), taylor_const, taylor_const,taylor_const]
    simp only [map_sub,map_mul,map_one,map_ofNat,map_rescale_exp,taylor_E]
    norm_num

private theorem normalized_formal_ode {c : ℕ → ℝ} (hc : IsExpansion c) :
    let f := normalizedFormal c
    let d := PowerSeries.derivative ℂ
    Taylor borelP * d (d f) + Taylor borelQ * d f + Taylor borelR * f = 0 := by
  dsimp
  obtain ⟨hp,hq,hr⟩ := normalized_ode_coeffs
  dsimp at hp hq hr
  have hov := congrArg ((PowerSeries.map Complex.ofRealHom).comp
    (PowerSeries.rescale L)) (formal_borel_ode hc)
  simp only [map_add,map_mul,map_zero,RingHom.comp_apply] at hov
  unfold normalizedFormal
  erw [hp,hq,hr, derivative_rescale_map, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero, derivative_rescale_map, map_pow]
  linear_combination C (L:ℂ)^2 * hov

private theorem taylor_solution_ode :
    let f := Taylor borelValue
    let d := PowerSeries.derivative ℂ
    Taylor borelP * d (d f) + Taylor borelQ * d f + Taylor borelR * f = 0 := by
  dsimp
  let f := borelValue
  have hf := borelValue_analytic_zero
  have hp := borelP_analytic 0
  have hq : AnalyticAt ℂ borelQ 0 := by
    unfold borelQ
    exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul (E_analytic 0)))
  have hr : AnalyticAt ℂ borelR 0 := by
    unfold borelR
    exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul (E_analytic 0)))
  have ho := taylor_congr (borelValue_ode : (fun z => borelP z * deriv (deriv borelValue) z +
    borelQ z * deriv borelValue z + borelR z * borelValue z) =ᶠ[𝓝 0] (fun _ => 0))
  erw [taylor_add ((hp.mul hf.deriv.deriv).add (hq.mul hf.deriv)) (hr.mul hf),
    taylor_add (hp.mul hf.deriv.deriv) (hq.mul hf.deriv), taylor_mul hp hf.deriv.deriv,
    taylor_mul hq hf.deriv, taylor_mul hr hf, taylor_deriv, taylor_deriv, taylor_const, map_zero] at ho
  exact ho

end A274600

namespace A274600

open OMA.S_oeis_a274600

theorem regular_ode_zero (P Q R f : ℂ⟦X⟧)
    (hP : PowerSeries.coeff 0 P = 0)
    (hQ : PowerSeries.coeff 0 Q = PowerSeries.coeff 1 P)
    (hR : PowerSeries.coeff 1 P ≠ 0)
    (h₀ : PowerSeries.coeff 0 f = 0)
    (h : P * PowerSeries.derivative ℂ (PowerSeries.derivative ℂ f) +
      Q * PowerSeries.derivative ℂ f + R * f = 0) : f = 0 := by
  let D := PowerSeries.derivative ℂ
  ext k
  simp only [map_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact h₀
    | succ n =>
      have hR0 : PowerSeries.coeff n (R*f) = 0 := by
        rw [PowerSeries.coeff_mul]
        apply sum_eq_zero
        intro p hp
        rw [ih p.2 (by have := mem_antidiagonal.mp hp; omega), mul_zero]
      have hQ0 : PowerSeries.coeff n (Q*D f) =
          PowerSeries.coeff 0 Q * (((n:ℂ)+1)*PowerSeries.coeff (n+1) f) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0,n)]
        · simp [D, PowerSeries.coeff_derivative, mul_comm]
        · intro p hp hpne
          have hlt : p.2 < n := by
            rcases p with ⟨i,j⟩
            have hsum := mem_antidiagonal.mp hp
            dsimp at hsum ⊢
            by_contra! hbad
            exact hpne (Prod.ext (by dsimp; omega) (by dsimp; omega))
          simp [D, PowerSeries.coeff_derivative, ih _ (by omega : p.2+1 < n+1)]
        · simp
      have hP0 : PowerSeries.coeff n (P*D (D f)) =
          PowerSeries.coeff 1 P * ((n:ℂ)*((n:ℂ)+1)*PowerSeries.coeff (n+1) f) := by
        cases n with
        | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, zero_mul]
          simp
        | succ n =>
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1,n)]
          · simp only [D, PowerSeries.coeff_derivative, Nat.cast_succ]
            ring
          · intro p hp hpne
            rcases p with ⟨i,j⟩
            have hsum := mem_antidiagonal.mp hp
            dsimp at hsum
            by_cases hi : i = 0
            · simp [hi, hP]
            · have hi' : 1 < i := by
                by_contra! hbad
                exact hpne (by congr <;> omega)
              simp [D, PowerSeries.coeff_derivative, ih _ (by omega : j+1+1 < n+1+1)]
          · simp [HasAntidiagonal.mem_antidiagonal, Nat.add_comm]
      have heq := congrArg (PowerSeries.coeff n) h
      change PowerSeries.coeff n (P*D (D f)+Q*D f+R*f) = _ at heq
      rw [map_add, map_add, hP0, hQ0, hR0, add_zero, hQ, map_zero] at heq
      have hf : (PowerSeries.coeff 1 P * ((n:ℂ)+1)^2) * PowerSeries.coeff (n+1) f = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hR
        (pow_ne_zero 2 (by exact_mod_cast (Nat.succ_ne_zero n))))

noncomputable def bNorm (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  L^n * (expandedTerm c n / (n.factorial : ℝ))

theorem bNorm_coeff {c : ℕ → ℝ} (hc : IsExpansion c) (n : ℕ) :
    PowerSeries.coeff n (Taylor borelValue) = (bNorm c n : ℂ) := by
  let p := Taylor borelValue
  let q := normalizedFormal c
  have heq : ∀ i : ℕ, PowerSeries.coeff i q = (bNorm c i : ℂ) := by
    intro i
    simp [q, normalizedFormal, borelSeries, bNorm, PowerSeries.coeff_map, PowerSeries.coeff_rescale]
  have hp0 : PowerSeries.coeff 0 (Taylor borelP) = 0 := by simp [borelP, E_zero]
  have hP1 : PowerSeries.coeff 1 (Taylor borelP) = -8*(L:ℂ) := by
    simp [iteratedDeriv_succ', borelP_prime, borelP, borelQ, E_zero]
    ring
  have hQ0 : PowerSeries.coeff 0 (Taylor borelQ) = -8*(L:ℂ) := by
    simp [borelQ, E_zero]
    ring
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast L_pos.ne'
  have hf0 : PowerSeries.coeff 0 (p-q) = 0 := by
    rw [map_sub, heq]
    simp [p, borelValue_zero, bNorm, expandedTerm, expansion_first hc]
  have hpq := regular_ode_zero (Taylor borelP) (Taylor borelQ) (Taylor borelR) (p-q)
    hp0 (hQ0.trans hP1.symm) (by rw [hP1]; exact mul_ne_zero (by norm_num) hL) hf0 (by
      have hp := taylor_solution_ode
      have hq := normalized_formal_ode hc
      dsimp at hp hq
      simp only [map_sub, mul_sub]
      linear_combination hp - hq)
  change PowerSeries.coeff n p = _
  rw [sub_eq_zero.mp hpq]
  exact heq n

theorem bNorm_limit {c : ℕ → ℝ} (hc : IsExpansion c) :
    Tendsto (fun n : ℕ => (n:ℝ)*bNorm c n) atTop (𝓝 (1/(Real.pi*Real.sqrt 3))) := by
  obtain ⟨d,hd⟩ := borel_coeff_converges borelValue_analytic_zero borelValue_ode
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*bNorm c n) atTop (𝓝 d.re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hd
    simpa [Function.comp_def, bNorm_coeff hc] using h
  let s : FormalMultilinearSeries ℂ ℂ ℂ := ofScalars ℂ (fun n => (bNorm c n : ℂ))
  have hs : 1 ≤ s.radius := by
    have hnorm := hd.norm
    have hbound := hnorm.eventually_lt_const (show ‖d‖ < ‖d‖+1 by linarith)
    apply s.le_radius_of_eventually_le (‖d‖+1) (r := 1)
    filter_upwards [hbound, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn0
    calc
      _ = ‖(bNorm c n : ℂ)‖ := by simp [s]
      _ ≤ (n:ℝ)*‖(bNorm c n : ℂ)‖ := by
        simpa using mul_le_mul_of_nonneg_right hn' (norm_nonneg (bNorm c n : ℂ))
      _ ≤ ‖d‖+1 := by simpa [norm_mul, bNorm_coeff hc] using hn.le
  have hsF : HasFPowerSeriesAt s.sum s 0 :=
    (s.hasFPowerSeriesOnBall (zero_lt_one.trans_le hs)).hasFPowerSeriesAt
  have hbF : HasFPowerSeriesAt borelValue s 0 := by
    simpa only [bNorm_coeff hc] using analytic_coeff_series borelValue_analytic_zero
  have hbEq : s.sum =ᶠ[𝓝 (0:ℂ)] borelValue := by
    have h1 := hasFPowerSeriesAt_iff.mp hsF
    have h2 := hasFPowerSeriesAt_iff.mp hbF
    filter_upwards [h1,h2] with z hz hw
    simpa using hz.unique hw
  let S := Complex.ofReal '' Ico (0:ℝ) 1
  have hS : IsPreconnected S := (convex_Ico (0:ℝ) 1).isPreconnected.image _
    Complex.continuous_ofReal.continuousOn
  have hS0 : (0:ℂ) ∈ S := ⟨0,⟨le_rfl, zero_lt_one⟩,by simp⟩
  have hbA : AnalyticOnNhd ℂ borelValue S := by
    rintro z ⟨x,hx,rfl⟩
    have hy := yr_gt_one hx.2
    have hp : 0 < YR x + 3 := by linarith
    have ha := densityArgumentR_mem hy
    have hA : AnalyticAt ℂ density (Y (x:ℂ)) := by
      rw [Y_real]
      apply density_analytic
      · exact_mod_cast hp.ne'
      · rw [Metric.mem_ball, dist_zero_right, show densityArgument (YR x : ℂ) =
          (densityArgumentR (YR x) : ℂ) by simp [densityArgument, densityArgumentR],
          Complex.norm_real, Real.norm_of_nonneg ha.1]
        exact ha.2
    exact (analyticAt_const.mul (Y_analytic x)).mul (hA.comp (Y_analytic x))
  have hsA : AnalyticOnNhd ℂ s.sum S := by
    rintro z ⟨x,hx,rfl⟩
    apply FormalMultilinearSeries.analyticOnNhd
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hx.1]
    exact (ENNReal.ofReal_lt_one.mpr hx.2).trans_le hs
  have heq := hsA.eqOn_of_preconnected_of_eventuallyEq hbA hS hS0 hbEq
  have heqR : (fun x : ℝ => ∑' n, bNorm c n*x^n) =ᶠ[𝓝[<] (1:ℝ)] borelValueR := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    apply Complex.ofReal_injective
    rw [← borelValue_real, ← heq (show (x:ℂ) ∈ S from ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩)]
    rw [Complex.ofReal_tsum, show s.sum (x:ℂ) = ∑' n, (bNorm c n : ℂ)*(x:ℂ)^n by
      change ofScalarsSum (fun n => (bNorm c n : ℂ)) (x:ℂ) = _
      simp [ofScalars_sum_eq, smul_eq_mul]]
    simp
  have hlog := log_series_limit (by
    simpa [Function.comp_def] using ht.comp (tendsto_add_atTop_nat 1))
  rw [tendsto_congr' (heqR.fun_div EventuallyEq.rfl)] at hlog
  rwa [tendsto_nhds_unique hlog borel_log_limit] at ht

end A274600

open A274600

theorem OMA.solution : type_of% @OMA.S_oeis_a274600.main := by
  intro c hc
  have hL : L = 2 * Real.log 3 := by
    rw [L, show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  have hK : 0 < Real.pi * Real.sqrt 3 := by positivity
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := (bNorm_limit hc).mul_const (Real.pi * Real.sqrt 3)
  rw [one_div_mul_cancel hK.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  simp only [bNorm, expandedTerm, hL, Nat.succ_sub_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Pi.div_apply]
  have hbase : (2:ℝ)*Real.log 3 = 4/(2/Real.log 3) := by field_simp; ring
  rw [hbase, div_pow]
  field_simp

end
