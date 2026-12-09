import OMAStatements.S_mo_344228
import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set


namespace OMA.D344228

noncomputable def v (n : ℕ) : Fin 2 → ℝ := fun j => if j = 0 then (n : ℝ) ^ 2 else -((n : ℝ) ^ 2)

noncomputable def mu : Measure (Fin 2 → ℝ) :=
  Measure.sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (n + 2)) • (Measure.dirac (v n) + Measure.dirac (-v n)))

lemma mu_apply {s : Set (Fin 2 → ℝ)} (hs : MeasurableSet s) :
    mu s = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 2) * (s.indicator 1 (v n) + s.indicator 1 (-v n)) := by
  rw [mu, Measure.sum_apply _ hs]
  congr 1
  ext n
  rw [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    smul_eq_mul]

lemma mu_univ : mu univ = 1 := by
  rw [mu_apply MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply]
  have h : ∀ n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 2) * (1 + 1) = 2⁻¹ * (2⁻¹ ^ n) := by
    intro n
    rw [pow_succ, mul_assoc, one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      mul_one, pow_succ, mul_comm]
  simp only [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

instance : IsProbabilityMeasure mu := ⟨mu_univ⟩

lemma mu_offdiag : mu {x | x 1 ≠ -x 0} = 0 := by
  have hm : MeasurableSet {x : Fin 2 → ℝ | x 1 ≠ -x 0} :=
    (measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0).neg).compl
  rw [mu_apply hm]
  have : ∀ n : ℕ, (v n) ∉ {x : Fin 2 → ℝ | x 1 ≠ -x 0} ∧ (-v n) ∉ {x : Fin 2 → ℝ | x 1 ≠ -x 0} := by
    intro n
    simp [v]
  simp [this]

lemma mu_tail (K : ℝ) (n : ℕ) (hK : K < (n : ℝ) ^ 2) :
    (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≤ mu {x | K < |x 0|} := by
  have hm : MeasurableSet {x : Fin 2 → ℝ | K < |x 0|} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0).abs
  rw [mu_apply hm]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  have h1 : v n ∈ {x : Fin 2 → ℝ | K < |x 0|} := by
    show K < |(n : ℝ) ^ 2|
    rwa [abs_of_nonneg (by positivity)]
  have h2 : -v n ∈ {x : Fin 2 → ℝ | K < |x 0|} := by
    show K < |-((n : ℝ) ^ 2)|
    rwa [abs_neg, abs_of_nonneg (by positivity)]
  rw [indicator_of_mem h1, indicator_of_mem h2]
  simp only [Pi.one_apply]
  rw [one_add_one_eq_two, pow_succ _ (n + 1), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

lemma abs_v (n : ℕ) (j : Fin 2) : |v n j| = (n : ℝ) ^ 2 := by
  fin_cases j <;> simp [v]

lemma mu_integrable (j : Fin 2) : Integrable (fun x : Fin 2 → ℝ => x j) mu := by
  refine ⟨(continuous_apply j).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, mu, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac]
  have key : ∀ n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 2) • (‖v n j‖ₑ + ‖(-v n) j‖ₑ) =
      ENNReal.ofReal ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n / 2) := by
    intro n
    rw [Pi.neg_apply, enorm_neg, Real.enorm_eq_ofReal_abs, abs_v, smul_eq_mul, ← two_mul]
    have e1 : (2 : ℝ≥0∞)⁻¹ ^ (n + 2) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ 2) = ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp only [key]
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n / 2) :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).div_const 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_lt_top

lemma mu_integral (j : Fin 2) : (∫ x, x j ∂mu) = 0 := by
  have h := integral_sum_measure (mu_integrable j)
  rw [mu, h]
  have : ∀ n : ℕ, (∫ x : Fin 2 → ℝ, x j ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 2)) •
      (Measure.dirac (v n) + Measure.dirac (-v n)))) = 0 := by
    intro n
    rw [integral_smul_measure, integral_add_measure (integrable_dirac enorm_lt_top)
      (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac, Pi.neg_apply, add_neg_cancel,
      smul_zero]
  simp only [this, tsum_zero]

lemma position_succ {m : ℕ} (x : Fin m → Fin 2 → ℝ) (s : ℕ) (hs : s < m) (j : Fin 2) :
    OMA.S_mo_344228.position x (s + 1) j = OMA.S_mo_344228.position x s j + x ⟨s, hs⟩ j := by
  unfold OMA.S_mo_344228.position
  rw [Finset.sum_filter, Finset.sum_filter]
  have : x ⟨s, hs⟩ j = ∑ i : Fin m, if i = ⟨s, hs⟩ then x i j else 0 := by
    simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases i with ⟨i, hi⟩
  by_cases h1 : i < s
  · have h2 : i < s + 1 := by omega
    have h3 : (⟨i, hi⟩ : Fin m) ≠ ⟨s, hs⟩ := by
      intro h; simp at h; omega
    simp [h1, h2, h3]
  · by_cases h2 : i = s
    · subst h2; simp
    · have h3 : ¬ i < s + 1 := by omega
      have h4 : (⟨i, hi⟩ : Fin m) ≠ ⟨s, hs⟩ := by
        intro h; simp at h; omega
      simp [h1, h3, h4]

lemma position_zero {m : ℕ} (x : Fin m → Fin 2 → ℝ) (j : Fin 2) :
    OMA.S_mo_344228.position x 0 j = 0 := by
  simp [OMA.S_mo_344228.position]

lemma position_anti {m : ℕ} (x : Fin m → Fin 2 → ℝ) (hx : ∀ i, x i 1 = -x i 0) (s : ℕ) :
    OMA.S_mo_344228.position x s 1 = -OMA.S_mo_344228.position x s 0 := by
  unfold OMA.S_mo_344228.position
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hx i)

lemma stays_sub {m : ℕ} (k : Fin 2 → ℝ) (hk : ∀ j, 0 < k j) :
    (OMA.S_mo_344228.stays k : Set (Fin m → Fin 2 → ℝ)) ⊆
      (Set.pi univ fun _ => {x : Fin 2 → ℝ | k 0 + k 1 < |x 0|}ᶜ) ∪
        ⋃ i : Fin m, (fun x : Fin m → Fin 2 → ℝ => x i) ⁻¹' {x : Fin 2 → ℝ | x 1 ≠ -x 0} := by
  intro x hx
  by_cases hd : ∀ i, x i 1 = -x i 0
  · left
    have hb : ∀ s, s ≤ m → -k 1 ≤ OMA.S_mo_344228.position x s 0 ∧
        OMA.S_mo_344228.position x s 0 ≤ k 0 := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0
        rw [position_zero]
        exact ⟨by linarith [hk 1], (hk 0).le⟩
      · have a0 := hx s h0 hs 0
        have a1 := hx s h0 hs 1
        rw [position_anti x hd] at a1
        constructor <;> linarith
    intro i _
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    have e := position_succ x i.val i.isLt 0
    have b1 := hb (i.val + 1) i.isLt
    have b2 := hb i.val i.isLt.le
    rw [abs_le]
    constructor <;> linarith
  · right
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    exact mem_iUnion.2 ⟨i, hi⟩

lemma stays_bound (m : ℕ) (k : Fin 2 → ℝ) (hk : ∀ j, 0 < k j) (n : ℕ)
    (hK : k 0 + k 1 < (n : ℝ) ^ 2) :
    (Measure.pi (fun _ : Fin m => mu)).real (OMA.S_mo_344228.stays k) ≤
      (1 - (2 : ℝ)⁻¹ ^ (n + 1)) ^ m := by
  have hGm : MeasurableSet {x : Fin 2 → ℝ | k 0 + k 1 < |x 0|} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0).abs
  have hG : mu {x : Fin 2 → ℝ | k 0 + k 1 < |x 0|}ᶜ ≤ 1 - (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    rw [prob_compl_eq_one_sub hGm]
    exact tsub_le_tsub_left (mu_tail _ n hK) 1
  have h1 : Measure.pi (fun _ : Fin m => mu) (OMA.S_mo_344228.stays k) ≤
      (1 - (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) ^ m := by
    calc Measure.pi (fun _ : Fin m => mu) (OMA.S_mo_344228.stays k)
        ≤ Measure.pi (fun _ : Fin m => mu) ((Set.pi univ fun _ => {x : Fin 2 → ℝ | k 0 + k 1 < |x 0|}ᶜ) ∪
          ⋃ i : Fin m, (fun x : Fin m → Fin 2 → ℝ => x i) ⁻¹' {x : Fin 2 → ℝ | x 1 ≠ -x 0}) :=
          measure_mono (stays_sub k hk)
      _ ≤ Measure.pi (fun _ : Fin m => mu) (Set.pi univ fun _ => {x : Fin 2 → ℝ | k 0 + k 1 < |x 0|}ᶜ) +
          Measure.pi (fun _ : Fin m => mu) (⋃ i : Fin m,
            (fun x : Fin m → Fin 2 → ℝ => x i) ⁻¹' {x : Fin 2 → ℝ | x 1 ≠ -x 0}) := measure_union_le _ _
      _ = (mu {x : Fin 2 → ℝ | k 0 + k 1 < |x 0|}ᶜ) ^ m := by
          have hz : Measure.pi (fun _ : Fin m => mu) (⋃ i : Fin m,
              (fun x : Fin m → Fin 2 → ℝ => x i) ⁻¹' {x : Fin 2 → ℝ | x 1 ≠ -x 0}) = 0 :=
            measure_iUnion_null (fun i => Measure.pi_eval_preimage_null (μ := fun _ : Fin m => mu)
              mu_offdiag)
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hz, add_zero]
      _ ≤ (1 - (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) ^ m := pow_le_pow_left' hG m
  have hle : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [measureReal_def]
  refine le_trans (ENNReal.toReal_mono (by simp) h1) (le_of_eq ?_)
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_ofNat]

lemma four_lt (t : ℕ) (ht : 5 ≤ t) : 4 * t < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have : 4 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht)
    rw [pow_succ]; omega

lemma numeric (t : ℕ) (ht : 5 ≤ t) :
    (1 - (2 : ℝ)⁻¹ ^ t) ^ (4 ^ t) < 1 / ((4 : ℝ) ^ t) ^ 2 := by
  set q : ℝ := (2 : ℝ)⁻¹ ^ t with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hNq : ((2 ^ t : ℕ) : ℝ) * q = 1 := by
    rw [hq]; push_cast; rw [← mul_pow]; norm_num
  have hA : (1 - q) ^ (2 ^ t) ≤ 1 / 2 := by
    have h1 := one_add_mul_le_pow (a := q) (by linarith) (2 ^ t)
    rw [hNq] at h1
    have h2 : (1 - q) ^ (2 ^ t) * (1 + q) ^ (2 ^ t) ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀ (by nlinarith) (by nlinarith)
    have h3 : 0 ≤ (1 - q) ^ (2 ^ t) := pow_nonneg (by linarith) _
    nlinarith
  have hB : (1 - q) ^ (4 ^ t) ≤ (1 / 2 : ℝ) ^ (2 ^ t) := by
    rw [show 4 ^ t = 2 ^ t * 2 ^ t by rw [← mul_pow]; norm_num, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hA _
  have hC : (1 / 2 : ℝ) ^ (2 ^ t) < (1 / 2 : ℝ) ^ (4 * t) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (four_lt t ht)
  have hD : (1 / 2 : ℝ) ^ (4 * t) = 1 / ((4 : ℝ) ^ t) ^ 2 := by
    rw [one_div_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, one_div, one_div]
    ring_nf
  linarith

end OMA.D344228

open OMA.D344228 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344228.main) := by
  intro h
  obtain ⟨C, hC, M, hM⟩ := h 2 (by norm_num) mu inferInstance
    (fun j => ⟨mu_integrable j, mu_integral j⟩)
  set n : ℕ := Nat.ceil (8 * C) + M + 5 with hn
  have hm1 : 1 < 4 ^ (n + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hMm : M ≤ 4 ^ (n + 1) :=
    le_trans (by omega : M ≤ n + 1) (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨k, hk, hP⟩ := hM (4 ^ (n + 1)) hm1 hMm
  have hlog : Real.log (((4 ^ (n + 1) : ℕ) : ℝ)) < 2 * ((n : ℝ) + 1) := by
    push_cast
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    nlinarith
  have hc : 8 * C ≤ (n : ℝ) := by
    have := Nat.le_ceil (8 * C)
    have h2 : ((Nat.ceil (8 * C) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega)
  have hKlt : k 0 + k 1 < (n : ℝ) ^ 2 := by
    have a0 := (hk 0).2
    have a1 := (hk 1).2
    have : C * Real.log (((4 ^ (n + 1) : ℕ) : ℝ)) < C * (2 * ((n : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hlog hC
    nlinarith
  have hb := stays_bound (4 ^ (n + 1)) k (fun j => (hk j).1) n hKlt
  have hnum := numeric (n + 1) (by omega)
  push_cast at hP
  linarith
