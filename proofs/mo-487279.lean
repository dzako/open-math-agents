import OMAStatements.S_mo_487279
import Mathlib

namespace OMA.Aux487279

open Filter MeasureTheory
open scoped Topology ENNReal
open OMA.S_mo_487279

lemma half_hasSum : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) 1 := by
  have h0 := (hasSum_geometric_two).mul_left (1 / 2 : ℝ)
  have e : (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) = fun i : ℕ => 1 / 2 * (1 / 2 : ℝ) ^ i := by
    funext i
    rw [pow_succ]
    ring
  have e2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [e2] at h0
  rw [e]
  exact h0

lemma weight_tsum : ∑' i, weight i = 1 := by
  unfold weight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) half_hasSum.summable,
    half_hasSum.tsum_eq]
  simp

lemma isProb : IsProbabilityMeasure law := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp [weight_tsum]

lemma lintegral_law (f : ℕ → ℝ≥0∞) : ∫⁻ x, f x ∂law = ∑' i, weight i * f i := by
  unfold law
  rw [lintegral_sum_measure]
  congr 1
  funext i
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

lemma integrable_law (f : ℕ → ℝ) (C : ℝ) (h : ∀ i : ℕ, |f i| ≤ C * ((i : ℝ) + 1) ^ 2) :
    Integrable f law := by
  have hC : 0 ≤ C := by
    have h0 := h 0
    simp at h0
    linarith [abs_nonneg (f 0)]
  refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
  rw [HasFiniteIntegral, lintegral_law]
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs]; norm_num [abs_of_pos])
  have hs1 := ((summable_nat_add_iff 1).mpr hs0).mul_left C
  have hs : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * (C * ((i : ℝ) + 1) ^ 2)) := by
    have e : (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * (C * ((i : ℝ) + 1) ^ 2))
        = fun i : ℕ => C * ((((i + 1 : ℕ) : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ (i + 1)) := by
      funext i
      push_cast
      ring
    rw [e]
    exact hs1
  calc ∑' i, weight i * ‖f i‖ₑ
      ≤ ∑' i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1) * (C * ((i : ℝ) + 1) ^ 2)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [weight, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact h i) (by positivity)
    _ = ENNReal.ofReal (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (C * ((i : ℝ) + 1) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma integral_law (f : ℕ → ℝ) (hf : Integrable f law) :
    ∫ x, f x ∂law = ∑' i, (weight i).toReal * f i := by
  have hf' : Integrable f (Measure.sum fun i => weight i • Measure.dirac i) := hf
  have h := hasSum_integral_measure hf'
  have e : (∫ x, f x ∂law) = ∫ x, f x ∂(Measure.sum fun i => weight i • Measure.dirac i) := rfl
  rw [e, ← h.tsum_eq]
  congr 1
  funext i
  rw [integral_smul_measure, integral_dirac]
  rfl

lemma map_law : Measure.map gcdMean law
    = Measure.sum (fun i => weight i • Measure.dirac (gcdMean i)) := by
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, law,
    Measure.sum_apply _ MeasurableSet.of_discrete, Measure.sum_apply _ hs]
  congr 1
  funext i
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hi : gcdMean i ∈ s
  · have hi' : i ∈ gcdMean ⁻¹' s := hi
    rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi']
    simp only [Pi.one_apply]
  · have hi' : i ∉ gcdMean ⁻¹' s := hi
    rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi']

lemma gcd_sum (n k : ℕ) (hn : 0 < n) :
    ∑ j ∈ Finset.range k, n.gcd (j + 1) = ∑ d ∈ n.divisors, d.totient * (k / d) := by
  have h1 : ∀ j : ℕ, n.gcd (j + 1)
      = ∑ d ∈ n.divisors, if d ∣ j + 1 then d.totient else 0 := by
    intro j
    conv_lhs => rw [← Nat.sum_totient (n.gcd (j + 1))]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, hn.ne'⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3⟩, Nat.gcd_ne_zero_left hn.ne'⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_multiples, mul_comm]

lemma floor_div_tendsto (d : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => ((k / d : ℕ) : ℝ) / k) atTop (𝓝 (1 / (d : ℝ))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hl : Tendsto (fun k : ℕ => 1 / (d : ℝ) - 1 / (k : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    have h := (tendsto_const_nhds (x := 1 / (d : ℝ)) (f := atTop (α := ℕ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : (k : ℝ) < d * (((k / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ k hd
    rw [div_sub_div _ _ hd'.ne' hk'.ne', div_le_div_iff₀ (mul_pos hd' hk') hk']
    nlinarith [mul_pos hk' (sub_pos.mpr h1)]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : (((k / d : ℕ) : ℝ)) * d ≤ k := by
      exact_mod_cast Nat.div_mul_le_self k d
    rw [div_le_div_iff₀ hk' hd']
    linarith

lemma tendsto_avg (i : ℕ) : Tendsto (fun k => averages k i) atTop (𝓝 (gcdMean i)) := by
  have h : ∀ k : ℕ, averages k i
      = ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) * (((k / d : ℕ) : ℝ) / k) := by
    intro k
    unfold averages
    have h0 := gcd_sum (i + 1) k (Nat.succ_pos i)
    have h2 : (∑ j ∈ Finset.range k, ((i + 1).gcd (j + 1) : ℝ))
        = ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) * ((k / d : ℕ) : ℝ) := by
      exact_mod_cast h0
    rw [h2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [show (fun k => averages k i) = fun k : ℕ =>
    ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) * (((k / d : ℕ) : ℝ) / k) from funext h]
  unfold gcdMean
  apply tendsto_finset_sum
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have h3 := (floor_div_tendsto d hd0).const_mul (d.totient : ℝ)
  have e : (d.totient : ℝ) / d = (d.totient : ℝ) * (1 / (d : ℝ)) := by ring
  rw [e]
  exact h3

lemma tim : TendstoInMeasure law averages atTop gcdMean := by
  have hprob := isProb
  apply tendstoInMeasure_of_tendsto_ae
  · intro k
    exact AEStronglyMeasurable.of_discrete
  · exact Filter.Eventually.of_forall tendsto_avg

lemma gcdMean_nonneg (i : ℕ) : 0 ≤ gcdMean i :=
  Finset.sum_nonneg (fun d _ => by positivity)

lemma gcdMean_le (i : ℕ) : gcdMean i ≤ (i : ℝ) + 1 := by
  unfold gcdMean
  calc ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) / d
      ≤ ∑ d ∈ (i + 1).divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        rw [div_le_one (Nat.cast_pos.mpr hd0)]
        exact_mod_cast Nat.totient_le d
    _ = ((i + 1).divisors.card : ℝ) := by simp
    _ ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.card_divisors_le_self (i + 1)
    _ = (i : ℝ) + 1 := by push_cast; ring

lemma hint1 : Integrable gcdMean law := by
  apply integrable_law gcdMean 1
  intro i
  have h1 := gcdMean_nonneg i
  have h2 := gcdMean_le i
  have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [abs_of_nonneg h1]
  nlinarith

lemma hint2 : Integrable (fun i => (gcdMean i - mean) ^ 2) law := by
  apply integrable_law _ (2 + 2 * mean ^ 2)
  intro i
  have h1 := gcdMean_nonneg i
  have h2 := gcdMean_le i
  have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [abs_of_nonneg (sq_nonneg _)]
  have h4 : gcdMean i ^ 2 ≤ ((i : ℝ) + 1) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have h5 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (gcdMean i + mean), mul_nonneg (sq_nonneg mean) (sub_nonneg.mpr h5)]

end OMA.Aux487279

theorem OMA.solution : type_of% @OMA.S_mo_487279.main := by
  refine ⟨OMA.Aux487279.isProb, OMA.Aux487279.tim, OMA.Aux487279.map_law,
    OMA.Aux487279.hint1, ?_, OMA.Aux487279.hint2, ?_⟩
  · rw [OMA.Aux487279.integral_law _ OMA.Aux487279.hint1]
    rfl
  · exact OMA.Aux487279.integral_law _ OMA.Aux487279.hint2
