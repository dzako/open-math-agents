import OMAStatements.S_mo_39098
import Mathlib

/-!
# mo-39098: disproof of both relaxations of the Kolmogorov tightness criterion

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Following the MathOverflow answer to question 39098 (n₀ must not depend on t₁, t₂; and
α = 1 is not enough), with continuous-path counterexamples:

* First question (`QA`): `X_n` is the deterministic tent `f_n(t) = max 0 (1 - |(n+1)t - 1|)`.
  For each fixed `t`, `f_n(t) = 0` for all large `n`, so each moment vanishes eventually,
  but `f_n(0) = 0`, `f_n(1/(n+1)) = 1`, so no compact set of `C(I, ℝ)` contains infinitely
  many of the `f_n`.
* Second question (`QB`): `X_n` is a uniformly random ramp `r_{n,k}(t) = clamp((n+1)t - k)`,
  `k < n+1`. Then `E |X_n(t₂) - X_n(t₁)| ≤ |t₂ - t₁|` for all `n`, `X_n(0) = 0`, but every
  ramp rises by `1` over an interval of length `1/(n+1)`.

Non-tightness uses that a compact set of `C(I, ℝ)` is uniformly equicontinuous (Heine-Cantor
for the evaluation map on `K × I`).
-/

open MeasureTheory unitInterval Set OMA.S_mo_39098
open scoped ENNReal

namespace OMA.P_mo_39098

/-- A compact set of continuous functions is uniformly equicontinuous. -/
lemma equi (K : Set C(I, ℝ)) (hK : IsCompact K) :
    ∃ δ > 0, ∀ g ∈ K, ∀ s t : I, dist s t < δ → dist (g s) (g t) < 1 := by
  have hc : IsCompact (K ×ˢ (Set.univ : Set I)) := hK.prod isCompact_univ
  have hu : UniformContinuousOn (fun p : C(I, ℝ) × I => p.1 p.2) (K ×ˢ (Set.univ : Set I)) :=
    hc.uniformContinuousOn_of_continuous continuous_eval.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu 1 one_pos
  refine ⟨δ, hδ, fun g hg s t hst => ?_⟩
  have hd : dist (g, s) (g, t) < δ := by
    calc dist (g, s) (g, t) = max (dist g g) (dist s t) := Prod.dist_eq
      _ = dist s t := by rw [dist_self, max_eq_right dist_nonneg]
      _ < δ := hst
  exact h (g, s) ⟨hg, Set.mem_univ _⟩ (g, t) ⟨hg, Set.mem_univ _⟩ hd

/-- A sequence of laws that puts mass `1` outside every uniformly equicontinuous set,
for suitable `n`, is not tight. -/
lemma notTight (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)))
    (h : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ K : Set C(I, ℝ),
      (∀ g ∈ K, ∀ s t : I, dist s t < δ → dist (g s) (g t) < 1) → 1 ≤ mu n Kᶜ) :
    ¬ Tight mu := by
  intro hT
  unfold Tight at hT
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
  obtain ⟨K, hK, hle⟩ := hT (1 / 2) (ENNReal.half_pos one_ne_zero)
  obtain ⟨δ, hδ, hK'⟩ := equi K hK
  obtain ⟨n, hn⟩ := h δ hδ
  have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 := (hn K hK').trans (hle (mu n) ⟨n, rfl⟩)
  exact absurd h1 (not_le.mpr (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))

/-- Condition 1 holds as soon as every `X_n(0) = 0` almost surely. -/
lemma tz_of (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)))
    (h : ∀ n, mu n {f | f 0 ≠ 0} = 0) : TightAtZero mu := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  haveI : BorelSpace C(I, ℝ) := ⟨rfl⟩
  unfold TightAtZero
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨{0}, isCompact_singleton, ?_⟩
  intro ν hν
  obtain ⟨n, rfl⟩ := hν
  have hm : Measurable (fun f : C(I, ℝ) => f 0) := (continuous_eval_const (0 : I)).measurable
  dsimp only
  rw [Measure.map_apply hm (measurableSet_singleton (0 : ℝ)).compl]
  exact (h n).le.trans zero_le

lemma dirac_zero_of (g : C(I, ℝ)) (hg : g 0 = 0) :
    @Measure.dirac C(I, ℝ) (borel C(I, ℝ)) g {f | f 0 ≠ 0} = 0 := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  haveI : BorelSpace C(I, ℝ) := ⟨rfl⟩
  have hS : MeasurableSet {f : C(I, ℝ) | f 0 ≠ 0} :=
    (isOpen_ne_fun (continuous_eval_const (0 : I)) continuous_const).measurableSet
  rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem]
  simpa using hg

/-! ### First question: deterministic tents -/

/-- The tent of height `1` supported on `[0, 2/(n+1)]`. -/
noncomputable def tent (n : ℕ) : C(I, ℝ) :=
  ⟨fun t => max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 1|),
    continuous_const.max (continuous_const.sub
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).abs))⟩

lemma tent_apply (n : ℕ) (t : I) :
    tent n t = max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 1|) := rfl

lemma tent_zero (n : ℕ) : tent n 0 = 0 := by
  show max 0 (1 - |((n : ℝ) + 1) * (0 : ℝ) - 1|) = 0
  norm_num

/-- The peak `1/(n+1)` of the `n`-th tent. -/
noncomputable def pt (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 1), unitInterval.div_mem zero_le_one (by positivity)
    (by linarith [show (0 : ℝ) ≤ n by positivity])⟩

lemma tent_pt (n : ℕ) : tent n (pt n) = 1 := by
  have h : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := mul_one_div_cancel (by positivity)
  show max 0 (1 - |((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) - 1|) = 1
  rw [h]
  norm_num

lemma tent_eventually (t : I) : ∃ N : ℕ, ∀ n ≥ N, tent n t = 0 := by
  rcases eq_or_lt_of_le (unitInterval.nonneg t) with h0 | hpos
  · refine ⟨0, fun n _ => ?_⟩
    rw [tent_apply, ← h0]
    norm_num
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 / (t : ℝ))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have e : 2 / (t : ℝ) * t = 2 := div_mul_cancel₀ 2 hpos.ne'
    have h2 : 2 ≤ ((n : ℝ) + 1) * t := by
      nlinarith [mul_le_mul_of_nonneg_right hN hpos.le, mul_le_mul_of_nonneg_right hn' hpos.le]
    rw [tent_apply]
    apply max_eq_left
    rw [abs_of_nonneg (by linarith)]
    linarith

noncomputable def muA : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)) :=
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  fun n => Measure.dirac (tent n)

lemma probA : ∀ n, IsProbabilityMeasure (muA n) := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  intro n
  show IsProbabilityMeasure (Measure.dirac (tent n))
  infer_instance

lemma tzA : TightAtZero muA := tz_of muA (fun n => dirac_zero_of (tent n) (tent_zero n))

lemma momA : ∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound muA 1 2 1 n t1 t2 := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  haveI : BorelSpace C(I, ℝ) := ⟨rfl⟩
  intro t1 t2
  obtain ⟨N1, h1⟩ := tent_eventually t1
  obtain ⟨N2, h2⟩ := tent_eventually t2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  unfold MomentBound
  rw [show muA n = Measure.dirac (tent n) from rfl, lintegral_dirac]
  rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
  simp

lemma farA : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ K : Set C(I, ℝ),
    (∀ g ∈ K, ∀ s t : I, dist s t < δ → dist (g s) (g t) < 1) → 1 ≤ muA n Kᶜ := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun K hK => ?_⟩
  have hnot : tent n ∈ Kᶜ := by
    intro hmem
    have hd : dist (0 : I) (pt n) < δ := by
      show |(0 : ℝ) - 1 / ((n : ℝ) + 1)| < δ
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact hn
    have := hK _ hmem 0 (pt n) hd
    rw [tent_zero, tent_pt] at this
    norm_num [Real.dist_eq] at this
  exact (Measure.dirac_apply_of_mem hnot).ge

/-! ### Second question: uniformly random ramps -/

/-- `clamp y = max 0 (min 1 y)`. -/
noncomputable def clamp (y : ℝ) : ℝ := max 0 (min 1 y)

lemma clamp_cont : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp_mono {x y : ℝ} (h : x ≤ y) : clamp x ≤ clamp y :=
  max_le_max le_rfl (min_le_min le_rfl h)

lemma key (x : ℝ) : max 0 x = clamp x + max 0 (x - 1) := by
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The ramps telescope: `H_m(a) - H_m(b) ≤ max 0 a - max 0 b` for `b ≤ a`,
where `H_m(x) = ∑_{k<m} clamp (x - k)`. -/
lemma Hbound (m : ℕ) : ∀ a b : ℝ, b ≤ a →
    ∑ k ∈ Finset.range m, clamp (a - k) - ∑ k ∈ Finset.range m, clamp (b - k) ≤
      max 0 a - max 0 b := by
  induction m with
  | zero =>
    intro a b h
    simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    linarith [max_le_max (le_refl (0 : ℝ)) h]
  | succ m ih =>
    intro a b h
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have e : ∀ x : ℝ, ∑ k ∈ Finset.range m, clamp (x - ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range m, clamp (x - 1 - k) := by
      intro x
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      push_cast
      ring
    rw [e a, e b]
    have h1 := ih (a - 1) (b - 1) (by linarith)
    have ka := key a
    have kb := key b
    simp only [Nat.cast_zero, sub_zero]
    linarith

lemma sum_abs_le (m : ℕ) {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    ∑ k ∈ Finset.range m, |clamp (a - k) - clamp (b - k)| ≤ a - b := by
  have e : ∑ k ∈ Finset.range m, |clamp (a - k) - clamp (b - k)| =
      ∑ k ∈ Finset.range m, clamp (a - k) - ∑ k ∈ Finset.range m, clamp (b - k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      abs_of_nonneg (sub_nonneg.mpr (clamp_mono (by linarith)))
  have hm := Hbound m a b h
  rw [max_eq_right hb, max_eq_right (hb.trans h)] at hm
  rw [e]
  exact hm

/-- The ramp rising from `0` to `1` on `[k/(n+1), (k+1)/(n+1)]`. -/
noncomputable def ramp (n k : ℕ) : C(I, ℝ) :=
  ⟨fun t => clamp (((n : ℝ) + 1) * (t : ℝ) - k),
    clamp_cont.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩

lemma ramp_apply (n k : ℕ) (t : I) : ramp n k t = clamp (((n : ℝ) + 1) * (t : ℝ) - k) := rfl

lemma ramp_zero (n k : ℕ) : ramp n k 0 = 0 := by
  show max 0 (min 1 (((n : ℝ) + 1) * (0 : ℝ) - k)) = 0
  rw [mul_zero, zero_sub]
  apply max_eq_left
  exact (min_le_right _ _).trans (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- The law of the uniformly random ramp. -/
noncomputable def muB : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)) :=
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  fun n => ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp n k)

lemma h0n (n : ℕ) : ((n : ℝ≥0∞) + 1) ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one le_add_self).ne'

lemma htn (n : ℕ) : ((n : ℝ≥0∞) + 1) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩

lemma muB_const (n : ℕ) (S : Set C(I, ℝ)) (c : ℝ≥0∞)
    (h : ∀ k ∈ Finset.range (n + 1), @Measure.dirac C(I, ℝ) (borel C(I, ℝ)) (ramp n k) S = c) :
    muB n S = c := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  rw [show muB n = ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp n k)
      from rfl, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl h,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, Nat.cast_add,
    Nat.cast_one, ENNReal.inv_mul_cancel (h0n n) (htn n), one_mul]

lemma probB : ∀ n, IsProbabilityMeasure (muB n) := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  intro n
  exact ⟨muB_const n _ 1 (fun k _ => measure_univ)⟩

lemma tzB : TightAtZero muB :=
  tz_of muB (fun n => muB_const n _ 0 (fun k _ => dirac_zero_of (ramp n k) (ramp_zero n k)))

lemma momB (n : ℕ) (t1 t2 : I) : MomentBound muB 1 1 1 n t1 t2 := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  haveI : BorelSpace C(I, ℝ) := ⟨rfl⟩
  unfold MomentBound
  rw [show muB n = ((n : ℝ≥0∞) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp n k)
      from rfl, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, Real.rpow_one, smul_eq_mul, one_mul]
  have hsum : ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal |ramp n k t2 - ramp n k t1| =
      ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), |ramp n k t2 - ramp n k t1|) :=
    (ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)).symm
  rw [hsum]
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hS : ∑ k ∈ Finset.range (n + 1), |ramp n k t2 - ramp n k t1| ≤
      ((n : ℝ) + 1) * |(t2 : ℝ) - t1| := by
    simp only [ramp_apply]
    rcases le_total (t1 : ℝ) t2 with h | h
    · have := sum_abs_le (n + 1) (mul_nonneg hn (unitInterval.nonneg t1))
        (mul_le_mul_of_nonneg_left h hn)
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · have := sum_abs_le (n + 1) (mul_nonneg hn (unitInterval.nonneg t2))
        (mul_le_mul_of_nonneg_left h hn)
      have e : ∑ k ∈ Finset.range (n + 1),
            |clamp (((n : ℝ) + 1) * t2 - k) - clamp (((n : ℝ) + 1) * t1 - k)| =
          ∑ k ∈ Finset.range (n + 1),
            |clamp (((n : ℝ) + 1) * t1 - k) - clamp (((n : ℝ) + 1) * t2 - k)| :=
        Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
      rw [e, abs_sub_comm (t2 : ℝ) t1, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  have hc : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  calc ((n : ℝ≥0∞) + 1)⁻¹ *
        ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), |ramp n k t2 - ramp n k t1|)
      ≤ ((n : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal (((n : ℝ) + 1) * |(t2 : ℝ) - t1|) := by
        gcongr
    _ = ENNReal.ofReal |(t2 : ℝ) - t1| := by
        rw [ENNReal.ofReal_mul hn, hc, ← mul_assoc, ENNReal.inv_mul_cancel (h0n n) (htn n),
          one_mul]

lemma farB : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ K : Set C(I, ℝ),
    (∀ g ∈ K, ∀ s t : I, dist s t < δ → dist (g s) (g t) < 1) → 1 ≤ muB n Kᶜ := by
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun K hK => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnot : ∀ k ∈ Finset.range (n + 1), ramp n k ∈ Kᶜ := by
    intro k hk hmem
    have h2 : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h3 : (k : ℝ) ≤ n := by exact_mod_cast h2
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
    let s : I := ⟨(k : ℝ) / ((n : ℝ) + 1),
      unitInterval.div_mem (by positivity) hpos.le (by linarith)⟩
    let u : I := ⟨((k : ℝ) + 1) / ((n : ℝ) + 1),
      unitInterval.div_mem (by positivity) hpos.le hk'⟩
    have hs : ramp n k s = 0 := by
      show max 0 (min 1 (((n : ℝ) + 1) * ((k : ℝ) / ((n : ℝ) + 1)) - k)) = 0
      rw [mul_div_cancel₀ _ hpos.ne', sub_self, min_eq_right zero_le_one, max_self]
    have hu : ramp n k u = 1 := by
      show max 0 (min 1 (((n : ℝ) + 1) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) - k)) = 1
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel_left, min_self, max_eq_right zero_le_one]
    have hd : dist s u < δ := by
      show |(k : ℝ) / ((n : ℝ) + 1) - ((k : ℝ) + 1) / ((n : ℝ) + 1)| < δ
      have e : (k : ℝ) / ((n : ℝ) + 1) - ((k : ℝ) + 1) / ((n : ℝ) + 1) =
          -(1 / ((n : ℝ) + 1)) := by ring
      rw [e, abs_neg, abs_of_pos (by positivity)]
      exact hn
    have := hK _ hmem s u hd
    rw [hs, hu] at this
    norm_num [Real.dist_eq] at this
  exact (muB_const n Kᶜ 1 (fun k hk => Measure.dirac_apply_of_mem (hnot k hk))).ge

end OMA.P_mo_39098

open OMA.P_mo_39098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39098.main) := by
  rintro (hA | hB)
  · unfold QA at hA
    exact notTight muA farA
      (hA muA probA 1 2 1 (by norm_num) (by norm_num) (by norm_num) tzA momA)
  · unfold QB at hB
    exact notTight muB farB
      (hB muB probB 1 1 (by norm_num) (by norm_num) tzB ⟨0, fun n _ t1 t2 => momB n t1 t2⟩)
