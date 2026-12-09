import OMAStatements.S_mo_98736
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187310 by xor2k.

/-!
Proof of the statement of mo-98736 (density of vanishing third differences).

Credit.  The equidistribution part (everything in the namespace OMA.Weyl98736: the Weyl
criterion argument with trigonometric polynomial approximation, the tent function sandwich and
the counting lemmas) is adapted from the merged proof file
proofs/Bugeaud61.problem_10_61.variants.almost_every.lean, whose author is Masterlincs;
only the part from the definition of Torus to the lemma tendsto_cnt was copied, with its
dependence on FormalConjectures removed.  The rest (the bridge to the sequence n * sqrt 3 and
the whole combinatorial argument about the third difference) was written by a Claude Opus worker
of this account.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace OMA.Weyl98736

noncomputable section

open Classical

/-! # Weyl's criterion -/

/-- The circle `ℝ / ℤ`. -/
abbrev Torus := AddCircle (1 : ℝ)

/-- The `N`-th average of a continuous function on the circle along a sequence `s`. -/
def favg (s : ℕ → ℝ) (k : ℤ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, fourier k ((s n : ℝ) : Torus)

/-- The `N`-th average of an arbitrary function on the circle along a sequence `s`. -/
def avgC (s : ℕ → ℝ) (P : Torus → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, P ((s n : ℝ) : Torus)

/-- The `N`-th average of a real function on the circle along a sequence `s`. -/
def avgR (s : ℕ → ℝ) (P : Torus → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, P ((s n : ℝ) : Torus)

/-- The Weyl hypothesis: every nonzero exponential sum tends to zero. -/
def WeylHyp (s : ℕ → ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → Tendsto (fun N : ℕ => favg s k N) atTop (𝓝 0)

/-! ## Integrals of the Fourier characters -/

lemma volume_univ_torus : (volume : Measure Torus).real Set.univ = 1 := by
  rw [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal (by norm_num)]

lemma integral_fourier_zero : (∫ x : Torus, fourier (0 : ℤ) x) = 1 := by
  simp only [fourier_zero]
  rw [integral_const, volume_univ_torus, one_smul]

lemma integral_fourier_ne (k : ℤ) (hk : k ≠ 0) : (∫ x : Torus, fourier k x) = 0 := by
  have hbridge := AddCircle.intervalIntegral_preimage (T := 1) (E := ℂ) 0
    (fun x : Torus => fourier k x)
  rw [← hbridge]
  simp only [zero_add]
  have hcongr : (∫ a in (0 : ℝ)..1, fourier k (a : Torus))
      = ∫ a in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * a) := by
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [fourier_coe_apply]
    push_cast
    ring_nf
  rw [hcongr]
  have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero)
      (by exact_mod_cast hk)
    exact_mod_cast Real.pi_ne_zero
  rw [integral_exp_mul_complex hc]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1:ℝ) : ℂ)) = 1 := by
    refine Complex.exp_eq_one_iff.mpr ⟨k, ?_⟩
    push_cast
    ring
  have h0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((0:ℝ) : ℂ)) = 1 := by simp
  rw [hexp, h0, sub_self, zero_div]

/-! ## The average of a single character -/

lemma tendsto_favg (s : ℕ → ℝ) (H : WeylHyp s) (k : ℤ) :
    Tendsto (fun N : ℕ => favg s k N) atTop (𝓝 (∫ x : Torus, fourier k x)) := by
  by_cases hk : k = 0
  · subst hk
    rw [integral_fourier_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hsum : (∑ n ∈ Finset.range N, fourier (0 : ℤ) ((s n : ℝ) : Torus)) = (N : ℂ) := by
      simp
    have hN0 : (N : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : N ≠ 0)
    simp only [favg, hsum]
    field_simp
  · rw [integral_fourier_ne k hk]
    exact H k hk

/-! ## Trigonometric polynomials -/

/-- Trig polynomials: the span of the Fourier characters in `C(𝕋, ℂ)`. -/
abbrev trigSpan : Submodule ℂ C(Torus, ℂ) :=
  Submodule.span ℂ (Set.range (fourier : ℤ → C(Torus, ℂ)))

lemma integrable_of_continuous (P : C(Torus, ℂ)) : Integrable (P : Torus → ℂ) :=
  MeasureTheory.Integrable.of_bound P.continuous.aestronglyMeasurable ‖P‖
    (Filter.Eventually.of_forall fun x => P.norm_coe_le_norm x)

lemma span_avg (s : ℕ → ℝ) (H : WeylHyp s) :
    ∀ P ∈ trigSpan,
      Tendsto (fun N : ℕ => avgC s (P : Torus → ℂ) N) atTop
        (𝓝 (∫ x : Torus, (P : Torus → ℂ) x)) := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    exact tendsto_favg s H k
  | zero =>
    simp [avgC]
  | add P Q _ _ ihP ihQ =>
    convert ihP.add ihQ using 1
    · ext N
      simp only [avgC, ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
    · congr 1
      exact integral_add (integrable_of_continuous P) (integrable_of_continuous Q)
  | smul c P _ ih =>
    convert ih.const_mul c using 1
    · ext N
      simp only [avgC, ContinuousMap.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    · congr 1
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using integral_const_mul c _

/-! ## Approximation by trigonometric polynomials -/

lemma exists_trig_approx (F : C(Torus, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ trigSpan, ∀ x : Torus, ‖F x - P x‖ ≤ ε := by
  have htop : ((trigSpan.topologicalClosure : Submodule ℂ C(Torus, ℂ)) : Set C(Torus, ℂ)) = ⊤ := by
    rw [span_fourier_closure_eq_top (T := 1)]
    rfl
  have hmem : (F : C(Torus, ℂ)) ∈ (trigSpan.topologicalClosure : Set C(Torus, ℂ)) := by
    rw [htop]
    exact Set.mem_univ F
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨P, hPspan, hFP⟩ := hmem ε hε
  refine ⟨P, hPspan, fun x => ?_⟩
  have hdist : dist (F x) (P x) ≤ dist F P := ContinuousMap.dist_apply_le_dist x
  have h2 : dist F P = ‖F - P‖ := dist_eq_norm F P
  have h3 : ‖F - P‖ ≤ ε := by
    rw [dist_eq_norm] at hFP
    exact le_of_lt hFP
  calc ‖F x - P x‖ = dist (F x) (P x) := (dist_eq_norm _ _).symm
    _ ≤ dist F P := hdist
    _ = ‖F - P‖ := h2
    _ ≤ ε := h3

/-! ## The continuous case -/

lemma avgC_sub_le (s : ℕ → ℝ) (F P : C(Torus, ℂ)) {ε : ℝ}
    (hFP : ∀ x : Torus, ‖F x - P x‖ ≤ ε) {N : ℕ} (hN : 1 ≤ N) :
    ‖avgC s (F : Torus → ℂ) N - avgC s (P : Torus → ℂ) N‖ ≤ ε := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [avgC]
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ n ∈ Finset.range N,
      (F ((s n : ℝ) : Torus) - P ((s n : ℝ) : Torus))‖ ≤ (N:ℝ) * ε := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖F ((s n : ℝ) : Torus) - P ((s n : ℝ) : Torus)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range N, ε := Finset.sum_le_sum fun n _ => hFP _
      _ = (N:ℝ) * ε := by simp
  calc
    (N:ℝ)⁻¹ * ‖∑ n ∈ Finset.range N,
        (F ((s n : ℝ) : Torus) - P ((s n : ℝ) : Torus))‖ ≤ (N:ℝ)⁻¹ * ((N:ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε := by field_simp

lemma integral_sub_le (F P : C(Torus, ℂ)) {ε : ℝ}
    (hFP : ∀ x : Torus, ‖F x - P x‖ ≤ ε) :
    ‖(∫ x : Torus, (F : Torus → ℂ) x) - ∫ x : Torus, (P : Torus → ℂ) x‖ ≤ ε := by
  have h1 := integrable_of_continuous F
  have h2 := integrable_of_continuous P
  have heq : (∫ x : Torus, (F : Torus → ℂ) x) - ∫ x : Torus, (P : Torus → ℂ) x
      = ∫ x : Torus, (F x - P x) := (integral_sub h1 h2).symm
  rw [heq]
  have h3 : ‖∫ x : Torus, (F x - P x)‖ ≤ ε * (volume : Measure Torus).real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hFP)
  rwa [volume_univ_torus, mul_one] at h3

lemma continuous_avg_tendsto (s : ℕ → ℝ) (H : WeylHyp s) (F : C(Torus, ℂ)) :
    Tendsto (fun N : ℕ => avgC s (F : Torus → ℂ) N) atTop
      (𝓝 (∫ x : Torus, (F : Torus → ℂ) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hPspan, hFP⟩ := exists_trig_approx F (show 0 < ε/3 by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (span_avg s H P hPspan) (ε/3) (by linarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN₁ : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN₀' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hA : dist (avgC s (F : Torus → ℂ) N) (avgC s (P : Torus → ℂ) N) ≤ ε/3 := by
    rw [dist_eq_norm]
    exact avgC_sub_le s F P hFP hN₁
  have hB : dist (avgC s (P : Torus → ℂ) N) (∫ x : Torus, (P : Torus → ℂ) x) < ε/3 :=
    hN₀ N hN₀'
  have hC : dist (∫ x : Torus, (P : Torus → ℂ) x) (∫ x : Torus, (F : Torus → ℂ) x)
      ≤ ε/3 := by
    rw [dist_eq_norm, norm_sub_rev]
    exact integral_sub_le F P hFP
  calc
    dist (avgC s (F : Torus → ℂ) N) (∫ x : Torus, (F : Torus → ℂ) x)
        ≤ dist (avgC s (F : Torus → ℂ) N) (avgC s (P : Torus → ℂ) N)
          + dist (avgC s (P : Torus → ℂ) N) (∫ x : Torus, (F : Torus → ℂ) x) :=
          dist_triangle _ _ _
    _ ≤ ε/3 + (dist (avgC s (P : Torus → ℂ) N) (∫ x : Torus, (P : Torus → ℂ) x)
          + dist (∫ x : Torus, (P : Torus → ℂ) x) (∫ x : Torus, (F : Torus → ℂ) x)) :=
        add_le_add hA (dist_triangle _ _ _)
    _ < ε := by linarith

/-! ## The real case -/

lemma continuous_avgR_tendsto (s : ℕ → ℝ) (H : WeylHyp s) (G : C(Torus, ℝ)) :
    Tendsto (fun N : ℕ => avgR s (G : Torus → ℝ) N) atTop
      (𝓝 (∫ x : Torus, (G : Torus → ℝ) x)) := by
  let Gc : C(Torus, ℂ) :=
    ⟨fun x => (G x : ℂ), Complex.continuous_ofReal.comp G.continuous⟩
  convert (Complex.continuous_re.tendsto _).comp (continuous_avg_tendsto s H Gc) using 1
  · ext N
    simp [avgC, avgR, Gc]
  · have heq : (∫ x : Torus, (Gc : Torus → ℂ) x)
        = ((∫ x : Torus, (G : Torus → ℝ) x : ℝ) : ℂ) := by
      exact integral_ofReal
    rw [heq, Complex.ofReal_re]

/-! ## Periodic functions on the line -/

lemma liftIco_val {g : ℝ → ℝ} (x : ℝ) :
    AddCircle.liftIco 1 0 g ((x : ℝ) : Torus) = g (Int.fract x) := by
  rw [← AddCircle.coe_fract x]
  exact AddCircle.liftIco_coe_apply ⟨Int.fract_nonneg x, by simpa using Int.fract_lt_one x⟩

lemma liftIco_integral {g : ℝ → ℝ} (hg : g 0 = g 1) (hgcont : Continuous g) :
    (∫ x : Torus, AddCircle.liftIco 1 0 g x) = ∫ t in (0:ℝ)..1, g t := by
  have hb := AddCircle.intervalIntegral_preimage (T := 1) (E := ℝ) 0
    (fun x : Torus => AddCircle.liftIco 1 0 g x)
  rw [← hb]
  simp only [zero_add]
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [Set.uIcc_of_le zero_le_one] at ha
  rcases lt_or_eq_of_le ha.2 with hlt | heq
  · exact AddCircle.liftIco_coe_apply ⟨ha.1, by simpa using hlt⟩
  · subst heq
    have hone : ((1:ℝ) : Torus) = 0 := by
      rw [← AddCircle.coe_fract (1:ℝ)]
      norm_num
    rw [hone]
    change AddCircle.liftIco 1 0 g ((0:ℝ) : Torus) = g 1
    rw [AddCircle.liftIco_coe_apply ⟨le_refl 0, by simpa using zero_lt_one⟩]
    exact hg

/-! ## Averaging profiles on the fundamental domain -/

/-- Averaging along `s` a profile `g` evaluated at the fractional parts. -/
lemma tendsto_avg_fract (s : ℕ → ℝ) (H : WeylHyp s) {g : ℝ → ℝ}
    (hgcont : Continuous g) (h0 : g 0 = g 1) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (Int.fract (s n))) atTop
      (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
  set G : C(Torus, ℝ) := ⟨AddCircle.liftIco 1 0 g,
    AddCircle.liftIco_zero_continuous h0 hgcont.continuousOn⟩ with hG
  have hGval : ∀ x : ℝ, (G : Torus → ℝ) ((x : ℝ) : Torus) = g (Int.fract x) :=
    fun x => liftIco_val x
  have hint : (∫ x : Torus, (G : Torus → ℝ) x) = ∫ t in (0:ℝ)..1, g t :=
    liftIco_integral h0 hgcont
  have hmain : Tendsto (fun N : ℕ => avgR s (G : Torus → ℝ) N) atTop (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
    have h := continuous_avgR_tendsto s H G
    rwa [hint] at h
  refine hmain.congr' ?_
  filter_upwards with N
  simp only [avgR, hGval]

/-! ## Tent profiles -/

/-- The inner tent profile: `1` on `[a + δ, b - δ]`, sloping linearly to `0` at `a` and `b`. -/
def tentLo (a b δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

lemma continuous_tentLo (a b δ : ℝ) : Continuous (tentLo a b δ) := by
  unfold tentLo
  fun_prop

lemma tentLo_nonneg (a b δ t : ℝ) : 0 ≤ tentLo a b δ t := le_max_left _ _

lemma tentLo_le_one (a b δ t : ℝ) : tentLo a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma tentLo_one (a b δ t : ℝ) (hδ : 0 < δ) (h1 : a + δ ≤ t) (h2 : t ≤ b - δ) :
    tentLo a b δ t = 1 := by
  have hx : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hy : 1 ≤ (b - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  simp only [tentLo]
  rw [min_eq_left (le_min hx hy)]
  simp

lemma tentLo_zero_of_lt (a b δ t : ℝ) (hδ : 0 < δ) (h : t < a) : tentLo a b δ t = 0 := by
  have hx : (t - a) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
  simp only [tentLo]
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hx.le))

lemma tentLo_zero_of_gt (a b δ t : ℝ) (hδ : 0 < δ) (h : b < t) : tentLo a b δ t = 0 := by
  have hy : (b - t) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
  simp only [tentLo]
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hy.le))

lemma tentLo_le_indicator (a b δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    tentLo a b δ t ≤ (Set.Icc a b).indicator (fun _ => (1:ℝ)) t := by
  rw [Set.indicator_apply]
  by_cases h : t ∈ Set.Icc a b
  · rw [if_pos h]
    exact tentLo_le_one a b δ t
  · rw [if_neg h]
    have hle : tentLo a b δ t ≤ 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · exact (tentLo_zero_of_lt a b δ t hδ h).le
      · exact (tentLo_zero_of_gt a b δ t hδ h).le
    exact hle

lemma tentLo_zero_zero {a b δ : ℝ} (hδ : 0 < δ) (hδa : δ < a) (hδb : δ < 1 - b) :
    tentLo a b δ 0 = tentLo a b δ 1 := by
  rw [tentLo_zero_of_lt a b δ 0 hδ (by linarith), tentLo_zero_of_gt a b δ 1 hδ (by linarith)]

lemma integral_tentLo_ge {a b δ : ℝ} (hδ : 0 < δ) (hδa : δ < a) (hδb : δ < 1 - b)
    (hab : a + δ ≤ b - δ) :
    b - a - 2 * δ ≤ ∫ t in (0:ℝ)..1, tentLo a b δ t := by
  have hcont : Continuous (tentLo a b δ) := continuous_tentLo a b δ
  have hint : ∀ x y : ℝ, IntervalIntegrable (tentLo a b δ) volume x y :=
    fun x y => hcont.intervalIntegrable x y
  have hnn : ∀ t, 0 ≤ tentLo a b δ t := tentLo_nonneg a b δ
  have hA : 0 ≤ ∫ t in (0:ℝ)..(a+δ), tentLo a b δ t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hnn t)
  have hC : 0 ≤ ∫ t in (b-δ)..1, tentLo a b δ t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hnn t)
  have hB : ∫ t in (a+δ)..(b-δ), tentLo a b δ t = (b - δ) - (a + δ) := by
    have hcongr : ∫ t in (a+δ)..(b-δ), tentLo a b δ t = ∫ t in (a+δ)..(b-δ), (1:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      exact tentLo_one a b δ t hδ ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a+δ)) (hint (a+δ) 1)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hint (a+δ) (b-δ)) (hint (b-δ) 1)
  linarith

/-! ## Counting functions and their limits -/

/-- Number of `n < N` with `u n ∈ A`, regarded as a real number. -/
def cnt (u : ℕ → ℝ) (A : Set ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun n => u n ∈ A)).card : ℝ)

def oneInd (A : Set ℝ) (t : ℝ) : ℝ := A.indicator (fun _ => (1:ℝ)) t

/-- The counting function written as a sum of indicator functions. -/
lemma cnt_eq_sum (u : ℕ → ℝ) (A : Set ℝ) (N : ℕ) :
    cnt u A N = ∑ n ∈ Finset.range N, oneInd A (u n) := by
  rw [cnt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [oneInd, Set.indicator_apply]
  by_cases h : u n ∈ A <;> simp [h]

/-- Hypothesis that averages of continuous periodic profiles along `u` converge to integrals. -/
def AvgHyp (u : ℕ → ℝ) : Prop :=
  ∀ (g : ℝ → ℝ), Continuous g → g 0 = g 1 →
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (u n)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, g t))

lemma avgHyp_fract (s : ℕ → ℝ) (H : WeylHyp s) : AvgHyp (fun n => Int.fract (s n)) :=
  fun g hc h0 => tendsto_avg_fract s H hc h0

lemma indicator_subset {c d δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    oneInd (Set.Icc (c + δ) (d - δ)) t ≤ oneInd (Set.Icc c d) t := by
  unfold oneInd
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h : t ∈ Set.Icc (c + δ) (d - δ)
  · rw [if_pos h, if_pos ⟨by linarith [h.1], by linarith [h.2]⟩]
  · rw [if_neg h]
    split_ifs <;> simp

lemma indicator_disjoint_le {c d δ : ℝ} (hδ : 0 < δ) (hcd : c ≤ d) (t : ℝ) :
    oneInd (Set.Icc c d) t + oneInd (Set.Icc δ (c - δ)) t
      + oneInd (Set.Icc (d + δ) (1 - δ)) t ≤ 1 := by
  unfold oneInd
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num at * <;> linarith

/-- Comparison of a sum of profile values with the counting function. -/
lemma sum_le_cnt {u : ℕ → ℝ} {A : Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t, g t ≤ oneInd A t) (N : ℕ) :
    ∑ n ∈ Finset.range N, g (u n) ≤ cnt u A N := by
  rw [cnt_eq_sum]
  exact Finset.sum_le_sum fun n _ => h _

lemma cnt_subset {u : ℕ → ℝ} {A B : Set ℝ}
    (h : ∀ t, oneInd A t ≤ oneInd B t) (N : ℕ) :
    cnt u A N ≤ cnt u B N := by
  rw [cnt_eq_sum, cnt_eq_sum]
  exact Finset.sum_le_sum fun n _ => h _

lemma cnt_add_le {u : ℕ → ℝ} {A B C : Set ℝ}
    (h : ∀ t, oneInd A t + oneInd B t + oneInd C t ≤ 1) (N : ℕ) :
    cnt u A N + cnt u B N + cnt u C N ≤ (N : ℝ) := by
  rw [cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _n ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum fun n _ => h _
    _ = _ := by simp

lemma cnt_nonneg (u : ℕ → ℝ) (A : Set ℝ) (N : ℕ) : 0 ≤ cnt u A N := by
  rw [cnt_eq_sum]
  exact Finset.sum_nonneg fun n _ =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) (u n))

/-- One-sided lower bound for the counting function, valid for any interior interval. -/
lemma cnt_lower_eventually (u : ℕ → ℝ) (Hu : AvgHyp u) {a b δ η : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ) (hδa : δ < a) (hδb : δ < 1 - b) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (b - a) - 2 * δ - η ≤ cnt u (Set.Icc a b) N / (N : ℝ) := by
  by_cases hcase : a + δ ≤ b - δ
  · have hlo := Hu (tentLo a b δ) (continuous_tentLo a b δ) (tentLo_zero_zero hδ hδa hδb)
    have hIntLo := integral_tentLo_ge hδ hδa hδb hcase
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hlo η hη)] with N hN
    rw [Real.dist_eq] at hN
    have hcmp : ((N : ℝ))⁻¹ * (∑ n ∈ Finset.range N, tentLo a b δ (u n))
        ≤ cnt u (Set.Icc a b) N / (N : ℝ) := by
      have hle := sum_le_cnt (u := u) (fun t => tentLo_le_indicator a b δ hδ t) N
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    linarith [(abs_lt.mp hN).1]
  · filter_upwards with N
    have h1 : (0:ℝ) ≤ cnt u (Set.Icc a b) N / (N : ℝ) :=
      div_nonneg (cnt_nonneg u (Set.Icc a b) N) (by positivity)
    linarith

/-- One-sided upper bound for the counting function, valid for any interval inside `[0, 1]`. -/
lemma cnt_upper_eventually (u : ℕ → ℝ) (Hu : AvgHyp u) {a b δ η : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, cnt u (Set.Icc a b) N / (N : ℝ) ≤ (b - a + 4 * δ) + η := by
  set δs : ℝ := min (δ/2) (η/16) with hδsdef
  have hδs : 0 < δs := lt_min (by linarith) (by linarith)
  have hδsδ : δs < δ := by
    have h1 : δs ≤ δ/2 := min_le_left _ _
    linarith
  have hδsη : 8 * δs ≤ η/2 := by
    have h1 : δs ≤ η/16 := min_le_right _ _
    linarith
  have hB_ev : ∀ᶠ N : ℕ in atTop, (a - 2 * δ) - η/2 ≤ cnt u (Set.Icc δ (a - δ)) N / (N : ℝ) := by
    by_cases hcase : δ ≤ a - δ
    · filter_upwards [cnt_lower_eventually u Hu (a := δ) (b := a - δ) (δ := δs)
        (η := η/4) hcase hδs (by linarith) (by linarith) (by linarith)] with N hN
      linarith [hδsη]
    · have hempty : Set.Icc δ (a - δ) = ∅ := Set.Icc_eq_empty hcase
      filter_upwards with N
      have hzero : cnt u (Set.Icc δ (a - δ)) N = 0 := by
        rw [cnt_eq_sum]
        simp [oneInd, hempty]
      rw [hzero, zero_div]
      linarith
  have hC_ev : ∀ᶠ N : ℕ in atTop,
      (1 - b - 2 * δ) - η/2 ≤ cnt u (Set.Icc (b + δ) (1 - δ)) N / (N : ℝ) := by
    by_cases hcase : (b + δ) ≤ (1 - δ)
    · filter_upwards [cnt_lower_eventually u Hu (a := b + δ) (b := 1 - δ) (δ := δs)
        (η := η/4) hcase hδs (by linarith) (by linarith) (by linarith)] with N hN
      linarith [hδsη]
    · have hempty : Set.Icc (b + δ) (1 - δ) = ∅ := Set.Icc_eq_empty hcase
      filter_upwards with N
      have hzero : cnt u (Set.Icc (b + δ) (1 - δ)) N = 0 := by
        rw [cnt_eq_sum]
        simp [oneInd, hempty]
      rw [hzero, zero_div]
      linarith
  filter_upwards [hB_ev, hC_ev, eventually_ge_atTop (1 : ℕ)] with N hB hC hN
  have hsplit := cnt_add_le (u := u) (A := Set.Icc a b) (B := Set.Icc δ (a - δ))
    (C := Set.Icc (b + δ) (1 - δ)) (fun t => indicator_disjoint_le hδ hab t) N
  have hNpos : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiv : cnt u (Set.Icc a b) N / (N : ℝ) + (cnt u (Set.Icc δ (a - δ)) N / (N : ℝ)
      + cnt u (Set.Icc (b + δ) (1 - δ)) N / (N : ℝ)) ≤ 1 := by
    rw [← add_div, ← add_div, div_le_one hNpos]
    linarith
  linarith

/-- The counting limit for an arbitrary closed interval inside `[0, 1]`. -/
lemma tendsto_cnt (u : ℕ → ℝ) (Hu : AvgHyp u) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1) :
    Tendsto (fun N : ℕ => cnt u (Set.Icc c d) N / (N : ℝ)) atTop (𝓝 (d - c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη4 : (0:ℝ) < ε/4 := by linarith
  set δ : ℝ := min (ε/16) (1/2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδe : 4 * δ ≤ ε/4 := by
    have h1 : δ ≤ ε/16 := min_le_left _ _
    linarith
  have hlow : ∀ᶠ N : ℕ in atTop, (d - c) - ε/2 ≤ cnt u (Set.Icc c d) N / (N:ℝ) := by
    by_cases hcase : c + δ ≤ d - δ
    · have hδ2 : 0 < δ / 2 := by positivity
      have hδc : δ / 2 < c + δ := by linarith
      have hδd : δ / 2 < 1 - (d - δ) := by linarith
      have hinner := cnt_lower_eventually u Hu (a := c + δ) (b := d - δ) (δ := δ/2)
        (η := ε/4) hcase hδ2 hδc hδd hη4
      filter_upwards [hinner] with N hN
      have hmono : cnt u (Set.Icc (c + δ) (d - δ)) N ≤ cnt u (Set.Icc c d) N :=
        cnt_subset (fun t => indicator_subset hδ t) N
      have h2 : cnt u (Set.Icc (c + δ) (d - δ)) N / (N:ℝ) ≤ cnt u (Set.Icc c d) N / (N:ℝ) := by
        rw [div_eq_inv_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      linarith
    · filter_upwards with N
      have h1 : (0:ℝ) ≤ cnt u (Set.Icc c d) N / (N:ℝ) :=
        div_nonneg (cnt_nonneg u _ N) (by positivity)
      linarith
  have hup : ∀ᶠ N : ℕ in atTop, cnt u (Set.Icc c d) N / (N:ℝ) ≤ (d - c) + ε/2 := by
    have h := cnt_upper_eventually u Hu hc hcd hd hδ hη4
    filter_upwards [h] with N hN
    linarith
  refine eventually_atTop.mp ?_
  filter_upwards [hlow, hup] with N h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end OMA.Weyl98736

namespace OMA.P_mo_98736

open Filter
open scoped Topology

noncomputable section

/-- fractional part of n sqrt 3 -/
def xf (n : ℕ) : ℝ := Int.fract ((n : ℝ) * Real.sqrt 3)

/-- count of n in [1, N] with fract (n sqrt 3) below c -/
def cnt (c : ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => xf n < c)).card

lemma sqrt3_mul_ne_int (k : ℤ) (hk : k ≠ 0) (m : ℤ) : (k : ℝ) * Real.sqrt 3 ≠ m := by
  intro h
  have hirr : Irrational (Real.sqrt 3) := by
    have := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
    simpa using this
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have : Real.sqrt 3 = (m : ℝ) / k := by
    field_simp
    linarith
  apply hirr
  refine ⟨(m : ℚ) / k, ?_⟩
  rw [this]
  push_cast
  rfl

lemma weylHyp_sqrt3 :
    OMA.Weyl98736.WeylHyp (fun n : ℕ => ((n : ℝ) + 1) * Real.sqrt 3) := by
  intro k hk
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * k * Real.sqrt 3) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz, Complex.norm_exp]
    simp
  have hzne : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    apply sqrt3_mul_ne_int k hk m
    have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (Real.sqrt 3 : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
      rw [← mul_assoc, mul_comm _ (m : ℂ)] at *
      linear_combination hm
    have h3 := mul_left_cancel₀ hI h2
    exact_mod_cast h3
  have hsub : ‖z - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact sub_ne_zero.2 hzne
  have hterm : ∀ n : ℕ, fourier k ((((n : ℝ) + 1) * Real.sqrt 3 : ℝ) : OMA.Weyl98736.Torus) =
      z ^ (n + 1) := by
    intro n
    rw [fourier_coe_apply, hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hfav : ∀ N : ℕ, OMA.Weyl98736.favg (fun n : ℕ => ((n : ℝ) + 1) * Real.sqrt 3) k N =
      (N : ℂ)⁻¹ * (z * ((z ^ N - 1) / (z - 1))) := by
    intro N
    unfold OMA.Weyl98736.favg
    congr 1
    simp only [hterm]
    have : ∑ n ∈ Finset.range N, z ^ (n + 1) = z * ∑ n ∈ Finset.range N, z ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    rw [this, geom_sum_eq hzne]
  have hbound : ∀ N : ℕ, ‖OMA.Weyl98736.favg (fun n : ℕ => ((n : ℝ) + 1) * Real.sqrt 3) k N‖ ≤
      (2 / ‖z - 1‖) * (1 / (N : ℝ)) := by
    intro N
    rw [hfav, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, hz1, one_mul, norm_div]
    have h1 : ‖z ^ N - 1‖ ≤ 2 := by
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz1]; simp; norm_num
    have hpos : 0 < ‖z - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsub)
    calc (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
      _ = (2 / ‖z - 1‖) * (1 / (N : ℝ)) := by ring
  refine squeeze_zero_norm hbound ?_
  have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_mul (2 / ‖z - 1‖)
  simpa using this

lemma xf_inj {a b : ℕ} (h : xf a = xf b) : a = b := by
  by_contra hne
  unfold xf at h
  have h1 : ((a : ℝ) * Real.sqrt 3 - (b : ℝ) * Real.sqrt 3) =
      ((⌊(a : ℝ) * Real.sqrt 3⌋ - ⌊(b : ℝ) * Real.sqrt 3⌋ : ℤ) : ℝ) := by
    have e1 := Int.self_sub_floor ((a : ℝ) * Real.sqrt 3)
    have e2 := Int.self_sub_floor ((b : ℝ) * Real.sqrt 3)
    push_cast
    linarith
  have hk : ((a : ℤ) - b) ≠ 0 := by
    intro h0; apply hne; omega
  apply sqrt3_mul_ne_int ((a : ℤ) - b) hk (⌊(a : ℝ) * Real.sqrt 3⌋ - ⌊(b : ℝ) * Real.sqrt 3⌋)
  rw [← h1]; push_cast; ring

lemma cnt_eq (c : ℝ) (N : ℕ) :
    OMA.Weyl98736.cnt (fun n : ℕ => Int.fract (((n : ℝ) + 1) * Real.sqrt 3)) (Set.Icc 0 c) N =
      (((Finset.Icc 1 N).filter (fun n => xf n ≤ c)).card : ℝ) := by
  classical
  unfold OMA.Weyl98736.cnt
  congr 1
  refine Finset.card_bij (fun n _ => n + 1) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_Icc] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : xf (n + 1) = Int.fract (((n : ℝ) + 1) * Real.sqrt 3) := by
      unfold xf; push_cast; rfl
    rw [this]; exact hn.2.2
  · intro a _ b _ h; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨m - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Icc]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      have : 1 ≤ m := hm.1.1
      rw [Nat.cast_sub this]; simp
    refine ⟨by omega, Int.fract_nonneg _, ?_⟩
    rw [hm1]; exact hm.2

lemma equidist (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => (cnt c N : ℝ) / N) atTop (𝓝 c) := by
  classical
  have hu := OMA.Weyl98736.avgHyp_fract _ weylHyp_sqrt3
  have hT := OMA.Weyl98736.tendsto_cnt _ hu (c := 0) (d := c) le_rfl hc0 hc1
  simp only [sub_zero] at hT
  have hT' : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => xf n ≤ c)).card : ℝ) / N)
      atTop (𝓝 c) := by
    refine hT.congr (fun N => ?_)
    rw [cnt_eq]
  have hlow : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => xf n ≤ c)).card : ℝ) / N
      - 1 / N) atTop (𝓝 c) := by
    have := hT'.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hT' ?_ ?_
  · filter_upwards with N
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have hsub : (Finset.Icc 1 N).filter (fun n => xf n ≤ c) ⊆
        (Finset.Icc 1 N).filter (fun n => xf n < c) ∪
          (Finset.Icc 1 N).filter (fun n => xf n = c) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      rcases lt_or_eq_of_le hn.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    have h1 : ((Finset.Icc 1 N).filter (fun n => xf n = c)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact xf_inj (ha.2.trans hb.2.symm)
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : (((Finset.Icc 1 N).filter (fun n => xf n ≤ c)).card : ℝ) ≤
        ((Finset.Icc 1 N).filter (fun n => xf n < c)).card + 1 := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h1 _)
    unfold cnt
    linarith
  · filter_upwards with N
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    unfold cnt
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun n _ => le_of_lt))

end

end OMA.P_mo_98736

namespace OMA.P_mo_98736

open OMA.S_mo_98736 Filter Finset Classical
open scoped Topology

noncomputable section

lemma floor_shift (n r k : ℕ) :
    ⌊((n : ℝ) + k * r) * Real.sqrt 3⌋ = ⌊(n : ℝ) * Real.sqrt 3⌋ + k * ⌊(r : ℝ) * Real.sqrt 3⌋ +
      ⌊xf n + k * Int.fract ((r : ℝ) * Real.sqrt 3)⌋ := by
  have e : ((n : ℝ) + k * r) * Real.sqrt 3 = (xf n + k * Int.fract ((r : ℝ) * Real.sqrt 3)) +
      ((⌊(n : ℝ) * Real.sqrt 3⌋ + k * ⌊(r : ℝ) * Real.sqrt 3⌋ : ℤ) : ℝ) := by
    simp only [xf, Int.fract]; push_cast; ring
  rw [e, Int.floor_add_intCast]
  ring

lemma incr (y s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ⌊y + s⌋ = ⌊y⌋ ∨ ⌊y + s⌋ = ⌊y⌋ + 1 := by
  have h1 : ⌊y⌋ ≤ ⌊y + s⌋ := Int.floor_mono (by linarith)
  have h2 : ⌊y + s⌋ < ⌊y⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    have := Int.lt_floor_add_one y
    linarith
  omega

/-- The per-n criterion, valid for n > 3 r. -/
lemma td_iff (r n : ℕ) (hn : 3 * r < n) :
    thirdDifference n r = 0 ↔
      (xf n + 3 * Int.fract ((r : ℝ) * Real.sqrt 3) < 1 ∨
        3 ≤ xf n + 3 * Int.fract ((r : ℝ) * Real.sqrt 3)) := by
  set s := Int.fract ((r : ℝ) * Real.sqrt 3) with hs
  set x := xf n with hx
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have f1 := floor_shift n r 1
  have f2 := floor_shift n r 2
  have f3 := floor_shift n r 3
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at f1 f2 f3
  set G := ⌊(n : ℝ) * Real.sqrt 3⌋
  set A := ⌊(r : ℝ) * Real.sqrt 3⌋
  set E1 := ⌊x + s⌋ with hE1
  set E2 := ⌊x + 2 * s⌋ with hE2
  set E3 := ⌊x + 3 * s⌋ with hE3
  have hTD : thirdDifference n r = Real.sqrt 2 *
      (((n : ℤ) * (-3 * E1 + 3 * E2 - E3) + (r : ℤ) * (-3 * E1 + 6 * E2 - 3 * E3) : ℤ) : ℝ) := by
    unfold thirdDifference OMA.S_mo_98736.sequence
    push_cast
    rw [f1, f2, f3]
    push_cast
    ring
  have hE0 : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hx0, hx1⟩
  have d1 := incr x s hs0 hs1
  have d2 := incr (x + s) s hs0 hs1
  have d3 := incr (x + 2 * s) s hs0 hs1
  rw [hE0] at d1
  rw [show x + s + s = x + 2 * s by ring] at d2
  rw [show x + 2 * s + s = x + 3 * s by ring] at d3
  rw [← hE1] at d1 d2
  rw [← hE2] at d2 d3
  rw [← hE3] at d3
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  rw [hTD, mul_eq_zero, or_iff_right hsq, Int.cast_eq_zero]
  have k0 : x + 3 * s < 1 ↔ E3 = 0 := by
    rw [hE3, Int.floor_eq_zero_iff]; constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
  have k3 : 3 ≤ x + 3 * s ↔ E3 = 3 := by
    rw [hE3]; constructor
    · intro h
      have : (3 : ℤ) ≤ ⌊x + 3 * s⌋ := Int.le_floor.2 (by exact_mod_cast h)
      have : ⌊x + 3 * s⌋ < 4 := Int.floor_lt.2 (by push_cast; linarith)
      omega
    · intro h
      have := Int.floor_le (x + 3 * s)
      rw [h] at this
      exact_mod_cast this
  rw [k0, k3]
  have hn' : (3 : ℤ) * r < n := by exact_mod_cast hn
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> rcases d3 with d3 | d3 <;>
    constructor <;> intro h <;> first | omega | (exfalso; nlinarith) | (rw [d3, d2, d1]; ring)

lemma card_Icc_le (r : ℕ) : ((Finset.Icc 1 (3 * r)).card : ℝ) ≤ 3 * r := by
  rw [Nat.card_Icc]; push_cast; simp

lemma count_close (r : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ n, 3 * r < n → (P n ↔ Q n)) (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - ((Finset.Icc 1 N).filter Q).card| ≤ 3 * r := by
  have sub1 : (Finset.Icc 1 N).filter P ⊆ (Finset.Icc 1 N).filter Q ∪ Finset.Icc 1 (3 * r) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hr : 3 * r < n
    · left; exact ⟨hn.1, (h n hr).1 hn.2⟩
    · right; omega
  have sub2 : (Finset.Icc 1 N).filter Q ⊆ (Finset.Icc 1 N).filter P ∪ Finset.Icc 1 (3 * r) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hr : 3 * r < n
    · left; exact ⟨hn.1, (h n hr).2 hn.2⟩
    · right; omega
  have c1 := (Finset.card_le_card sub1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card sub2).trans (Finset.card_union_le _ _)
  have c3 := card_Icc_le r
  have c1' : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ ((Finset.Icc 1 N).filter Q).card +
      (Finset.Icc 1 (3 * r)).card := by exact_mod_cast c1
  have c2' : (((Finset.Icc 1 N).filter Q).card : ℝ) ≤ ((Finset.Icc 1 N).filter P).card +
      (Finset.Icc 1 (3 * r)).card := by exact_mod_cast c2
  rw [abs_le]; constructor <;> linarith

lemma limP (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
      (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) / N) atTop
      (𝓝 (max 0 (1 - 3 * s) + max 0 (3 * s - 2))) := by
  have hx0 : ∀ n, 0 ≤ xf n := fun n => Int.fract_nonneg _
  have hx1 : ∀ n, xf n < 1 := fun n => Int.fract_lt_one _
  rcases lt_or_ge s (1/3) with h1 | h1
  · have e : ∀ N, ((Finset.Icc 1 N).filter (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)) =
        (Finset.Icc 1 N).filter (fun n => xf n < 1 - 3 * s) := by
      intro N; ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact ⟨h, by linarith⟩
        · have := hx1 n; linarith
      · rintro ⟨h, h'⟩; exact ⟨h, Or.inl (by linarith)⟩
    simp only [e]
    rw [show max 0 (1 - 3 * s) + max 0 (3 * s - 2) = 1 - 3 * s by
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring]
    exact equidist (1 - 3 * s) (by linarith) (by linarith)
  · rcases le_or_gt s (2/3) with h2 | h2
    · have e : ∀ N, ((Finset.Icc 1 N).filter
          (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)) = ∅ := by
        intro N; ext n
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h
        have := hx0 n; have := hx1 n
        rcases h with h | h <;> linarith
      simp only [e, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [show max 0 (1 - 3 * s) + max 0 (3 * s - 2) = 0 by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring]
      exact tendsto_const_nhds
    · have e : ∀ N, (((Finset.Icc 1 N).filter
          (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) =
          N - cnt (3 - 3 * s) N := by
        intro N
        have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
          (fun n => xf n < 3 - 3 * s)
        rw [Nat.card_Icc] at hsplit
        have hf : ((Finset.Icc 1 N).filter (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)) =
            (Finset.Icc 1 N).filter (fun n => ¬ xf n < 3 - 3 * s) := by
          ext n; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h, h' | h'⟩
            · have := hx0 n; exact ⟨h, by linarith⟩
            · exact ⟨h, by linarith⟩
          · rintro ⟨h, h'⟩; exact ⟨h, Or.inr (by linarith)⟩
        rw [hf]
        unfold cnt
        have : ((Finset.Icc 1 N).filter (fun n => ¬ xf n < 3 - 3 * s)).card =
            N - ((Finset.Icc 1 N).filter (fun n => xf n < 3 - 3 * s)).card := by omega
        rw [this, Nat.cast_sub (by omega)]
      simp only [e]
      rw [show max 0 (1 - 3 * s) + max 0 (3 * s - 2) = 1 - (3 - 3 * s) by
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring]
      have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub (equidist (3 - 3 * s) (by linarith) (by linarith))
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp

theorem main_aux : type_of% @OMA.S_mo_98736.main := by
  intro r hr s
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hlim := limP s hs0 hs1
  have hclose : ∀ N : ℕ, |proportion r N - (((Finset.Icc 1 N).filter
      (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) / N| ≤ 3 * r / N := by
    intro N
    unfold proportion
    rw [← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (count_close r (fun n => thirdDifference n r = 0)
        (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s) (fun n hn => td_iff r n hn) N)
      (Nat.cast_nonneg N)
  have hzero : Tendsto (fun N : ℕ => proportion r N - (((Finset.Icc 1 N).filter
      (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat (3 * (r : ℝ)))
    rw [Real.norm_eq_abs]; exact hclose N
  have := hlim.add hzero
  rw [add_zero] at this
  refine this.congr (fun N => ?_)
  ring

end

end OMA.P_mo_98736

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := OMA.P_mo_98736.main_aux
