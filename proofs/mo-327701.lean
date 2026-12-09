import OMAStatements.S_mo_327701

/-!
# Disproof of mo-327701 (FDD convergence to 0 does not imply Skorohod convergence)

Let `Ω = Unit`, `P = Measure.dirac ()`, `E = ℝ`, `X ≡ 0`, and let `Xₙ` be a continuous
unit-height tent centered at `1 - 1 / (n + 2)` of half-width `1 / (2 * (n + 2))`.
1. Each `Xₙ` is continuous (hence càdlàg), and for every fixed `t : ℝ≥0`, `Xₙ(t) = 0` for
   all sufficiently large `n` (including at `t = 1`), so all finite-dimensional distributions
   converge to `0`.
2. Let `F y = sup_{t ≥ 0} w(t) * min(|y(t)|, 1)` where `w(t) = max(0, min(1, 4 - t))`.
   `F` is bounded (`0 ≤ F y ≤ 1`), vanishes at `X = 0`, equals `1` at every `Xₙ`, and is
   uniformly continuous with respect to `skorokhodTopology ℝ`. Hence `∫ F(Xₙ) dP = 1 ↛ 0 = ∫ F(X) dP`.
-/

namespace OMA.P_mo_327701

open MeasureTheory Filter Set OMA.S_mo_327701
open scoped Topology ENNReal NNReal

private noncomputable def tent (n : ℕ) (t : ℝ≥0) : ℝ :=
  max 0 (1 - 2 * ((n : ℝ) + 2) * |(t : ℝ) - (1 - 1 / ((n : ℝ) + 2))|)

private lemma continuous_tent (n : ℕ) : Continuous (tent n) := by
  unfold tent
  exact continuous_const.max
    (continuous_const.sub (continuous_const.mul ((NNReal.continuous_coe.sub continuous_const).abs)))

private lemma cadlag_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x) : Cadlag x :=
  ⟨fun _ => hx.continuousWithinAt,
   fun t _ => ⟨x t, hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

private lemma tent_eventually_zero (t : ℝ≥0) : ∀ᶠ n in atTop, tent n t = 0 := by
  by_cases ht1 : (t : ℝ) = 1
  · filter_upwards with n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    unfold tent
    rw [ht1]
    have hsub : |(1 : ℝ) - (1 - 1 / ((n : ℝ) + 2))| = 1 / ((n : ℝ) + 2) := by
      rw [sub_sub_cancel, abs_of_pos (one_div_pos.mpr hn)]
    rw [hsub]
    have hmul : 2 * ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) = 2 := by field_simp
    rw [hmul]
    norm_num
  · let d : ℝ := |(t : ℝ) - 1|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr ht1)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / d)
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn2 : 2 / d < (n : ℝ) + 2 := hN.trans_le (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv : 1 / ((n : ℝ) + 2) < d / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have h2 : 2 < ((n : ℝ) + 2) * d := (div_lt_iff₀ hd).mp hn2
      linarith
    have htri : d - 1 / ((n : ℝ) + 2) ≤ |(t : ℝ) - (1 - 1 / ((n : ℝ) + 2))| := by
      have h1 : d ≤ |(t : ℝ) - (1 - 1 / ((n : ℝ) + 2))| + |(1 - 1 / ((n : ℝ) + 2)) - 1| := by
        simpa [d] using abs_sub_le (t : ℝ) (1 - 1 / ((n : ℝ) + 2)) 1
      have h2 : |(1 - 1 / ((n : ℝ) + 2)) - 1| = 1 / ((n : ℝ) + 2) := by
        rw [show (1 - 1 / ((n : ℝ) + 2)) - 1 = -(1 / ((n : ℝ) + 2)) by ring, abs_neg,
          abs_of_pos (one_div_pos.mpr hn_pos)]
      linarith
    have hbig : 1 < 2 * ((n : ℝ) + 2) * |(t : ℝ) - (1 - 1 / ((n : ℝ) + 2))| := by
      have hlower : d / 2 < |(t : ℝ) - (1 - 1 / ((n : ℝ) + 2))| := by linarith
      have hmul : 2 * ((n : ℝ) + 2) * (d / 2) = ((n : ℝ) + 2) * d := by ring
      have h2 : 2 < ((n : ℝ) + 2) * d := (div_lt_iff₀ hd).mp hn2
      calc
        1 < ((n : ℝ) + 2) * d := by linarith
        _ = 2 * ((n : ℝ) + 2) * (d / 2) := hmul.symm
        _ ≤ 2 * ((n : ℝ) + 2) * |(t : ℝ) - (1 - 1 / ((n : ℝ) + 2))| := by
          gcongr
    unfold tent
    exact max_eq_left (by linarith)

private lemma tent_peak (n : ℕ) :
    ∃ t : ℝ≥0, (t : ℝ) ≤ 3 ∧ tent n t = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have ht_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    linarith
  refine ⟨⟨1 - 1 / ((n : ℝ) + 2), ht_nonneg⟩, ?_, ?_⟩
  · change 1 - 1 / ((n : ℝ) + 2) ≤ 3
    linarith [one_div_nonneg.mpr hn_pos.le]
  · unfold tent
    change max 0 (1 - 2 * ((n : ℝ) + 2) *
      |(1 - 1 / ((n : ℝ) + 2)) - (1 - 1 / ((n : ℝ) + 2))|) = 1
    simp

private noncomputable def cutoff (t : ℝ≥0) : ℝ :=
  max 0 (min 1 (4 - (t : ℝ)))

private lemma cutoff_nonneg (t : ℝ≥0) : 0 ≤ cutoff t := le_max_left _ _

private lemma cutoff_le_one (t : ℝ≥0) : cutoff t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cutoff_eq_one {t : ℝ≥0} (ht : (t : ℝ) ≤ 3) : cutoff t = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoff_eq_zero {t : ℝ≥0} (ht : 4 ≤ (t : ℝ)) : cutoff t = 0 := by
  unfold cutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    rcases le_total a b with hab | hab <;>
    simp only [max_eq_left, max_eq_right, ha, hb,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hab)] <;>
    constructor <;> linarith

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    rcases le_total a b with hab | hab <;>
    simp only [min_eq_left, min_eq_right, ha, hb,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hab)] <;>
    constructor <;> linarith

private lemma cutoff_lipschitz (s t : ℝ≥0) : |cutoff s - cutoff t| ≤ |(s : ℝ) - (t : ℝ)| := by
  unfold cutoff
  calc
    |max 0 (min 1 (4 - (s : ℝ))) - max 0 (min 1 (4 - (t : ℝ)))|
      ≤ |min 1 (4 - (s : ℝ)) - min 1 (4 - (t : ℝ))| := abs_max_sub_max_le _ _ _
    _ ≤ |(4 - (s : ℝ)) - (4 - (t : ℝ))| := abs_min_sub_min_le _ _ _
    _ = |(s : ℝ) - (t : ℝ)| := by
      rw [show (4 - (s : ℝ)) - (4 - (t : ℝ)) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]

private noncomputable def funcVal (y : {x : ℝ≥0 → ℝ // Cadlag x}) (t : ℝ≥0) : ℝ :=
  cutoff t * min |y.1 t| 1

private noncomputable def testF (y : {x : ℝ≥0 → ℝ // Cadlag x}) : ℝ :=
  ⨆ t : ℝ≥0, funcVal y t

private lemma funcVal_nonneg (y : {x : ℝ≥0 → ℝ // Cadlag x}) (t : ℝ≥0) : 0 ≤ funcVal y t :=
  mul_nonneg (cutoff_nonneg t) (le_min (abs_nonneg _) zero_le_one)

private lemma funcVal_le_one (y : {x : ℝ≥0 → ℝ // Cadlag x}) (t : ℝ≥0) : funcVal y t ≤ 1 := by
  calc
    cutoff t * min |y.1 t| 1 ≤ 1 * 1 :=
      mul_le_mul (cutoff_le_one t) (min_le_right _ _) (le_min (abs_nonneg _) zero_le_one) zero_le_one
    _ = 1 := one_mul 1

private lemma bddAbove_funcVal (y : {x : ℝ≥0 → ℝ // Cadlag x}) :
    BddAbove (Set.range (funcVal y)) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact funcVal_le_one y t⟩

private lemma testF_bounded (y : {x : ℝ≥0 → ℝ // Cadlag x}) : |testF y| ≤ 1 := by
  have h0 : 0 ≤ testF y := le_ciSup_of_le (bddAbove_funcVal y) 0 (funcVal_nonneg y 0)
  have h1 : testF y ≤ 1 := ciSup_le (funcVal_le_one y)
  rw [abs_of_nonneg h0]
  exact h1

private lemma testF_zero : testF ⟨fun _ => 0, cadlag_of_continuous continuous_const⟩ = 0 := by
  unfold testF funcVal
  simp

private lemma testF_tent (n : ℕ) :
    testF ⟨tent n, cadlag_of_continuous (continuous_tent n)⟩ = 1 := by
  apply le_antisymm (ciSup_le (funcVal_le_one _))
  obtain ⟨t, ht3, htn⟩ := tent_peak n
  refine le_ciSup_of_le (bddAbove_funcVal _) t ?_
  unfold funcVal
  change 1 ≤ cutoff t * min |tent n t| 1
  rw [cutoff_eq_one ht3, htn, abs_one, min_self, one_mul]

private lemma min_abs_sub_le (a b : ℝ) :
    |min |a| 1 - min |b| 1| ≤ min |a - b| 1 := by
  have h1 : |min |a| 1 - min |b| 1| ≤ |(|a| - |b|)| := by
    rw [min_comm |a| 1, min_comm |b| 1]
    exact abs_min_sub_min_le 1 |a| |b|
  have h2 : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le a b
  have h3 : |min |a| 1 - min |b| 1| ≤ 1 := by
    rw [abs_le]
    have ha0 : 0 ≤ min |a| 1 := le_min (abs_nonneg _) zero_le_one
    have ha1 : min |a| 1 ≤ 1 := min_le_right _ _
    have hb0 : 0 ≤ min |b| 1 := le_min (abs_nonneg _) zero_le_one
    have hb1 : min |b| 1 ≤ 1 := min_le_right _ _
    constructor <;> linarith
  exact le_min (h1.trans h2) h3

private lemma testF_continuous :
    @Continuous {x : ℝ≥0 → ℝ // Cadlag x} ℝ (skorokhodTopology ℝ) _ testF := by
  rw [@continuous_def _ _ (skorokhodTopology ℝ) _]
  intro U hU y hyU
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU (testF y) hyU
  let δ : ℝ := min (1 / 10) (η / 14000)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδη : δ ≤ η / 14000 := min_le_right _ _
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun z hsk => hball ?_⟩
  rw [skDist] at hsk
  simp only [iInf_lt_iff] at hsk
  obtain ⟨l, hl_mono, hl_surj, hl_lt⟩ := hsk
  have hgam : gam l < ENNReal.ofReal δ := (max_lt_iff.mp hl_lt).1
  have hint :
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal) <
        ENNReal.ofReal δ := (max_lt_iff.mp hl_lt).2
  have hl0 : l 0 = 0 := by
    obtain ⟨t0, ht0⟩ := hl_surj 0
    have hle0 : l 0 ≤ l t0 := hl_mono.monotone bot_le
    rw [ht0] at hle0
    exact le_antisymm hle0 bot_le
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)
  have hexp_pos : Real.exp δ ≤ 1 + 2 * δ := by
    have hpos : 0 < 1 - δ := by linarith
    have hinv : Real.exp δ ≤ (1 - δ)⁻¹ := by
      rw [show Real.exp δ = (Real.exp (-δ))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ hpos hexp_neg
    have hdiv : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    exact hinv.trans hdiv
  have hexp8 : Real.exp 8 < 6561 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc
      Real.exp 8 = Real.exp ((8 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 8 := Real.exp_nat_mul 1 8
      _ < 3 ^ 8 := by gcongr
      _ = 6561 := by norm_num
  have hratio : ∀ s : ℝ≥0, 0 < s →
      Real.exp (-δ) < (l s : ℝ) / (s : ℝ) ∧ (l s : ℝ) / (s : ℝ) < Real.exp δ := by
    intro s hs
    have hle1 : ENNReal.ofReal |Real.log (((l s : ℝ) - (l 0 : ℝ)) / ((s : ℝ) - (0 : ℝ)))| ≤ gam l :=
      le_iSup_of_le s (le_iSup_of_le 0 (le_iSup_of_le hs le_rfl))
    have hlt1 : ENNReal.ofReal |Real.log (((l s : ℝ) - (l 0 : ℝ)) / ((s : ℝ) - (0 : ℝ)))| < ENNReal.ofReal δ :=
      hle1.trans_lt hgam
    have hlog : |Real.log ((l s : ℝ) / (s : ℝ))| < δ := by
      rw [hl0, NNReal.coe_zero, sub_zero, sub_zero] at hlt1
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlt1
    have hls_pos : 0 < l s := hl0 ▸ hl_mono hs
    have hq_pos : 0 < (l s : ℝ) / (s : ℝ) := div_pos hls_pos hs
    rw [abs_lt] at hlog
    constructor
    · rw [← Real.exp_log hq_pos]
      exact Real.exp_lt_exp.mpr hlog.1
    · rw [← Real.exp_log hq_pos]
      exact Real.exp_lt_exp.mpr hlog.2
  have hu0 : ∃ u₀ ∈ Ioo (7 : ℝ) 8, dU y.1 z.1 l u₀.toNNReal < ENNReal.ofReal (Real.exp 8 * δ) := by
    by_contra hAll
    push Not at hAll
    have hge : ENNReal.ofReal δ ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal := by
      have hconst : ENNReal.ofReal δ = ∫⁻ _ in Ioo (7 : ℝ) 8, ENNReal.ofReal δ := by
        rw [setLIntegral_const, Real.volume_Ioo]
        norm_num [ENNReal.ofReal_one]
      have hmono1 :
          (∫⁻ _ in Ioo (7 : ℝ) 8, ENNReal.ofReal δ) ≤
            ∫⁻ u in Ioo (7 : ℝ) 8, ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h1 : Real.exp (-8) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
        have h2 := hAll u hu
        calc
          ENNReal.ofReal δ = ENNReal.ofReal (Real.exp (-8) * (Real.exp 8 * δ)) := by
            rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos 8).ne', one_mul]
          _ = ENNReal.ofReal (Real.exp (-8)) * ENNReal.ofReal (Real.exp 8 * δ) :=
            ENNReal.ofReal_mul (Real.exp_pos _).le
          _ ≤ ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal h1) h2
      have hmono2 :
          (∫⁻ u in Ioo (7 : ℝ) 8, ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal) ≤
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU y.1 z.1 l u.toNNReal :=
        lintegral_mono_set (fun u hu => lt_trans (by norm_num) hu.1)
      exact hconst.trans_le (hmono1.trans hmono2)
    exact hint.not_ge hge
  obtain ⟨u₀, hu₀_mem, hu₀_lt⟩ := hu0
  let M : ℝ := 10 * δ + Real.exp 8 * δ
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_lt : M < η := by
    dsimp [M]
    calc
      10 * δ + Real.exp 8 * δ ≤ (10 + 6561) * δ := by
        have := hexp8.le
        nlinarith
      _ = 6571 * δ := by norm_num
      _ ≤ 6571 * (η / 14000) := by gcongr
      _ < η := by linarith
  have hpoint : ∀ t : ℝ≥0, |funcVal y t - funcVal z (l t)| ≤ M := by
    intro t
    by_cases ht5 : (t : ℝ) ≤ 5
    · have hlt6 : (l t : ℝ) ≤ 6 := by
        by_cases ht0 : t = 0
        · rw [ht0, hl0]; norm_num
        · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
          have hr := (hratio t ht_pos).2
          have hlt' : (l t : ℝ) < Real.exp δ * (t : ℝ) := (div_lt_iff₀ (NNReal.coe_pos.mpr ht_pos)).mp hr
          have hle6 : Real.exp δ * (t : ℝ) ≤ (1 + 2 * δ) * 5 :=
            mul_le_mul hexp_pos ht5 (NNReal.coe_nonneg _) (by positivity)
          linarith
      have hdiff : |(t : ℝ) - (l t : ℝ)| ≤ 10 * δ := by
        by_cases ht0 : t = 0
        · rw [ht0, hl0]; norm_num; positivity
        · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
          obtain ⟨hr1, hr2⟩ := hratio t ht_pos
          have hl_gt : Real.exp (-δ) * (t : ℝ) < (l t : ℝ) := (lt_div_iff₀ (NNReal.coe_pos.mpr ht_pos)).mp hr1
          have hl_lt' : (l t : ℝ) < Real.exp δ * (t : ℝ) := (div_lt_iff₀ (NNReal.coe_pos.mpr ht_pos)).mp hr2
          rw [abs_le]
          constructor
          · have h1 : (t : ℝ) - (l t : ℝ) ≥ (1 - Real.exp δ) * (t : ℝ) := by linarith
            have h2 : -2 * δ ≤ 1 - Real.exp δ := by linarith
            have h3 : -10 * δ ≤ (-2 * δ) * (t : ℝ) := by nlinarith [t.coe_nonneg]
            nlinarith
          · have h1 : (t : ℝ) - (l t : ℝ) ≤ (1 - Real.exp (-δ)) * (t : ℝ) := by linarith
            have h2 : 1 - Real.exp (-δ) ≤ δ := by linarith
            have h3 : δ * (t : ℝ) ≤ δ * 5 := mul_le_mul_of_nonneg_left ht5 hδ.le
            nlinarith
      have htu : min t u₀.toNNReal = t := by
        apply min_eq_left
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hu₀_mem.1])]
        linarith [hu₀_mem.1]
      have hltu : min (l t) u₀.toNNReal = l t := by
        apply min_eq_left
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hu₀_mem.1])]
        linarith [hu₀_mem.1]
      have hdU_le : ENNReal.ofReal (min (dist (y.1 t) (z.1 (l t))) 1) ≤ dU y.1 z.1 l u₀.toNNReal := by
        unfold dU
        refine le_iSup_of_le t ?_
        rw [htu, hltu]
      have hdist_lt : min |y.1 t - z.1 (l t)| 1 < Real.exp 8 * δ := by
        rw [← Real.dist_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hdU_le.trans_lt hu₀_lt)
      have hcut : |cutoff t - cutoff (l t)| ≤ 10 * δ := (cutoff_lipschitz t (l t)).trans hdiff
      have hmin : |min |y.1 t| 1 - min |z.1 (l t)| 1| ≤ Real.exp 8 * δ :=
        (min_abs_sub_le (y.1 t) (z.1 (l t))).trans hdist_lt.le
      have hy_bnd : min |y.1 t| 1 ≤ 1 := min_le_right _ _
      have hy_nonneg : 0 ≤ min |y.1 t| 1 := le_min (abs_nonneg _) zero_le_one
      calc
        |funcVal y t - funcVal z (l t)|
          = |(cutoff t - cutoff (l t)) * min |y.1 t| 1 +
              cutoff (l t) * (min |y.1 t| 1 - min |z.1 (l t)| 1)| := by
            unfold funcVal; ring_nf
        _ ≤ |(cutoff t - cutoff (l t)) * min |y.1 t| 1| +
              |cutoff (l t) * (min |y.1 t| 1 - min |z.1 (l t)| 1)| := abs_add_le _ _
        _ = |cutoff t - cutoff (l t)| * |min |y.1 t| 1| +
              |cutoff (l t)| * |min |y.1 t| 1 - min |z.1 (l t)| 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ |cutoff t - cutoff (l t)| * 1 + 1 * |min |y.1 t| 1 - min |z.1 (l t)| 1| := by
            gcongr
            · rw [abs_of_nonneg hy_nonneg]; exact hy_bnd
            · rw [abs_of_nonneg (cutoff_nonneg _)]; exact cutoff_le_one _
        _ ≤ 10 * δ + Real.exp 8 * δ := by linarith
    · have ht_gt : 5 < (t : ℝ) := lt_of_not_ge ht5
      have ht_pos : 0 < t := by rw [← NNReal.coe_pos]; linarith
      have hr1 := (hratio t ht_pos).1
      have hlt_gt4 : 4 ≤ (l t : ℝ) := by
        have h1 : Real.exp (-δ) * (t : ℝ) < (l t : ℝ) := (lt_div_iff₀ (NNReal.coe_pos.mpr ht_pos)).mp hr1
        have h2 : (1 - δ) * 5 ≤ Real.exp (-δ) * (t : ℝ) :=
          mul_le_mul hexp_neg ht_gt.le (by norm_num) (by linarith)
        linarith
      have hct : cutoff t = 0 := cutoff_eq_zero (by linarith)
      have hclt : cutoff (l t) = 0 := cutoff_eq_zero hlt_gt4
      unfold funcVal
      rw [hct, hclt, zero_mul, zero_mul, sub_self, abs_zero]
      exact hM_nonneg
  have h1 : testF y ≤ testF z + M := by
    refine ciSup_le fun t => ?_
    have hpt := (abs_le.mp (hpoint t)).2
    have hfz : funcVal z (l t) ≤ testF z := le_ciSup_of_le (bddAbove_funcVal z) (l t) le_rfl
    linarith
  have h2 : testF z ≤ testF y + M := by
    refine ciSup_le fun s => ?_
    obtain ⟨t, rfl⟩ := hl_surj s
    have hpt := (abs_le.mp (hpoint t)).1
    have hfy : funcVal y t ≤ testF y := le_ciSup_of_le (bddAbove_funcVal y) t le_rfl
    linarith
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem main_disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro hAll
  let Xn : ℕ → Unit → {x : ℝ≥0 → ℝ // Cadlag x} :=
    fun n _ => ⟨tent n, cadlag_of_continuous (continuous_tent n)⟩
  let X : Unit → {x : ℝ≥0 → ℝ // Cadlag x} :=
    fun _ => ⟨fun _ => 0, cadlag_of_continuous continuous_const⟩
  have hTendsto := hAll Unit ℝ (Measure.dirac ()) Xn X
    (fun _ _ => measurable_const) (fun _ => measurable_const) (fun _ => continuous_const)
    (fun k t _ _ φ => by
      simp only [integral_dirac]
      have hev : ∀ᶠ n in atTop, ∀ i : Fin (k + 1), tent n (t i) = 0 :=
        eventually_all.mpr fun i => tent_eventually_zero (t i)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hfun : (fun i => tent n (t i)) = fun _ => (0 : ℝ) := funext hn
      simp [Xn, X, hfun])
    testF ⟨1, testF_bounded⟩ testF_continuous
  simp only [integral_dirac, Xn, X, testF_tent, testF_zero] at hTendsto
  have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hTendsto
  norm_num at hEq

end OMA.P_mo_327701

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) :=
  OMA.P_mo_327701.main_disproof
