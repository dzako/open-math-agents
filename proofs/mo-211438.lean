import OMAStatements.S_mo_211438

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace MO211438Proof

/-!
## Part 1: Proof of `OMA.S_mo_211438.Implication false`

If `f : G → ℝ` is subadditive and satisfies `ZeroSpeed f μ` for EVERY `μ : PMF G`
(including infinitely supported probability mass functions), then `f` must be bounded above
on `G`, which immediately implies `UniformSublinear S f`.
-/

section ImplicationFalse

/-- Bernoulli inequality `1 - m * x ≤ (1 - x) ^ m` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_one_sub_pow hx0 hx1 m
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hx0 hx0)]

/-- Mean-value lower bound `m * (a - b) * b ^ (m - 1) ≤ a ^ m - b ^ m` for `0 ≤ b ≤ a`. -/
private lemma mul_sub_mul_pow_le_pow_sub_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (a - b) * b ^ (m - 1) ≤ a ^ m - b ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      have ih := mul_sub_mul_pow_le_pow_sub_pow hb hba (m + 1) (Nat.succ_pos m)
      have ha : 0 ≤ a := le_trans hb hba
      have hpow : b ^ (m + 1) ≤ a ^ (m + 1) := pow_le_pow_left₀ hb hba (m + 1)
      have hstep : a ^ (m + 2) - b ^ (m + 2) =
          a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by
        ring
      rw [hstep]
      have h1 : b * ((m + 1 : ℝ) * (a - b) * b ^ m) ≤ a * (a ^ (m + 1) - b ^ (m + 1)) := by
        calc b * ((m + 1 : ℝ) * (a - b) * b ^ m)
            ≤ b * (a ^ (m + 1) - b ^ (m + 1)) := by
              apply mul_le_mul_of_nonneg_left _ hb
              simpa [Nat.add_sub_cancel] using ih
          _ ≤ a * (a ^ (m + 1) - b ^ (m + 1)) :=
              mul_le_mul_of_nonneg_right hba (sub_nonneg.mpr hpow)
      have hrew : b * ((m + 1 : ℝ) * (a - b) * b ^ m) + (a - b) * b ^ (m + 1) =
          ((m + 2 : ℕ) : ℝ) * (a - b) * b ^ (m + 1) := by
        push_cast
        rw [pow_succ]
        ring
      have hsub : (m + 2) - 1 = m + 1 := rfl
      rw [hsub]
      linarith

/-- Geometric distribution `geom k = (1 / 2) ^ (k + 1)` on `ℕ`. -/
private noncomputable def geomPMF : PMF ℕ :=
  ⟨fun k => ((1 / 2 : ℝ≥0∞) ^ (k + 1)), by
    have hsum : ∑' k : ℕ, ((1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
      have hrew : (fun k : ℕ => ((1 / 2 : ℝ≥0∞) ^ (k + 1))) =
          fun k => (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
        ext k; rw [pow_succ, mul_comm]
      rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hhalf : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [h12, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      rw [hhalf, ENNReal.mul_inv_cancel (by norm_num) (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num))]
    have hh := (ENNReal.summable (f := fun k : ℕ => ((1 / 2 : ℝ≥0∞) ^ (k + 1)))).hasSum
    rwa [hsum] at hh⟩

private lemma geomPMF_apply (k : ℕ) : geomPMF k = (1 / 2 : ℝ≥0∞) ^ (k + 1) := rfl

private lemma sum_half_pow_succ (k : ℕ) :
    ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma geomPMF_toMeasure_Iio (k : ℕ) :
    geomPMF.toMeasure (Set.Iio k) = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ k) := by
  have hset : (Set.Iio k : Set ℕ) = (Finset.range k : Set ℕ) := by
    ext j; simp
  rw [hset, PMF.toMeasure_apply_finset]
  have hterm : ∀ j : ℕ, geomPMF j = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := fun j => by
    rw [geomPMF_apply, ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), sum_half_pow_succ]

private lemma geomPMF_toMeasure_Iic (k : ℕ) :
    geomPMF.toMeasure (Set.Iic k) = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
  have hset : (Set.Iic k : Set ℕ) = Set.Iio (k + 1) := by
    ext j; simp
  rw [hset, geomPMF_toMeasure_Iio]

/-- Subadditive bound on `f ((position ω j)⁻¹)` when all steps before `j` come from `g '' range k`. -/
private lemma subadd_position_inv {G : Type} [Group G] (f : G → ℝ)
    (hf : ∀ x y : G, f (x * y) ≤ f x + f y)
    (g : ℕ → G) (κ : ℕ → ℕ) (k : ℕ) :
    ∀ j : ℕ, (∀ m < j, κ m < k) →
      f ((OMA.S_mo_211438.position (fun m => g (κ m)) j)⁻¹) ≤
        max 0 (f 1) + (j : ℝ) * ∑ r ∈ Finset.range k, max 0 (f ((g r)⁻¹))
  | 0, _ => by
      simp only [OMA.S_mo_211438.position, inv_one, Nat.cast_zero, zero_mul, add_zero]
      exact le_max_right 0 (f 1)
  | j + 1, hlt => by
      have ih := subadd_position_inv f hf g κ k j (fun m hm => hlt m (Nat.lt_succ_of_lt hm))
      have hkj : κ j < k := hlt j (Nat.lt_succ_self j)
      have hinv : (OMA.S_mo_211438.position (fun m => g (κ m)) (j + 1))⁻¹ =
          (OMA.S_mo_211438.position (fun m => g (κ m)) j)⁻¹ * (g (κ j))⁻¹ := by
        simp [OMA.S_mo_211438.position, mul_inv_rev]
      rw [hinv]
      have hstep : f ((OMA.S_mo_211438.position (fun m => g (κ m)) j)⁻¹ * (g (κ j))⁻¹) ≤
          f ((OMA.S_mo_211438.position (fun m => g (κ m)) j)⁻¹) + f ((g (κ j))⁻¹) :=
        hf _ _
      have hle_sum : f ((g (κ j))⁻¹) ≤ ∑ r ∈ Finset.range k, max 0 (f ((g r)⁻¹)) := by
        calc f ((g (κ j))⁻¹)
            ≤ max 0 (f ((g (κ j))⁻¹)) := le_max_right _ _
          _ ≤ ∑ r ∈ Finset.range k, max 0 (f ((g r)⁻¹)) :=
              Finset.single_le_sum (f := fun r => max 0 (f ((g r)⁻¹)))
                (fun r _ => le_max_left _ _) (Finset.mem_range.mpr hkj)
      push_cast
      linarith

/-- Proof of the first conjunct: `ZeroSpeed f μ` for ALL `μ : PMF G` forces `f` to be bounded above,
hence `UniformSublinear S f`. -/
private theorem implication_false : OMA.S_mo_211438.Implication false := by
  intro G _ S _ f hf hzero
  have hbdd : ∃ M : ℝ, ∀ x : G, f x ≤ M := by
    by_contra hnot
    push Not at hnot
    -- Construct `gList : ℕ → List G` of length `k + 1` with `f (g' k)` outgrowing every prefix bound.
    let step : List G → G := fun prev =>
      Classical.choose (hnot (max 0 (f 1) +
        (2 ^ (prev.length + 1) : ℝ) * (1 + (prev.map (fun x => max 0 (f x⁻¹))).sum)))
    let gList : ℕ → List G := Nat.rec [Classical.choose (hnot 1)] (fun _ l => l ++ [step l])
    have hgList_len : ∀ k : ℕ, (gList k).length = k + 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [gList, ih]
    have hgList_prefix : ∀ k : ℕ, gList k <+: gList (k + 1) := fun k => ⟨[step (gList k)], rfl⟩
    have hgList_get : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (r : ℕ) (hr : r < (gList k₁).length),
        (gList k₂)[r]'(lt_of_lt_of_le hr (by rw [hgList_len, hgList_len]; omega)) = (gList k₁)[r]'hr := by
      intro k₁ k₂ h
      induction h with
      | refl => intro _ _; rfl
      | @step m hm ih =>
          intro r hr
          have hm' : k₁ ≤ m := hm
          have h0len := hgList_len k₁
          have hmlen := hgList_len m
          have h1len := hgList_len (m + 1)
          have hrm : r < (gList m).length := by omega
          have hrm1 : r < (gList (m + 1)).length := by omega
          have h1 : (gList (m + 1))[r]'hrm1 = (gList m)[r]'hrm := by
            dsimp [gList]
            exact List.getElem_append_left hrm
          exact h1.trans (ih r hr)
    let g' : ℕ → G := fun k => (gList k)[k]'(by rw [hgList_len]; omega)
    have hg'_spec : ∀ k : ℕ,
        max 0 (f 1) + (2 ^ (k + 2) : ℝ) * (1 + ∑ r ∈ Finset.range (k + 1), max 0 (f ((g' r)⁻¹))) <
          f (g' (k + 1)) := by
      intro k
      have hget : g' (k + 1) = step (gList k) := by
        dsimp [g', gList]
        rw [List.getElem_append_right (by rw [hgList_len])]
        simp
      rw [hget]
      have hch := Classical.choose_spec (hnot (max 0 (f 1) +
        (2 ^ ((gList k).length + 1) : ℝ) * (1 + ((gList k).map (fun x => max 0 (f x⁻¹))).sum)))
      have hlen : (gList k).length + 1 = k + 2 := by rw [hgList_len]
      have hsum : ((gList k).map (fun x => max 0 (f x⁻¹))).sum =
          ∑ r ∈ Finset.range (k + 1), max 0 (f ((g' r)⁻¹)) := by
        clear hget hch hlen
        induction k with
        | zero =>
            simp [gList, g']
        | succ m ihm =>
            have hstep_g : gList (m + 1) = gList m ++ [step (gList m)] := rfl
            have hg'_succ : g' (m + 1) = step (gList m) := by
              dsimp [g', gList]
              rw [List.getElem_append_right (by rw [hgList_len])]
              simp
            rw [hstep_g, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              ihm, ← hg'_succ, ← Finset.sum_range_succ]
      rw [← hlen, ← hsum]
      exact hch
    -- Push `ZeroSpeed` for `μ = geomPMF.map g'` back to `(ℕ → ℕ, Q)`.
    let : MeasurableSpace G := ⊤
    let μ : PMF G := geomPMF.map g'
    have hzero_μ : OMA.S_mo_211438.ZeroSpeed f μ := hzero μ (by simp)
    let Q : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => geomPMF.toMeasure)
    let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ => μ.toMeasure)
    let Φ : (ℕ → ℕ) → (ℕ → G) := fun κ m => g' (κ m)
    have hmeas_g' : Measurable g' := fun _ _ => trivial
    have hmap_coord : geomPMF.toMeasure.map g' = μ.toMeasure :=
      PMF.toMeasure_map g' geomPMF hmeas_g'
    have hmap_Q : Q.map Φ = P := by
      dsimp [Q, P, Φ]
      rw [Measure.infinitePi_map_pi (fun _ : ℕ => geomPMF.toMeasure) (fun _ => hmeas_g')]
      simp_rw [hmap_coord]
    have hmeas_Φ : Measurable Φ := measurable_pi_lambda _ (fun m => hmeas_g'.comp (measurable_pi_apply m))
    have hae_Q : ∀ᵐ κ ∂Q, Tendsto (fun n : ℕ => f (OMA.S_mo_211438.position (Φ κ) n) / (n : ℝ)) atTop (nhds 0) := by
      have h1 : ∀ᵐ ω ∂Q.map Φ, Tendsto (fun n : ℕ => f (OMA.S_mo_211438.position ω n) / (n : ℝ)) atTop (nhds 0) := by
        rw [hmap_Q]; exact hzero_μ
      exact ae_of_ae_map hmeas_Φ.aemeasurable h1
    -- Define the cylinder events `E k = S k \ T k` on `ℕ → ℕ`.
    let Sbox : ℕ → Set (ℕ → ℕ) := fun k =>
      Set.pi (Finset.range (2 ^ (k + 1)) : Set ℕ) (fun m => if m < 2 ^ k then Set.Iio k else Set.Iic k)
    let Tbox : ℕ → Set (ℕ → ℕ) := fun k =>
      Set.pi (Finset.range (2 ^ (k + 1)) : Set ℕ) (fun _ => Set.Iio k)
    let Eev : ℕ → Set (ℕ → ℕ) := fun k => Sbox k \ Tbox k
    have hS_meas : ∀ k, MeasurableSet (Sbox k) := fun k =>
      MeasurableSet.pi (Finset.countable_toSet _) (fun m _ => by
        split_ifs <;> exact MeasurableSpace.measurableSet_top)
    have hT_meas : ∀ k, MeasurableSet (Tbox k) := fun k =>
      MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSpace.measurableSet_top)
    have hE_meas : ∀ k, MeasurableSet (Eev k) := fun k => (hS_meas k).diff (hT_meas k)
    have hT_sub_S : ∀ k, Tbox k ⊆ Sbox k := by
      intro k κ hκ m hm
      have h1 := hκ m hm
      dsimp [Sbox]
      split_ifs
      · exact h1
      · exact le_of_lt (Set.mem_Iio.mp h1)
    have hQ_E : ∀ k : ℕ, 2 ≤ k → ENNReal.ofReal (1 / 32 : ℝ) ≤ Q (Eev k) := by
      intro k hk
      have hQS : Q (Sbox k) =
          ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ k) ^ (2 ^ k) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (2 ^ k)) := by
        dsimp [Q, Sbox]
        rw [Measure.infinitePi_pi _ (fun m _ => by split_ifs <;> exact MeasurableSpace.measurableSet_top)]
        have hsplit : Finset.range (2 ^ (k + 1)) =
            Finset.range (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
          omega
        have hdisj : Disjoint (Finset.range (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_range] at hm1
          simp only [Finset.mem_Ico] at hm2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have hp1 : ∏ m ∈ Finset.range (2 ^ k),
            geomPMF.toMeasure (if m < 2 ^ k then Set.Iio k else Set.Iic k) =
            ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ k) ^ (2 ^ k)) := by
          have hcongr : ∀ m ∈ Finset.range (2 ^ k),
              geomPMF.toMeasure (if m < 2 ^ k then Set.Iio k else Set.Iic k) =
                ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ k) := by
            intro m hm
            rw [if_pos (Finset.mem_range.mp hm), geomPMF_toMeasure_Iio]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range,
            ← ENNReal.ofReal_pow (by
              have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith)]
        have hp2 : ∏ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            geomPMF.toMeasure (if m < 2 ^ k then Set.Iio k else Set.Iic k) =
            ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (2 ^ k)) := by
          have hcongr : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              geomPMF.toMeasure (if m < 2 ^ k then Set.Iio k else Set.Iic k) =
                ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
            intro m hm
            have hge : ¬ m < 2 ^ k := not_lt.mpr (Finset.mem_Ico.mp hm).1
            rw [if_neg hge, geomPMF_toMeasure_Iic]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico]
          have hcard : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
          rw [hcard, ← ENNReal.ofReal_pow (by
            have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith)]
        rw [hp1, hp2, ← ENNReal.ofReal_mul (pow_nonneg (by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith) _)]
      have hQT : Q (Tbox k) =
          ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ k) ^ (2 ^ k) * (1 - (1 / 2 : ℝ) ^ k) ^ (2 ^ k)) := by
        dsimp [Q, Tbox]
        rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSpace.measurableSet_top)]
        simp_rw [geomPMF_toMeasure_Iio]
        rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith)]
        congr 1
        rw [pow_succ, mul_two, pow_add]
      have hdiff : Q (Eev k) = Q (Sbox k) - Q (Tbox k) :=
        measure_sdiff (hT_sub_S k) (hT_meas k).nullMeasurableSet (measure_ne_top Q _)
      rw [hdiff, hQS, hQT, ← ENNReal.ofReal_sub _ (by
        have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        exact mul_nonneg (pow_nonneg h1 _) (pow_nonneg h1 _))]
      apply ENNReal.ofReal_le_ofReal
      set m : ℕ := 2 ^ k
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      set b : ℝ := 1 - (1 / 2 : ℝ) ^ k
      set a : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 1)
      have hb_nn : 0 ≤ b := by
        dsimp [b]; have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
      have hb_le_1 : b ≤ 1 := by dsimp [b]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
      have hba : b ≤ a := by
        dsimp [a, b]
        have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
        linarith
      -- Show `1 / 4 ≤ b ^ m` via Bernoulli on `m / 2 = 2 ^ (k - 1)`.
      have hbm : (1 / 4 : ℝ) ≤ b ^ m := by
        have hm_even : m = 2 * 2 ^ (k - 1) := by
          dsimp [m]
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        have hhalf_eq : ((2 ^ (k - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k = 1 / 2 := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, pow_succ]
          push_cast
          have hinv : (2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1) = 1 := by
            rw [← mul_pow]; norm_num
          linarith
        have hbern : 1 / 2 ≤ b ^ (2 ^ (k - 1)) := by
          have h1 := one_sub_mul_le_one_sub_pow (x := (1 / 2 : ℝ) ^ k) (by positivity)
            (pow_le_one₀ (by norm_num) (by norm_num)) (2 ^ (k - 1))
          dsimp [b]
          linarith
        rw [hm_even, mul_comm, pow_mul]
        nlinarith
      -- Show `1 / 8 ≤ a ^ m - b ^ m`.
      have hsub_ge : (1 / 8 : ℝ) ≤ a ^ m - b ^ m := by
        have hm1 : 1 ≤ m := Nat.one_le_pow k 2 (by norm_num)
        have hmv := mul_sub_mul_pow_le_pow_sub_pow hb_nn hba m hm1
        have hab_diff : (m : ℝ) * (a - b) = 1 / 2 := by
          dsimp [a, b, m]
          have hinv : ((2 ^ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k = 1 := by
            push_cast; rw [← mul_pow]; norm_num
          rw [pow_succ]
          linarith
        have hbm1 : b ^ m ≤ b ^ (m - 1) := by
          have hrew : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hrew, pow_succ]
          nlinarith [pow_nonneg hb_nn (m - 1)]
        rw [hab_diff] at hmv
        linarith
      have hfac : b ^ m * a ^ m - b ^ m * b ^ m = b ^ m * (a ^ m - b ^ m) := by ring
      rw [hfac]
      nlinarith
    -- Continuity from above on `U N = ⋃ k ≥ max N 2, Eev k`.
    let U : ℕ → Set (ℕ → ℕ) := fun N => ⋃ k : {k : ℕ // max N 2 ≤ k}, Eev k.1
    let L : Set (ℕ → ℕ) := ⋂ N : ℕ, U N
    have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
      MeasurableSet.iUnion (fun k => hE_meas k.1)
    have hU_anti : Antitone U := by
      intro N₁ N₂ hle κ hκ
      rcases Set.mem_iUnion.mp hκ with ⟨⟨k, hk⟩, hmem⟩
      exact Set.mem_iUnion.mpr ⟨⟨k, le_trans (max_le_max_right 2 hle) hk⟩, hmem⟩
    have hU_ge : ∀ N, ENNReal.ofReal (1 / 32 : ℝ) ≤ Q (U N) := fun N =>
      (hQ_E (max N 2) (le_max_right N 2)).trans
        (measure_mono (Set.subset_iUnion (fun k : {k : ℕ // max N 2 ≤ k} => Eev k.1) ⟨max N 2, le_rfl⟩))
    have hQL_ge : ENNReal.ofReal (1 / 32 : ℝ) ≤ Q L := by
      have hdir : Directed (· ⊇ ·) U := fun i j =>
        ⟨max i j, hU_anti (le_max_left i j), hU_anti (le_max_right i j)⟩
      have hEq : Q L = ⨅ N, Q (U N) :=
        hdir.measure_iInter (fun N => (hU_meas N).nullMeasurableSet) ⟨0, measure_ne_top Q _⟩
      rw [hEq]
      exact le_iInf hU_ge
    -- On `L`, `f (position (Φ κ) n) / n` exceeds `1` for arbitrarily large `n`, so cannot tend to `0`.
    have hL_sub : L ⊆ {κ | ¬ Tendsto (fun n : ℕ => f (OMA.S_mo_211438.position (Φ κ) n) / (n : ℝ)) atTop (nhds 0)} := by
      intro κ hκ hlim
      have hev : ∀ᶠ n : ℕ in atTop, f (OMA.S_mo_211438.position (Φ κ) n) / (n : ℝ) < 1 :=
        hlim.eventually (gt_mem_nhds zero_lt_one)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hκN : κ ∈ U N := Set.mem_iInter.mp hκ N
      rcases Set.mem_iUnion.mp hκN with ⟨⟨k, hk⟩, hmemS, hnotT⟩
      have hk2 : 2 ≤ k := le_trans (le_max_right N 2) hk
      have hkN : N ≤ k := le_trans (le_max_left N 2) hk
      have hex_hit : ∃ m : ℕ, m < 2 ^ (k + 1) ∧ κ m = k := by
        by_contra hall
        push Not at hall
        apply hnotT
        intro m hm
        have hm_lt : m < 2 ^ (k + 1) := Finset.mem_range.mp hm
        have hS_m := hmemS m hm
        dsimp only at hS_m
        split_ifs at hS_m with hmk
        · exact hS_m
        · exact lt_of_le_of_ne hS_m (hall m hm_lt)
      classical
      let n : ℕ := Nat.find hex_hit
      have hn_spec : n < 2 ^ (k + 1) ∧ κ n = k := Nat.find_spec hex_hit
      have hn_min : ∀ m < n, κ m < k := by
        intro m hmn
        have hm_lt : m < 2 ^ (k + 1) := lt_trans hmn hn_spec.1
        have hS_m := hmemS m (Finset.mem_range.mpr hm_lt)
        dsimp only at hS_m
        split_ifs at hS_m with hmk
        · exact hS_m
        · have hne : κ m ≠ k := fun heq => Nat.find_min hex_hit hmn ⟨hm_lt, heq⟩
          exact lt_of_le_of_ne hS_m hne
      have hn_ge_pow : 2 ^ k ≤ n := by
        by_contra hlt
        push Not at hlt
        have hS_n := hmemS n (Finset.mem_range.mpr hn_spec.1)
        dsimp only at hS_n
        rw [if_pos hlt] at hS_n
        exact ne_of_lt hS_n hn_spec.2
      have hN_le : N ≤ n + 1 := by
        have hk_le_pow : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
        omega
      have hsmall : f (OMA.S_mo_211438.position (Φ κ) (n + 1)) / ((n + 1 : ℕ) : ℝ) < 1 :=
        hN (n + 1) hN_le
      -- Lower bound `f (position (Φ κ) (n + 1))` using `hg'_spec (k - 1)`.
      have hinv_ub := subadd_position_inv f hf g' κ k n hn_min
      have hgk_eq : g' k = OMA.S_mo_211438.position (Φ κ) (n + 1) *
          (OMA.S_mo_211438.position (Φ κ) n)⁻¹ := by
        change g' k = (g' (κ n) * OMA.S_mo_211438.position (Φ κ) n) *
          (OMA.S_mo_211438.position (Φ κ) n)⁻¹
        rw [hn_spec.2, mul_inv_cancel_right]
      have hsub : f (g' k) ≤ f (OMA.S_mo_211438.position (Φ κ) (n + 1)) +
          f ((OMA.S_mo_211438.position (Φ κ) n)⁻¹) := by
        rw [hgk_eq]; exact hf _ _
      have hspec := hg'_spec (k - 1)
      have hk_rew : (k - 1) + 1 = k := by omega
      have hk_rew2 : (k - 1) + 2 = k + 1 := by omega
      rw [hk_rew, hk_rew2] at hspec
      have hn_le_pow : (n : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
        have : n ≤ 2 ^ (k + 1) := le_of_lt hn_spec.1
        exact_mod_cast this
      have hn1_le_pow : ((n + 1 : ℕ) : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
        have : n + 1 ≤ 2 ^ (k + 1) := hn_spec.1
        exact_mod_cast this
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, max 0 (f ((g' r)⁻¹)) :=
        Finset.sum_nonneg (fun r _ => le_max_left _ _)
      have hbig : ((n + 1 : ℕ) : ℝ) < f (OMA.S_mo_211438.position (Φ κ) (n + 1)) := by
        nlinarith
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hgt1 : 1 < f (OMA.S_mo_211438.position (Φ κ) (n + 1)) / ((n + 1 : ℕ) : ℝ) :=
        (one_lt_div hpos).mpr hbig
      linarith
    have hzero_set : Q {κ | ¬ Tendsto (fun n : ℕ => f (OMA.S_mo_211438.position (Φ κ) n) / (n : ℝ)) atTop (nhds 0)} = 0 :=
      ae_iff.mp hae_Q
    have hle0 : ENNReal.ofReal (1 / 32 : ℝ) ≤ 0 := by
      calc ENNReal.ofReal (1 / 32 : ℝ) ≤ Q L := hQL_ge
        _ ≤ Q {κ | ¬ Tendsto (fun n : ℕ => f (OMA.S_mo_211438.position (Φ κ) n) / (n : ℝ)) atTop (nhds 0)} :=
            measure_mono hL_sub
        _ = 0 := hzero_set
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 32 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact not_lt_of_ge hle0 hpos
  -- Bounded above immediately gives `UniformSublinear S f`.
  rcases hbdd with ⟨M, hM⟩
  intro ε hε
  refine ⟨Nat.ceil (max 0 M / ε), fun w hw _ => ?_⟩
  have h1 : max 0 M / ε ≤ (w.length : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hw)
  have h2 : max 0 M ≤ (w.length : ℝ) * ε := (div_le_iff₀ hε).mp h1
  exact le_trans (hM w.prod) (le_trans (le_max_right 0 M) h2)

end ImplicationFalse

/-!
## Part 2: Thue-Morse Sequence (Overlap-Free + Quadratic Factor Complexity)
-/

section ThueMorse

/-- The Thue-Morse sequence `tm : ℕ → Bool` (`tm (2n) = tm n`, `tm (2n+1) = !(tm n)`). -/
private def tm : ℕ → Bool
  | 0 => false
  | n + 1 => if (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !(tm ((n + 1) / 2))

private lemma tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  cases n with
  | zero => rfl
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h, tm]
      have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [if_pos hmod, hdiv]

private lemma tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !(tm n) := by
  rw [tm]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

private lemma tm_two_mul_ne (n : ℕ) : tm (2 * n) ≠ tm (2 * n + 1) := by
  rw [tm_two_mul, tm_two_mul_add_one]
  cases tm n <;> decide

/-- Thue-Morse is overlap-free: no `m > 0` and `i` satisfy `∀ r ≤ m, tm (i + r) = tm (i + r + m)`. -/
private lemma tm_no_overlap : ∀ m : ℕ, 0 < m → ∀ i : ℕ, ¬ (∀ r ≤ m, tm (i + r) = tm (i + r + m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm i hper
      by_cases heven : m % 2 = 0
      · -- Even `m = 2 * k`: halve the period!
        set k := m / 2
        have hk_pos : 0 < k := by omega
        have hk_lt : k < m := by omega
        have hm_eq : m = 2 * k := by omega
        by_cases hi : i % 2 = 0
        · set a := i / 2
          have hi_eq : i = 2 * a := by omega
          apply ih k hk_lt hk_pos a
          intro s hs
          have h := hper (2 * s) (by omega)
          have h1 : i + 2 * s = 2 * (a + s) := by omega
          have h2 : i + 2 * s + m = 2 * (a + s + k) := by omega
          rw [h2, h1, tm_two_mul, tm_two_mul] at h
          exact h
        · set a := i / 2
          have hi_eq : i = 2 * a + 1 := by omega
          apply ih k hk_lt hk_pos a
          intro s hs
          have h := hper (2 * s) (by omega)
          have h1 : i + 2 * s = 2 * (a + s) + 1 := by omega
          have h2 : i + 2 * s + m = 2 * (a + s + k) + 1 := by omega
          rw [h2, h1, tm_two_mul_add_one, tm_two_mul_add_one] at h
          cases h1' : tm (a + s) <;> cases h2' : tm (a + s + k) <;> simp_all
      · -- Odd `m`: no two adjacent bits in `[i, i + m]` can agree, forcing alternation!
        have halt : ∀ r < m, tm (i + r + 1) = !(tm (i + r)) := by
          intro r hr
          have hne : tm (i + r) ≠ tm (i + r + 1) := by
            intro heq
            have h1 := hper r (le_of_lt hr)
            have h2 := hper (r + 1) hr
            have hr1 : i + r + 1 = i + (r + 1) := by omega
            have h12 : i + (r + 1) + m = (i + r + m) + 1 := by omega
            have hshift : tm (i + r + m) = tm ((i + r + m) + 1) := by
              rw [← h1, heq, hr1, h2, h12]
            by_cases hpar : (i + r) % 2 = 0
            · have hq : i + r = 2 * ((i + r) / 2) := by omega
              rw [hq] at heq
              exact tm_two_mul_ne ((i + r) / 2) heq
            · have hq : i + r + m = 2 * ((i + r + m) / 2) := by omega
              rw [hq] at hshift
              exact tm_two_mul_ne ((i + r + m) / 2) hshift
          cases h1 : tm (i + r) <;> cases h2 : tm (i + r + 1) <;> simp_all
        have hpat : ∀ r ≤ m, tm (i + r) = if r % 2 = 0 then tm i else !(tm i) := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ihr =>
              intro hr
              have hstep := halt r hr
              have hprev := ihr (Nat.le_of_succ_le hr)
              have hadd : i + (r + 1) = i + r + 1 := by omega
              rw [hadd, hstep, hprev]
              by_cases hp : r % 2 = 0
              · have hp1 : (r + 1) % 2 ≠ 0 := by omega
                simp [hp, hp1]
              · have hp1 : (r + 1) % 2 = 0 := by omega
                simp [hp, hp1]
        have hm_val := hpat m le_rfl
        rw [if_neg heven] at hm_val
        have h0 := hper 0 (Nat.zero_le m)
        simp only [Nat.add_zero] at h0
        rw [hm_val] at h0
        cases h : tm i <;> simp [h] at h0

/-- Map a bit to a positive letter in `Fin 2 × Bool`. -/
private def tmLetter (b : Bool) : Fin 2 × Bool :=
  (if b then (1 : Fin 2) else (0 : Fin 2), true)

private lemma tmLetter_injective : Function.Injective tmLetter := by
  intro b1 b2 h
  cases b1 <;> cases b2 <;> simp [tmLetter] at h <;> rfl

/-- A word in `List (Fin 2 × Bool)` is a Thue-Morse factor if it equals `tm[i .. i+L)` mapped by `tmLetter`. -/
private def IsTMFactor (L : List (Fin 2 × Bool)) : Prop :=
  ∃ i : ℕ, L = List.ofFn (fun r : Fin L.length => tmLetter (tm (i + r.1)))

private lemma isTMFactor_nil : IsTMFactor [] :=
  ⟨0, by simp⟩

private lemma isTMFactor_infix {L₁ L₂ : List (Fin 2 × Bool)}
    (h : IsTMFactor L₂) (hsub : L₁ <:+: L₂) : IsTMFactor L₁ := by
  rcases h with ⟨i, hL₂⟩
  rcases hsub with ⟨a, b, rfl⟩
  refine ⟨i + a.length, ?_⟩
  apply List.ext_getElem (by simp)
  intro r hr1 hr2
  have hq := congr_arg (fun L => L[a.length + r]?) hL₂
  have h1 : (a ++ L₁ ++ b)[a.length + r]? = some (L₁[r]'hr1) := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hr1, List.getElem?_eq_getElem hr1]
  have h2 : (List.ofFn (fun k : Fin (a ++ L₁ ++ b).length => tmLetter (tm (i + k.1))))[a.length + r]? =
      some (tmLetter (tm (i + (a.length + r)))) := by
    rw [List.getElem?_ofFn, dif_pos (by simp; omega)]
  rw [h1, h2] at hq
  simpa [Nat.add_assoc] using Option.some.inj hq

/-- No nonempty word `u` can have `u ++ u ++ u` as a Thue-Morse factor. -/
private lemma tm_word_no_cube {u : List (Fin 2 × Bool)} (hu : u ≠ [])
    (hcube : IsTMFactor (u ++ u ++ u)) : False := by
  rcases hcube with ⟨i, hEq⟩
  have hm : 0 < u.length := List.length_pos_of_ne_nil hu
  apply tm_no_overlap u.length hm i
  intro r hr
  have hr1 : r < (u ++ u ++ u).length := by simp; omega
  have hr2 : r + u.length < (u ++ u ++ u).length := by simp; omega
  have h1q : (u ++ u ++ u)[r]? = some (tmLetter (tm (i + r))) := by
    rw [hEq, List.getElem?_ofFn, dif_pos hr1]
  have h2q : (u ++ u ++ u)[r + u.length]? = some (tmLetter (tm (i + r + u.length))) := by
    rw [hEq, List.getElem?_ofFn, dif_pos hr2]; simp [Nat.add_assoc]
  have hsame : (u ++ u ++ u)[r]? = (u ++ u ++ u)[r + u.length]? := by
    by_cases hlt : r < u.length
    · rw [List.append_assoc, List.getElem?_append_left hlt,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        List.getElem?_append_left hlt]
    · have hreq : r = u.length := by omega
      subst hreq
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left hm, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self]
  exact tmLetter_injective (Option.some.inj (h1q.symm.trans (hsame.trans h2q)))

/-- Finset of all length-`L` binary factors of the Thue-Morse sequence. -/
private noncomputable def tmWords (L : ℕ) : Finset (Fin L → Bool) := by
  classical
  exact Finset.univ.filter (fun w => ∃ i : ℕ, ∀ r : Fin L, w r = tm (i + r.1))

/-- Quadratic upper bound `(tmWords L).card ≤ 16 * L ^ 2` for all `L ≥ 1`. -/
private lemma card_tmWords_le : ∀ L : ℕ, 1 ≤ L → (tmWords L).card ≤ 16 * L ^ 2 := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro hL
      by_cases hsmall : L ≤ 4
      · calc (tmWords L).card
            ≤ (Finset.univ : Finset (Fin L → Bool)).card := Finset.card_le_univ _
          _ = 2 ^ L := by simp
          _ ≤ 16 := by
              have : 2 ^ L ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hsmall
              omega
          _ ≤ 16 * L ^ 2 := by nlinarith
      · set M : ℕ := L / 2 + 1
        have hM1 : 1 ≤ M := by omega
        have hML : M < L := by omega
        let Φ : Bool × (Fin M → Bool) → (Fin L → Bool) := fun p r =>
          if p.1 = false then
            if hrp : r.1 % 2 = 0 then p.2 ⟨r.1 / 2, by omega⟩ else !(p.2 ⟨r.1 / 2, by omega⟩)
          else
            if hrp : r.1 % 2 = 0 then !(p.2 ⟨r.1 / 2, by omega⟩) else p.2 ⟨r.1 / 2 + 1, by omega⟩
        have hsub : tmWords L ⊆ ((Finset.univ : Finset Bool) ×ˢ tmWords M).image Φ := by
          intro w hw
          simp only [tmWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases hw with ⟨i, hi⟩
          refine Finset.mem_image.mpr ⟨(decide (i % 2 = 1), fun s : Fin M => tm (i / 2 + s.1)), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [tmWords, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i / 2, fun _ => rfl⟩
          · ext r
            rw [hi r]
            dsimp only [Φ]
            by_cases hip : i % 2 = 1
            · have hi_eq : i = 2 * (i / 2) + 1 := by omega
              simp only [hip, decide_true, Bool.true_eq_false, ↓reduceIte]
              by_cases hrp : r.1 % 2 = 0
              · rw [dif_pos hrp]
                have h1 : i + r.1 = 2 * (i / 2 + r.1 / 2) + 1 := by omega
                rw [h1, tm_two_mul_add_one]
              · rw [dif_neg hrp]
                have h1 : i + r.1 = 2 * (i / 2 + (r.1 / 2 + 1)) := by omega
                rw [h1, tm_two_mul]
            · have hi_eq : i = 2 * (i / 2) := by omega
              simp only [hip, decide_false, ↓reduceIte]
              by_cases hrp : r.1 % 2 = 0
              · rw [dif_pos hrp]
                have h1 : i + r.1 = 2 * (i / 2 + r.1 / 2) := by omega
                rw [h1, tm_two_mul]
              · rw [dif_neg hrp]
                have h1 : i + r.1 = 2 * (i / 2 + r.1 / 2) + 1 := by omega
                rw [h1, tm_two_mul_add_one]
        have hih := ih M hML hM1
        calc (tmWords L).card
            ≤ (((Finset.univ : Finset Bool) ×ˢ tmWords M).image Φ).card := Finset.card_le_card hsub
          _ ≤ ((Finset.univ : Finset Bool) ×ˢ tmWords M).card := Finset.card_image_le
          _ = 2 * (tmWords M).card := by simp [Finset.card_product]
          _ ≤ 2 * (16 * M ^ 2) := by omega
          _ ≤ 16 * L ^ 2 := by
              have hMle : 2 * M ≤ L + 2 := by omega
              nlinarith

end ThueMorse

/-!
## Part 3: Free Group `F2`, `reduce_append_split`, and the Subadditive Function `fTM`
-/

section FreeGroupAndFTM

private abbrev F2 : Type := FreeGroup (Fin 2)

private def genA : F2 := FreeGroup.of 0
private def genB : F2 := FreeGroup.of 1

private def S2 : Finset F2 := {genA, genA⁻¹, genB, genB⁻¹}

private lemma generates_S2 : OMA.S_mo_211438.Generates S2 := by
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · rw [eq_top_iff]
    intro g _
    refine FreeGroup.induction_on g (Subgroup.one_mem _) (fun i => ?_) (fun i _ => ?_)
      (fun _ _ hx hy => Subgroup.mul_mem _ hx hy)
    · fin_cases i
      · exact Subgroup.subset_closure (by simp [S2, genA])
      · exact Subgroup.subset_closure (by simp [S2, genB])
    · fin_cases i
      · exact Subgroup.subset_closure (by simp [S2, genA])
      · exact Subgroup.subset_closure (by simp [S2, genB])

/-- Any contiguous subword of a reduced word is reduced. -/
private lemma isReduced_of_subword {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.IsReduced L₂) (hsub : L₁ <:+: L₂) : FreeGroup.IsReduced L₁ := by
  rcases hsub with ⟨l, r, rfl⟩
  rw [FreeGroup.isReduced_iff_not_step] at h ⊢
  intro L' hstep
  exact h (l ++ L' ++ r) ((hstep.append_left (L₁ := l)).append_right (L₃ := r))

/-- Cancelling boundary split of `FreeGroup.reduce (L₁ ++ L₂)` for any two reduced words. -/
private lemma reduce_append_split {α : Type*} [DecidableEq α] :
    ∀ {L₁ L₂ : List (α × Bool)}, FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      ∃ p q c : List (α × Bool),
        L₁ = p ++ c ∧ L₂ = FreeGroup.invRev c ++ q ∧ FreeGroup.reduce (L₁ ++ L₂) = p ++ q := by
  intro L₁
  induction L₁ using List.reverseRecOn with
  | nil =>
      intro L₂ _ h2
      exact ⟨[], L₂, [], rfl, rfl, by simpa using h2.reduce_eq⟩
  | append_singleton L₁' a ih =>
      intro L₂ h1 h2
      have h1' : FreeGroup.IsReduced L₁' := isReduced_of_subword h1 ⟨[], [a], by simp⟩
      cases L₂ with
      | nil =>
          exact ⟨L₁' ++ [a], [], [], by simp, rfl, by simpa using h1.reduce_eq⟩
      | cons b L₂' =>
          have h2' : FreeGroup.IsReduced L₂' := isReduced_of_subword h2 ⟨[b], [], by simp⟩
          by_cases hcan : a.1 = b.1 ∧ a.2 = !b.2
          · have hstep : FreeGroup.Red.Step ((L₁' ++ [a]) ++ (b :: L₂')) (L₁' ++ L₂') := by
              rcases a with ⟨xa, ba⟩
              rcases b with ⟨xb, bb⟩
              dsimp only at hcan
              rcases hcan with ⟨rfl, rfl⟩
              rw [List.append_assoc]
              exact FreeGroup.Red.Step.not_rev (L₁ := L₁') (L₂ := L₂') (x := xa) (b := bb)
            obtain ⟨p, q, c', hp, hq, hred⟩ := ih h1' h2'
            refine ⟨p, q, c' ++ [a], by rw [hp, List.append_assoc], ?_, ?_⟩
            · rw [FreeGroup.invRev_append, List.append_assoc, ← hq]
              rcases a with ⟨xa, ba⟩
              rcases b with ⟨xb, bb⟩
              dsimp only at hcan
              rcases hcan with ⟨rfl, rfl⟩
              simp [FreeGroup.invRev]
            · rw [FreeGroup.reduce.Step.eq hstep, hred]
          · -- No cancellation at boundary, so `(L₁' ++ [a]) ++ (b :: L₂')` is already reduced!
            have hred_all : FreeGroup.IsReduced ((L₁' ++ [a]) ++ (b :: L₂')) := by
              have hch : FreeGroup.IsReduced ([a] ++ b :: L₂') := by
                rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
                exact ⟨fun heq => by cases ha : a.2 <;> cases hb : b.2 <;> simp_all, h2⟩
              simpa [List.append_assoc] using
                FreeGroup.IsReduced.append_overlap (L₁ := L₁') (L₂ := [a]) (L₃ := b :: L₂') h1 hch (by simp)
            exact ⟨L₁' ++ [a], b :: L₂', [], by simp, rfl, hred_all.reduce_eq⟩

/-- Splitting a contiguous subword of `p ++ q` into a subword of `p` and a subword of `q`. -/
private lemma infix_append_split {α : Type*} {u p q : List α} (h : u <:+: p ++ q) :
    ∃ u₁ u₂ : List α, u = u₁ ++ u₂ ∧ u₁ <:+: p ∧ u₂ <:+: q := by
  rcases h with ⟨l, r, hEq⟩
  by_cases hlp : l.length ≤ p.length
  · by_cases hlup : l.length + u.length ≤ p.length
    · refine ⟨u, [], by simp, ?_, List.nil_infix⟩
      have htake := congr_arg (List.take p.length) hEq
      rw [List.take_left' rfl, List.append_assoc, List.take_append, List.take_of_length_le hlp,
        List.take_append, List.take_of_length_le (by omega)] at htake
      exact ⟨l, r.take (p.length - l.length - u.length), by rw [List.append_assoc]; exact htake⟩
    · set k := p.length - l.length
      have hk_le : k ≤ u.length := by omega
      refine ⟨u.take k, u.drop k, (List.take_append_drop k u).symm, ?_, ?_⟩
      · have htake := congr_arg (List.take p.length) hEq
        rw [List.take_left' rfl, List.append_assoc, List.take_append, List.take_of_length_le hlp,
          List.take_append_of_le_length hk_le] at htake
        exact ⟨l, [], by simp [htake]⟩
      · have hdrop := congr_arg (List.drop p.length) hEq
        rw [List.drop_left' rfl, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hlp,
          List.nil_append, List.drop_append_of_le_length hk_le] at hdrop
        exact ⟨[], r, by simpa using hdrop⟩
  · refine ⟨[], u, rfl, List.nil_infix, ?_⟩
    have hdrop := congr_arg (List.drop p.length) hEq
    rw [List.drop_left' rfl, List.append_assoc, List.drop_append_of_le_length (by omega)] at hdrop
    exact ⟨l.drop p.length, r, by rw [List.append_assoc]; exact hdrop⟩

/-- Maximum length of a Thue-Morse factor occurring as a contiguous subword of `w`. -/
private noncomputable def maxTMWord (w : List (Fin 2 × Bool)) : ℕ := by
  classical
  exact ((Finset.range (w.length + 1)).filter
    (fun k => ∃ u : List (Fin 2 × Bool), u.length = k ∧ u <:+: w ∧ IsTMFactor u)).max'
    ⟨0, by simp [isTMFactor_nil]⟩

private lemma le_maxTMWord_iff (w : List (Fin 2 × Bool)) (k : ℕ) :
    k ≤ maxTMWord w ↔ ∃ u : List (Fin 2 × Bool), u.length = k ∧ u <:+: w ∧ IsTMFactor u := by
  classical
  constructor
  · intro hk
    have hmem := Finset.max'_mem ((Finset.range (w.length + 1)).filter
      (fun m => ∃ u : List (Fin 2 × Bool), u.length = m ∧ u <:+: w ∧ IsTMFactor u))
      ⟨0, by simp [isTMFactor_nil]⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem.2 with ⟨u, hulen, huinf, hutm⟩
    have hulen' : u.length = maxTMWord w := hulen
    refine ⟨u.take k, by rw [List.length_take, hulen']; exact Nat.min_eq_left hk, ?_,
      isTMFactor_infix hutm (List.take_prefix k u).isInfix⟩
    exact (List.take_prefix k u).isInfix.trans huinf
  · rintro ⟨u, rfl, huinf, hutm⟩
    apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le huinf.length_le, ⟨u, rfl, huinf, hutm⟩⟩

private lemma maxTMWord_le_iff (w : List (Fin 2 × Bool)) (k : ℕ) :
    maxTMWord w ≤ k ↔ ∀ u : List (Fin 2 × Bool), u <:+: w → IsTMFactor u → u.length ≤ k := by
  constructor
  · intro hle u huinf hutm
    exact le_trans ((le_maxTMWord_iff w u.length).mpr ⟨u, rfl, huinf, hutm⟩) hle
  · intro hall
    have ⟨u, hulen, huinf, hutm⟩ := (le_maxTMWord_iff w (maxTMWord w)).mp le_rfl
    rw [← hulen]
    exact hall u huinf hutm

/-- Our subadditive function `fTM g = maxTMWord (g⁻¹.toWord)` on `F2`. -/
private noncomputable def fTM (g : F2) : ℝ :=
  (maxTMWord g⁻¹.toWord : ℝ)

private lemma fTM_nonneg (g : F2) : 0 ≤ fTM g :=
  Nat.cast_nonneg _

private lemma fTM_subadd (g h : F2) : fTM (g * h) ≤ fTM g + fTM h := by
  dsimp [fTM]
  rw [← Nat.cast_add]
  exact_mod_cast (by
    rw [maxTMWord_le_iff]
    intro u huinf hutm
    rw [mul_inv_rev, FreeGroup.toWord_mul] at huinf
    obtain ⟨p, q, c, hp, hq, hred⟩ :=
      reduce_append_split (L₁ := h⁻¹.toWord) (L₂ := g⁻¹.toWord) FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    rw [hred] at huinf
    obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := infix_append_split huinf
    have h1 : u₁.length ≤ maxTMWord h⁻¹.toWord :=
      (le_maxTMWord_iff _ _).mpr ⟨u₁, rfl, hu₁.trans ⟨[], c, by simp [hp]⟩,
        isTMFactor_infix hutm ⟨[], u₂, by simp⟩⟩
    have h2 : u₂.length ≤ maxTMWord g⁻¹.toWord :=
      (le_maxTMWord_iff _ _).mpr ⟨u₂, rfl, hu₂.trans ⟨FreeGroup.invRev c, [], by simp [hq]⟩,
        isTMFactor_infix hutm ⟨u₁, [], by simp⟩⟩
    rw [List.length_append]
    omega : maxTMWord (g * h)⁻¹.toWord ≤ maxTMWord g⁻¹.toWord + maxTMWord h⁻¹.toWord)

private lemma fTM_list_prod_le (L : List F2) : fTM L.prod ≤ (L.map fTM).sum := by
  induction L with
  | nil =>
      simp only [List.prod_nil, List.map_nil, List.sum_nil, fTM, inv_one, FreeGroup.toWord_one]
      have h0 : maxTMWord [] = 0 :=
        Nat.eq_zero_of_le_zero ((maxTMWord_le_iff [] 0).mpr fun u hu _ => by simpa using hu.length_le)
      simp [h0]
  | cons a L ih =>
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      exact (fTM_subadd a L.prod).trans (add_le_add le_rfl ih)

private lemma not_uniformSublinear_fTM : ¬ OMA.S_mo_211438.UniformSublinear S2 fTM := by
  intro hunif
  obtain ⟨N, hN⟩ := hunif (1 / 2) (by norm_num)
  set M := max N 1
  let w : List F2 :=
    (List.ofFn (fun r : Fin M => if tm r.1 then genB⁻¹ else genA⁻¹)).reverse
  have hw_len : w.length = M := by simp [w]
  have hw_S2 : ∀ g ∈ w, g ∈ S2 := by
    intro g hg
    simp only [w, List.mem_reverse, List.mem_ofFn] at hg
    rcases hg with ⟨r, rfl⟩
    split_ifs <;> simp [S2]
  have hw_inv_toWord : (w.prod)⁻¹.toWord = List.ofFn (fun r : Fin M => tmLetter (tm r.1)) := by
    have hprod : ∀ (L : List Bool),
        ((L.map (fun b => if b then genB⁻¹ else genA⁻¹)).reverse.prod)⁻¹ =
          FreeGroup.mk (L.map tmLetter) := by
      intro L
      induction L with
      | nil => simp [FreeGroup.one_eq_mk]
      | cons b L ih =>
          simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
            mul_inv_rev, ih]
          cases b
          · simp [genA, tmLetter, FreeGroup.of, FreeGroup.mul_mk]
          · simp [genB, tmLetter, FreeGroup.of, FreeGroup.mul_mk]
    have hL : w = ((List.ofFn (fun r : Fin M => tm r.1)).map
        (fun b => if b then genB⁻¹ else genA⁻¹)).reverse := by
      simp [w, List.map_ofFn, Function.comp_def]
    rw [hL, hprod, FreeGroup.toWord_mk]
    have hred : FreeGroup.IsReduced ((List.ofFn (fun r : Fin M => tm r.1)).map tmLetter) := by
      rw [FreeGroup.isReduced_iff_not_step]
      intro L' hstep
      have hnot : ∀ {M' : List (Fin 2 × Bool)}, (∀ p ∈ M', p.2 = true) → ¬ FreeGroup.Red.Step M' L' := by
        intro M' hall hs
        cases hs with
        | @not L₁ L₂ x fl =>
            have h1 := hall (x, fl) (by simp)
            have h2 := hall (x, !fl) (by simp)
            cases fl <;> simp at h1 h2
      exact hnot (fun p hp => by rcases List.mem_map.mp hp with ⟨bt, _, rfl⟩; rfl) hstep
    rw [hred.reduce_eq, List.map_ofFn]
    rfl
  have hf_ge : (M : ℝ) ≤ fTM w.prod := by
    dsimp [fTM]
    rw [hw_inv_toWord]
    exact_mod_cast ((le_maxTMWord_iff _ M).mpr ⟨_, by simp, List.infix_rfl, ⟨0, by simp⟩⟩)
  have hle := hN w (by rw [hw_len]; exact le_max_left N 1) hw_S2
  rw [hw_len] at hle
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N 1
  linarith

/-- Any contiguous subword of `(List.replicate k c).flatten` of length `≥ 3 * c.length` (`c ≠ []`) contains
a cube `c' ++ c' ++ c'` of a cyclic shift `c'` of `c`. -/
private lemma infix_replicate_contains_cube {α : Type*} {cy v : List α} (hc : cy ≠ [])
    {k : ℕ} (hinf : v <:+: (List.replicate k cy).flatten) (hlen : 3 * cy.length ≤ v.length) :
    ∃ c' : List α, c' ≠ [] ∧ (c' ++ c' ++ c') <:+: v := by
  rcases hinf with ⟨l, r, hEq⟩
  have hcl : 0 < cy.length := List.length_pos_of_ne_nil hc
  set r0 := l.length % cy.length
  let c' : List α := cy.drop r0 ++ cy.take r0
  have hc'_len : c'.length = cy.length := by
    dsimp [c']; rw [List.length_append, List.length_drop, List.length_take]; omega
  have hc'_ne : c' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hget_rep : ∀ (m j : ℕ) (hj : j < (List.replicate m cy).flatten.length),
      ((List.replicate m cy).flatten)[j]'hj = cy[j % cy.length]'(Nat.mod_lt j hcl) := by
    intro m
    induction m with
    | zero => intro j hj; simp at hj
    | succ m ihm =>
        intro j hj
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hj, ← List.getElem?_eq_getElem (Nat.mod_lt j hcl),
          List.replicate_succ, List.flatten_cons]
        by_cases hjc : j < cy.length
        · rw [List.getElem?_append_left hjc, Nat.mod_eq_of_lt hjc]
        · rw [List.getElem?_append_right (not_lt.mp hjc)]
          have hj' : j - cy.length < (List.replicate m cy).flatten.length := by
            rw [List.replicate_succ, List.flatten_cons, List.length_append] at hj; omega
          rw [List.getElem?_eq_getElem hj', ihm (j - cy.length) hj',
            ← List.getElem?_eq_getElem (Nat.mod_lt (j - cy.length) hcl)]
          congr 1
          have h1 : j = (j - cy.length) + cy.length := by omega
          conv_rhs => rw [h1, Nat.add_mod_right]
  have hget_c' : ∀ (j : ℕ) (hj : j < c'.length),
      c'[j]'hj = cy[(r0 + j) % cy.length]'(Nat.mod_lt _ hcl) := by
    intro j hj
    have hr0 : r0 < cy.length := Nat.mod_lt l.length hcl
    have hjc : j < cy.length := by omega
    dsimp [c']
    by_cases h1 : j < (cy.drop r0).length
    · rw [List.getElem_append_left h1, List.getElem_drop]
      congr 1
      have : r0 + j < cy.length := by rw [List.length_drop] at h1; omega
      exact (Nat.mod_eq_of_lt this).symm
    · rw [List.getElem_append_right (not_lt.mp h1), List.getElem_take]
      congr 1
      rw [List.length_drop] at h1 ⊢
      have hge : cy.length ≤ r0 + j := by omega
      have hlt : r0 + j < 2 * cy.length := by omega
      have hmod : (r0 + j) % cy.length = r0 + j - cy.length := by
        have hrew : r0 + j = (r0 + j - cy.length) + cy.length := by omega
        conv_lhs => rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨c', hc'_ne, ⟨[], v.drop (3 * cy.length), ?_⟩⟩
  rw [List.nil_append]
  have htake : v.take (3 * cy.length) = c' ++ c' ++ c' := by
    apply List.ext_getElem (by simp [hc'_len, hlen]; omega)
    intro j hj1 hj2
    have hjv : j < v.length := by simp [hlen] at hj1; omega
    have hlv : l.length + j < (List.replicate k cy).flatten.length := by
      rw [← hEq]; simp; omega
    have hvj : v[j]'hjv = ((List.replicate k cy).flatten)[l.length + j]'hlv := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hjv, ← List.getElem?_eq_getElem hlv, ← hEq,
        List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hjv]
    rw [List.getElem_take, hvj, hget_rep]
    have hmod_eq : (l.length + j) % cy.length = (r0 + (j % cy.length)) % cy.length :=
      Nat.add_mod l.length j cy.length
    have hcy_eq : cy[(l.length + j) % cy.length]'(Nat.mod_lt _ hcl) =
        cy[(r0 + (j % cy.length)) % cy.length]'(Nat.mod_lt _ hcl) := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod_eq]
    rw [hcy_eq, ← hget_c' (j % cy.length) (by rw [hc'_len]; exact Nat.mod_lt j hcl)]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by rw [hc'_len]; exact Nat.mod_lt j hcl), ← List.getElem?_eq_getElem hj2]
    by_cases h1 : j < cy.length
    · conv_rhs => rw [List.append_assoc, List.getElem?_append_left (by rw [hc'_len]; exact h1)]
      rw [Nat.mod_eq_of_lt h1]
    · by_cases h2 : j < 2 * cy.length
      · conv_rhs =>
          rw [List.append_assoc, List.getElem?_append_right (by rw [hc'_len]; omega),
            List.getElem?_append_left (by rw [hc'_len]; omega)]
        congr 1
        have hrew : j = (j - cy.length) + cy.length := by omega
        conv_lhs => rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · conv_rhs =>
          rw [List.append_assoc, List.getElem?_append_right (by rw [hc'_len]; omega),
            List.getElem?_append_right (by rw [hc'_len]; omega)]
        congr 1
        have hrew : j = (j - 2 * cy.length) + 2 * cy.length := by omega
        have hlt3 : j < 3 * cy.length := by simp [hc'_len] at hj2; omega
        conv_lhs => rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
  rw [← htake, List.take_append_drop]

/-- Along any cyclic subgroup `⟨g⟩`, `fTM (g ^ k)` is bounded by `5 * g.toWord.length`. -/
private lemma fTM_pow_le (g : F2) (k : ℕ) : fTM (g ^ k) ≤ 5 * (g.toWord.length : ℝ) := by
  dsimp [fTM]
  suffices h : maxTMWord ((g ^ k)⁻¹).toWord ≤ 5 * g.toWord.length by exact_mod_cast h
  rw [maxTMWord_le_iff]
  intro u huinf hutm
  cases k with
  | zero =>
      simp only [pow_zero, inv_one, FreeGroup.toWord_one] at huinf
      have : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero huinf.length_le)
      simp [this]
  | succ k =>
      have hinv_pow : ((g ^ (k + 1))⁻¹).toWord =
          FreeGroup.reduceCyclically.conjugator g⁻¹.toWord ++
          (List.replicate (k + 1) (FreeGroup.reduceCyclically g⁻¹.toWord)).flatten ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator g⁻¹.toWord) := by
        rw [← inv_pow, FreeGroup.toWord_pow, FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
      rw [hinv_pow] at huinf
      set t := FreeGroup.reduceCyclically.conjugator g⁻¹.toWord
      set rc := FreeGroup.reduceCyclically g⁻¹.toWord
      have hlen_g : 2 * t.length + rc.length = g.toWord.length := by
        have h1 := congr_arg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g⁻¹.toWord)
        simp only [List.length_append, FreeGroup.invRev_length] at h1
        change t.length + rc.length + t.length = g⁻¹.toWord.length at h1
        rw [FreeGroup.toWord_inv, FreeGroup.invRev_length] at h1
        omega
      obtain ⟨u12, u3, rfl, hu12, hu3⟩ := infix_append_split huinf
      obtain ⟨u1, u2, rfl, hu1, hu2⟩ := infix_append_split hu12
      have hlen1 : u1.length ≤ t.length := hu1.length_le
      have hlen3 : u3.length ≤ t.length := by
        simpa [FreeGroup.invRev_length] using hu3.length_le
      have hlen2 : u2.length < 3 * rc.length + 1 := by
        by_contra hge
        push Not at hge
        by_cases hrc : rc = []
        · simp [hrc] at hu2
          simp [hu2, hrc] at hge
        · obtain ⟨c', hc'_ne, hcube⟩ := infix_replicate_contains_cube hrc hu2 (by omega)
          have hcube_u : (c' ++ c' ++ c') <:+: (u1 ++ u2 ++ u3) := hcube.trans ⟨u1, u3, rfl⟩
          exact tm_word_no_cube hc'_ne (isTMFactor_infix hutm hcube_u)
      simp only [List.length_append]
      omega

end FreeGroupAndFTM

/-!
## Part 4: Ping-Pong Free Subgroup and Elementary `ℓ²` Kesten Bound on `F2`
-/

section PingPongAndKesten

private lemma reduceCyclically_ne_nil_of_ne_one {z : F2} (hz : z ≠ 1) :
    FreeGroup.reduceCyclically z.toWord ≠ [] := by
  intro hnil
  apply hz
  have h1 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically z.toWord
  rw [hnil, List.append_nil] at h1
  have h2 := congr_arg FreeGroup.mk h1
  rw [FreeGroup.mk_toWord, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel] at h2
  exact h2.symm

/-- Infinite eventually-periodic ray of a non-identity element `z ∈ F2`. -/
private def elemRay (z : F2) (hz : z ≠ 1) (j : ℕ) : Fin 2 × Bool :=
  let t := FreeGroup.reduceCyclically.conjugator z.toWord
  let cy := FreeGroup.reduceCyclically z.toWord
  if h : j < t.length then
    t[j]'h
  else
    cy[(j - t.length) % cy.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hz)))

private def rayPrefix (z : F2) (hz : z ≠ 1) (L : ℕ) : List (Fin 2 × Bool) :=
  List.ofFn (fun j : Fin L => elemRay z hz j.1)

private lemma length_rayPrefix (z : F2) (hz : z ≠ 1) (L : ℕ) :
    (rayPrefix z hz L).length = L := by
  simp [rayPrefix]

private lemma getElem_replicate_flatten {α : Type*} {cy : List α} (hc : cy ≠ []) (m j : ℕ)
    (hj : j < (List.replicate m cy).flatten.length) :
    ((List.replicate m cy).flatten)[j]'hj = cy[j % cy.length]'(Nat.mod_lt j (List.length_pos_of_ne_nil hc)) := by
  induction m generalizing j with
  | zero => simp at hj
  | succ m ih =>
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hj, ← List.getElem?_eq_getElem (Nat.mod_lt j (List.length_pos_of_ne_nil hc)),
        List.replicate_succ, List.flatten_cons]
      by_cases hjc : j < cy.length
      · rw [List.getElem?_append_left hjc, Nat.mod_eq_of_lt hjc]
      · rw [List.getElem?_append_right (not_lt.mp hjc)]
        have hj' : j - cy.length < (List.replicate m cy).flatten.length := by
          rw [List.replicate_succ, List.flatten_cons, List.length_append] at hj; omega
        rw [List.getElem?_eq_getElem hj', ih (j - cy.length) hj',
          ← List.getElem?_eq_getElem (Nat.mod_lt (j - cy.length) (List.length_pos_of_ne_nil hc))]
        congr 1
        have h1 : j = (j - cy.length) + cy.length := by omega
        conv_rhs => rw [h1, Nat.add_mod_right]

/-- For `m ≥ 1` and `L ≤ |t| + m * |c|`, the first `L` letters of `(z ^ m).toWord` equal `rayPrefix z hz L`. -/
private lemma toWord_pow_take_eq_rayPrefix {z : F2} (hz : z ≠ 1) {m L : ℕ} (hm : 1 ≤ m)
    (hL : L ≤ (FreeGroup.reduceCyclically.conjugator z.toWord).length + m * (FreeGroup.reduceCyclically z.toWord).length) :
    (z ^ m).toWord.take L = rayPrefix z hz L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hpow : (z ^ (k + 1)).toWord =
      FreeGroup.reduceCyclically.conjugator z.toWord ++
      (List.replicate (k + 1) (FreeGroup.reduceCyclically z.toWord)).flatten ++
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator z.toWord) := by
    rw [FreeGroup.toWord_pow, FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
  set t := FreeGroup.reduceCyclically.conjugator z.toWord
  set cy := FreeGroup.reduceCyclically z.toWord
  have hc : cy ≠ [] := reduceCyclically_ne_nil_of_ne_one hz
  have hlen_pow : (z ^ (k + 1)).toWord.length =
      t.length + (k + 1) * cy.length + t.length := by
    rw [hpow]; simp [FreeGroup.invRev_length, List.length_flatten, List.map_replicate, List.sum_replicate]; omega
  apply List.ext_getElem
  · rw [List.length_take, length_rayPrefix, hlen_pow]; omega
  · intro j hj1 hj2
    have hjL : j < L := by rw [length_rayPrefix] at hj2; exact hj2
    rw [List.getElem_take]
    simp only [rayPrefix, List.getElem_ofFn, elemRay]
    have hlt_tc : j < (t ++ (List.replicate (k + 1) cy).flatten).length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]; omega
    have hget_pow : (z ^ (k + 1)).toWord[j]'(by rw [hlen_pow]; omega) =
        (t ++ (List.replicate (k + 1) cy).flatten)[j]'hlt_tc := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (by rw [hlen_pow]; omega), ← List.getElem?_eq_getElem hlt_tc,
        hpow, List.getElem?_append_left hlt_tc]
    rw [hget_pow]
    by_cases hjt : j < t.length
    · rw [dif_pos hjt, List.getElem_append_left hjt]
    · rw [dif_neg hjt, List.getElem_append_right (not_lt.mp hjt)]
      exact getElem_replicate_flatten hc (k + 1) (j - t.length) _

/-- Expressing `z ^ r` as a conjugate of the `r * |c|`-block starting at depth `D ≥ |t|` along `elemRay z`. -/
private lemma pow_eq_conj_ray {z : F2} (hz : z ≠ 1) {D r : ℕ}
    (hD : (FreeGroup.reduceCyclically.conjugator z.toWord).length ≤ D) (_hr : 1 ≤ r) :
    z ^ r = FreeGroup.mk (rayPrefix z hz D) *
      FreeGroup.mk (List.ofFn (fun j : Fin (r * (FreeGroup.reduceCyclically z.toWord).length) =>
        elemRay z hz (D + j.1))) *
      (FreeGroup.mk (rayPrefix z hz D))⁻¹ := by
  set t := FreeGroup.reduceCyclically.conjugator z.toWord
  set cy := FreeGroup.reduceCyclically z.toWord
  have hc : cy ≠ [] := reduceCyclically_ne_nil_of_ne_one hz
  have hcl : 0 < cy.length := List.length_pos_of_ne_nil hc
  set k := D - t.length
  let u : List (Fin 2 × Bool) := List.ofFn (fun j : Fin k => cy[j.1 % cy.length]'(Nat.mod_lt _ hcl))
  let w : List (Fin 2 × Bool) :=
    List.ofFn (fun j : Fin (r * cy.length) => elemRay z hz (D + j.1))
  have hray_eq : rayPrefix z hz D = t ++ u := by
    apply List.ext_getElem
    · simp [rayPrefix, u, k]; omega
    · intro j hj1 hj2
      simp only [rayPrefix, List.getElem_ofFn, elemRay]
      by_cases hjt : j < t.length
      · rw [dif_pos hjt, List.getElem_append_left hjt]
      · rw [dif_neg hjt, List.getElem_append_right (not_lt.mp hjt)]
        simp [u]; rfl
  have huw : u ++ w = (List.replicate r cy).flatten ++ u := by
    apply List.ext_getElem
    · simp [u, w, List.length_flatten, List.map_replicate, List.sum_replicate]; omega
    · intro j hj1 hj2
      have hlen_u : u.length = k := by simp [u]
      have hlen_rep : (List.replicate r cy).flatten.length = r * cy.length := by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate]
      have hlhs : (u ++ w)[j]'hj1 = cy[j % cy.length]'(Nat.mod_lt j hcl) := by
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by rw [hlen_u]; exact hjk)]
          simp [u]
        · rw [List.getElem_append_right (by rw [hlen_u]; exact not_lt.mp hjk)]
          simp only [w, List.getElem_ofFn, elemRay]
          have hge : ¬ (D + (j - u.length) < t.length) := by omega
          rw [dif_neg hge]
          congr 1
          have : D + (j - u.length) - t.length = j := by omega
          rw [this]
      have hrhs : ((List.replicate r cy).flatten ++ u)[j]'hj2 = cy[j % cy.length]'(Nat.mod_lt j hcl) := by
        by_cases hjr : j < r * cy.length
        · rw [List.getElem_append_left (by rw [hlen_rep]; exact hjr)]
          exact getElem_replicate_flatten hc r j _
        · rw [List.getElem_append_right (by rw [hlen_rep]; exact not_lt.mp hjr)]
          simp only [u, List.getElem_ofFn]
          congr 1
          have h1 : j = (j - (List.replicate r cy).flatten.length) + r * cy.length := by omega
          conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
      exact hlhs.trans hrhs.symm
  have hmk_uw : FreeGroup.mk u * FreeGroup.mk w = FreeGroup.mk (List.replicate r cy).flatten * FreeGroup.mk u := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk, huw]
  have hmk_rep : FreeGroup.mk (List.replicate r cy).flatten = (FreeGroup.mk cy) ^ r :=
    (FreeGroup.pow_mk r).symm
  have hz_eq : z = FreeGroup.mk t * FreeGroup.mk cy * (FreeGroup.mk t)⁻¹ := by
    have h1 := congr_arg FreeGroup.mk (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically z.toWord)
    rw [FreeGroup.mk_toWord, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at h1
    exact h1.symm
  have hz_pow : z ^ r = FreeGroup.mk t * (FreeGroup.mk cy) ^ r * (FreeGroup.mk t)⁻¹ := by
    conv_lhs => rw [hz_eq]
    rw [conj_pow]
  rw [hray_eq, ← FreeGroup.mul_mk, hz_pow, ← hmk_rep]
  have hconj : FreeGroup.mk w = (FreeGroup.mk u)⁻¹ * FreeGroup.mk (List.replicate r cy).flatten * FreeGroup.mk u := by
    calc FreeGroup.mk w
        = (FreeGroup.mk u)⁻¹ * (FreeGroup.mk u * FreeGroup.mk w) := by group
      _ = (FreeGroup.mk u)⁻¹ * (FreeGroup.mk (List.replicate r cy).flatten * FreeGroup.mk u) := by rw [hmk_uw]
      _ = (FreeGroup.mk u)⁻¹ * FreeGroup.mk (List.replicate r cy).flatten * FreeGroup.mk u := by group
  rw [hconj]
  group

/-- If `rayPrefix x hx L = rayPrefix y hy L` for `L ≥ max |x| |y| + |x| * |y|`, then `x ^ q = y ^ p`. -/
private lemma pow_eq_of_rayPrefix_eq {x y : F2} (hx : x ≠ 1) (hy : y ≠ 1) {L : ℕ}
    (hL : max x.toWord.length y.toWord.length + x.toWord.length * y.toWord.length ≤ L)
    (heq : rayPrefix x hx L = rayPrefix y hy L) :
    x ^ (FreeGroup.reduceCyclically y.toWord).length = y ^ (FreeGroup.reduceCyclically x.toWord).length := by
  set px := (FreeGroup.reduceCyclically x.toWord).length
  set py := (FreeGroup.reduceCyclically y.toWord).length
  have hpx : 1 ≤ px := List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hx)
  have hpy : 1 ≤ py := List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hy)
  have htx_le : (FreeGroup.reduceCyclically.conjugator x.toWord).length ≤ x.toWord.length := by
    have := congr_arg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
    simp only [List.length_append] at this; omega
  have hty_le : (FreeGroup.reduceCyclically.conjugator y.toWord).length ≤ y.toWord.length := by
    have := congr_arg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically y.toWord)
    simp only [List.length_append] at this; omega
  have hpx_le : px ≤ x.toWord.length := by
    have := congr_arg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
    simp only [List.length_append] at this; omega
  have hpy_le : py ≤ y.toWord.length := by
    have := congr_arg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically y.toWord)
    simp only [List.length_append] at this; omega
  set D := max x.toWord.length y.toWord.length
  have hDL : D + px * py ≤ L := by
    have hmul : px * py ≤ x.toWord.length * y.toWord.length := Nat.mul_le_mul hpx_le hpy_le
    omega
  have hray_pt : ∀ j < L, elemRay x hx j = elemRay y hy j := by
    intro j hj
    have h1 := congr_arg (fun l => l[j]?) heq
    simp [rayPrefix, hj] at h1
    exact h1
  have hs_eq : rayPrefix x hx D = rayPrefix y hy D := by
    apply List.ext_getElem (by simp [rayPrefix])
    intro j hj1 hj2
    simp only [rayPrefix, List.getElem_ofFn]
    exact hray_pt j (by simp [rayPrefix] at hj1; omega)
  have hw_eq : List.ofFn (fun j : Fin (py * px) => elemRay x hx (D + j.1)) =
      List.ofFn (fun j : Fin (px * py) => elemRay y hy (D + j.1)) := by
    apply List.ext_getElem (by simp [Nat.mul_comm])
    intro j hj1 hj2
    simp only [List.getElem_ofFn]
    exact hray_pt (D + j) (by simp at hj1; have := Nat.mul_comm py px; omega)
  rw [pow_eq_conj_ray hx (le_trans htx_le (le_max_left _ _)) hpy,
      pow_eq_conj_ray hy (le_trans hty_le (le_max_right _ _)) hpx,
      hs_eq, hw_eq]

private lemma rayPrefix_ne_of_not_comm {x y : F2} (hx : x ≠ 1) (hy : y ≠ 1)
    (hnc : x * y ≠ y * x) {L : ℕ}
    (hL : max x.toWord.length y.toWord.length + x.toWord.length * y.toWord.length ≤ L) :
    rayPrefix x hx L ≠ rayPrefix y hy L := by
  intro heq
  have hpow := pow_eq_of_rayPrefix_eq hx hy hL heq
  set px := (FreeGroup.reduceCyclically x.toWord).length
  have hpx : px ≠ 0 := ne_of_gt (List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hx))
  have hconj : (x * y * x⁻¹) ^ px = y ^ px := by
    rw [conj_pow, ← hpow]
    group
  have heq_y : x * y * x⁻¹ = y := pow_left_injective hpx hconj
  apply hnc
  calc x * y = (x * y * x⁻¹) * x := by group
    _ = y * x := by rw [heq_y]

private lemma rayPrefix_ne_inv {x : F2} (hx : x ≠ 1) {L : ℕ}
    (hL : x.toWord.length + x.toWord.length * x.toWord.length ≤ L) :
    rayPrefix x hx L ≠ rayPrefix x⁻¹ (inv_ne_one.mpr hx) L := by
  intro heq
  have hinv_len : x⁻¹.toWord.length = x.toWord.length := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
  have hL' : max x.toWord.length x⁻¹.toWord.length + x.toWord.length * x⁻¹.toWord.length ≤ L := by
    rw [hinv_len, max_self]; exact hL
  have hpow := pow_eq_of_rayPrefix_eq hx (inv_ne_one.mpr hx) hL' heq
  set p1 := (FreeGroup.reduceCyclically x.toWord).length
  set p2 := (FreeGroup.reduceCyclically x⁻¹.toWord).length
  have hp1 : 0 < p1 := List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hx)
  have hp2 : 0 < p2 := List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one (inv_ne_one.mpr hx))
  have h1 : x ^ (p2 + p1) = 1 ^ (p2 + p1) := by
    rw [one_pow, pow_add, hpow, inv_pow, inv_mul_cancel]
  exact hx (pow_left_injective (by omega) h1)

/-- Single ping-pong step: multiplying `w` (not starting with `rayPrefix b L`) on the left by
`a ^ ma * b ^ (-mb)` produces a word starting with `rayPrefix a L`. -/
private lemma ping_pong_step {a b w : F2} (ha : a ≠ 1) (hb : b ≠ 1) {L ma mb : ℕ}
    (hL1 : 1 ≤ L)
    (hma : 4 * L ≤ ma) (hmb : 4 * L ≤ mb)
    (hray_ab : rayPrefix a⁻¹ (inv_ne_one.mpr ha) L ≠ rayPrefix b⁻¹ (inv_ne_one.mpr hb) L)
    (hw : ¬ (rayPrefix b hb L <+: w.toWord)) :
    rayPrefix a ha L <+: (a ^ ma * (b⁻¹) ^ mb * w).toWord := by
  have ha' : a⁻¹ ≠ 1 := inv_ne_one.mpr ha
  have hb' : b⁻¹ ≠ 1 := inv_ne_one.mpr hb
  have hca : 1 ≤ (FreeGroup.reduceCyclically a.toWord).length :=
    List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one ha)
  have hca' : 1 ≤ (FreeGroup.reduceCyclically a⁻¹.toWord).length :=
    List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one ha')
  have hcb : 1 ≤ (FreeGroup.reduceCyclically b.toWord).length :=
    List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hb)
  have hcb' : 1 ≤ (FreeGroup.reduceCyclically b⁻¹.toWord).length :=
    List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hb')
  have hlen_ge : ∀ (z : F2) (hz : z ≠ 1) (m : ℕ), 1 ≤ m → m ≤ (z ^ m).toWord.length := by
    intro z hz m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [FreeGroup.toWord_pow, FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
    have hcz : 1 ≤ (FreeGroup.reduceCyclically z.toWord).length :=
      List.length_pos_of_ne_nil (reduceCyclically_ne_nil_of_ne_one hz)
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    nlinarith
  -- Step 1: Analyze `(b⁻¹) ^ mb * w`.
  have hbw_pref : rayPrefix b⁻¹ hb' L <+: ((b⁻¹) ^ mb * w).toWord := by
    rw [FreeGroup.toWord_mul]
    obtain ⟨p1, q1, c1, hp1, hq1, hred1⟩ :=
      reduce_append_split (L₁ := ((b⁻¹) ^ mb).toWord) (L₂ := w.toWord)
        FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    rw [hred1]
    have hc1_lt : c1.length < L := by
      by_contra hge
      push Not at hge
      -- `invRev c1` is a prefix of BOTH `w.toWord` AND `invRev ((b⁻¹)^mb).toWord = (b^mb).toWord`!
      have hpre_b : FreeGroup.invRev c1 <+: (b ^ mb).toWord := by
        have h1 : FreeGroup.invRev ((b⁻¹) ^ mb).toWord = (b ^ mb).toWord := by
          rw [← FreeGroup.toWord_inv, inv_pow, inv_inv]
        rw [← h1, hp1, FreeGroup.invRev_append]
        exact ⟨FreeGroup.invRev p1, rfl⟩
      have htake_b : (FreeGroup.invRev c1).take L = rayPrefix b hb L := by
        rcases hpre_b with ⟨r, hr⟩
        have h1 := congr_arg (List.take L) hr
        rw [List.take_append_of_le_length (by rw [FreeGroup.invRev_length]; exact hge)] at h1
        rw [h1, toWord_pow_take_eq_rayPrefix hb (by omega) (by nlinarith)]
      apply hw
      rw [hq1, ← htake_b]
      exact (List.take_prefix L (FreeGroup.invRev c1)).trans ⟨q1, rfl⟩
    have hmb_len : 4 * L ≤ ((b⁻¹) ^ mb).toWord.length := le_trans hmb (hlen_ge b⁻¹ hb' mb (by omega))
    have hp1_len : L ≤ p1.length := by
      have := congr_arg List.length hp1
      rw [List.length_append] at this
      omega
    have htake_p1 : p1.take L = rayPrefix b⁻¹ hb' L := by
      have h1 := congr_arg (List.take L) hp1
      rw [List.take_append_of_le_length hp1_len] at h1
      rw [← h1, toWord_pow_take_eq_rayPrefix hb' (by omega) (by nlinarith)]
    rw [← htake_p1]
    exact (List.take_prefix L p1).trans ⟨q1, rfl⟩
  -- Step 2: Analyze `a ^ ma * ((b⁻¹) ^ mb * w)`.
  rw [mul_assoc, FreeGroup.toWord_mul]
  obtain ⟨p2, q2, c2, hp2, hq2, hred2⟩ :=
    reduce_append_split (L₁ := (a ^ ma).toWord) (L₂ := ((b⁻¹) ^ mb * w).toWord)
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  rw [hred2]
  have hc2_lt : c2.length < L := by
    by_contra hge
    push Not at hge
    have hpre_a' : FreeGroup.invRev c2 <+: (a⁻¹ ^ ma).toWord := by
      have h1 : FreeGroup.invRev (a ^ ma).toWord = (a⁻¹ ^ ma).toWord := by
        rw [← FreeGroup.toWord_inv, inv_pow]
      rw [← h1, hp2, FreeGroup.invRev_append]
      exact ⟨FreeGroup.invRev p2, rfl⟩
    have htake_a' : (FreeGroup.invRev c2).take L = rayPrefix a⁻¹ ha' L := by
      rcases hpre_a' with ⟨r, hr⟩
      have h1 := congr_arg (List.take L) hr
      rw [List.take_append_of_le_length (by rw [FreeGroup.invRev_length]; exact hge)] at h1
      rw [h1, toWord_pow_take_eq_rayPrefix ha' (by omega) (by nlinarith)]
    have htake_b' : (FreeGroup.invRev c2).take L = rayPrefix b⁻¹ hb' L := by
      rcases hbw_pref with ⟨r1, hr1⟩
      have h1 := congr_arg (List.take L) (hq2.symm.trans hr1.symm)
      rw [List.take_append_of_le_length (by rw [FreeGroup.invRev_length]; exact hge)] at h1
      rw [List.take_append_of_le_length (by rw [length_rayPrefix])] at h1
      rw [List.take_of_length_le (l := rayPrefix b⁻¹ hb' L) (by rw [length_rayPrefix])] at h1
      exact h1
    exact hray_ab (htake_a'.symm.trans htake_b')
  have hma_len : 4 * L ≤ (a ^ ma).toWord.length := le_trans hma (hlen_ge a ha ma (by omega))
  have hp2_len : L ≤ p2.length := by
    have := congr_arg List.length hp2
    rw [List.length_append] at this
    omega
  have htake_p2 : p2.take L = rayPrefix a ha L := by
    have h1 := congr_arg (List.take L) hp2
    rw [List.take_append_of_le_length hp2_len] at h1
    rw [← h1, toWord_pow_take_eq_rayPrefix ha (by omega) (by nlinarith)]
  rw [← htake_p2]
  exact (List.take_prefix L p2).trans ⟨q2, rfl⟩

/-- Given two non-commuting elements `h₁, h₂ ∈ F2`, there exists `N ≥ 1` such that
`U = h₁^(6N) * (h₂^(6N))⁻¹` and `V = (h₁*h₂)^(3N) * ((h₁^2*h₂)^(2N))⁻¹` freely generate `F2`. -/
private lemma exists_ping_pong_free {h₁ h₂ : F2} (hnc : h₁ * h₂ ≠ h₂ * h₁) :
    ∃ N : ℕ, 1 ≤ N ∧
      let U : F2 := h₁ ^ (6 * N) * (h₂ ^ (6 * N))⁻¹
      let V : F2 := (h₁ * h₂) ^ (3 * N) * ((h₁ ^ 2 * h₂) ^ (2 * N))⁻¹
      Function.Injective (FreeGroup.lift (fun i : Fin 2 => if i = 0 then U else V)) := by
  let x1 : F2 := h₁
  let x2 : F2 := h₂
  let x3 : F2 := h₁ * h₂
  let x4 : F2 := h₁ ^ 2 * h₂
  have hx1 : x1 ≠ 1 := fun h => hnc (by simp [x1] at h; simp [h])
  have hx2 : x2 ≠ 1 := fun h => hnc (by simp [x2] at h; simp [h])
  have hx3 : x3 ≠ 1 := fun h => hnc (by
    have : h₂ = h₁⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [this]; group)
  have hx4 : x4 ≠ 1 := fun h => hnc (by
    have : h₂ = (h₁ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [this, pow_two]; group)
  -- Verify all 6 pairs among `x1, x2, x3, x4` are non-commuting!
  have hnc12 : x1 * x2 ≠ x2 * x1 := hnc
  have hnc13 : x1 * x3 ≠ x3 * x1 := fun h => hnc (by
    dsimp [x1, x3] at h
    exact mul_left_cancel (by rw [mul_assoc] at h; exact h))
  have hnc14 : x1 * x4 ≠ x4 * x1 := fun h => hnc (by
    dsimp [x1, x4] at h
    have h1 : h₁ ^ 2 * (h₁ * h₂) = h₁ ^ 2 * (h₂ * h₁) := by
      calc h₁ ^ 2 * (h₁ * h₂) = h₁ * (h₁ ^ 2 * h₂) := by group
        _ = (h₁ ^ 2 * h₂) * h₁ := h
        _ = h₁ ^ 2 * (h₂ * h₁) := by group
    exact mul_left_cancel h1)
  have hnc23 : x2 * x3 ≠ x3 * x2 := fun h => hnc (by
    dsimp [x2, x3] at h
    exact (mul_right_cancel (by rw [mul_assoc]; exact h)).symm)
  have hnc24 : x2 * x4 ≠ x4 * x2 := fun h => hnc (by
    dsimp [x2, x4] at h
    have hsq : h₂ * h₁ ^ 2 = h₁ ^ 2 * h₂ :=
      mul_right_cancel (by calc (h₂ * h₁ ^ 2) * h₂ = h₂ * (h₁ ^ 2 * h₂) := by group
        _ = (h₁ ^ 2 * h₂) * h₂ := h
        _ = (h₁ ^ 2 * h₂) * h₂ := rfl)
    have hconj : (h₂ * h₁ * h₂⁻¹) ^ 2 = h₁ ^ 2 := by
      rw [conj_pow, hsq]; group
    have heq : h₂ * h₁ * h₂⁻¹ = h₁ := pow_left_injective (by norm_num) hconj
    exact (calc h₁ * h₂ = (h₂ * h₁ * h₂⁻¹) * h₂ := by rw [heq]
      _ = h₂ * h₁ := by group))
  have hnc34 : x3 * x4 ≠ x4 * x3 := fun h => hnc (by
    dsimp [x3, x4] at h
    have h1 : h₁ * (h₂ * h₁ ^ 2) * h₂ = h₁ * (h₁ * h₂ * h₁) * h₂ := by
      calc h₁ * (h₂ * h₁ ^ 2) * h₂ = (h₁ * h₂) * (h₁ ^ 2 * h₂) := by group
        _ = (h₁ ^ 2 * h₂) * (h₁ * h₂) := h
        _ = h₁ * (h₁ * h₂ * h₁) * h₂ := by rw [pow_two]; group
    have h2 : h₂ * h₁ ^ 2 = h₁ * h₂ * h₁ := mul_left_cancel (mul_right_cancel h1)
    have h3 : (h₂ * h₁) * h₁ = (h₁ * h₂) * h₁ := by rw [mul_assoc, ← pow_two]; exact h2
    exact (mul_right_cancel h3).symm)
  -- Pick `L` large enough that all 8 rays `x_i^{±∞}` are pairwise distinct before index `L`.
  set Mlen := max (max x1.toWord.length x2.toWord.length) (max x3.toWord.length x4.toWord.length)
  set L := Mlen + Mlen * Mlen + 1
  have hL1 : 1 ≤ L := by omega
  have hlen_le : ∀ {z : F2}, z.toWord.length ≤ Mlen → ∀ {w : F2}, w.toWord.length ≤ Mlen →
      max z.toWord.length w.toWord.length + z.toWord.length * w.toWord.length ≤ L := by
    intro z hz w hw
    have h1 : max z.toWord.length w.toWord.length ≤ Mlen := max_le hz hw
    have h2 : z.toWord.length * w.toWord.length ≤ Mlen * Mlen := Nat.mul_le_mul hz hw
    omega
  have hl1 : x1.toWord.length ≤ Mlen := le_trans (le_max_left _ _) (le_max_left _ _)
  have hl2 : x2.toWord.length ≤ Mlen := le_trans (le_max_right _ _) (le_max_left _ _)
  have hl3 : x3.toWord.length ≤ Mlen := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl4 : x4.toWord.length ≤ Mlen := le_trans (le_max_right _ _) (le_max_right _ _)
  have hinv_len : ∀ z : F2, z⁻¹.toWord.length = z.toWord.length := fun z => by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
  have hnc_inv : ∀ {a b : F2}, a * b ≠ b * a → a⁻¹ * b⁻¹ ≠ b⁻¹ * a⁻¹ := by
    intro a b h heq
    apply h
    have := congr_arg Inv.inv heq
    simpa [mul_inv_rev] using this.symm
  set N := 2 * L + 1
  refine ⟨N, by omega, ?_⟩
  let U : F2 := x1 ^ (6 * N) * (x2 ^ (6 * N))⁻¹
  let V : F2 := x3 ^ (3 * N) * (x4 ^ (2 * N))⁻¹
  let φ : F2 →* F2 := FreeGroup.lift (fun i : Fin 2 => if i = 0 then U else V)
  -- Helper: assign each letter `(i, b) : Fin 2 × Bool` to its target ray prefix.
  let prefOf : Fin 2 × Bool → List (Fin 2 × Bool) := fun lb =>
    if lb.1 = 0 then (if lb.2 then rayPrefix x1 hx1 L else rayPrefix x2 hx2 L)
    else (if lb.2 then rayPrefix x3 hx3 L else rayPrefix x4 hx4 L)
  have hpref_ne : ∀ {lb1 lb2 : Fin 2 × Bool}, lb1 ≠ lb2 → prefOf lb1 ≠ prefOf lb2 := by
    rintro ⟨i1, b1⟩ ⟨i2, b2⟩ hne
    fin_cases i1 <;> cases b1 <;> fin_cases i2 <;> cases b2 <;> simp [prefOf] at hne ⊢
    · exact (rayPrefix_ne_of_not_comm hx1 hx2 hnc12 (hlen_le hl1 hl2)).symm
    · exact rayPrefix_ne_of_not_comm hx2 hx4 hnc24 (hlen_le hl2 hl4)
    · exact rayPrefix_ne_of_not_comm hx2 hx3 hnc23 (hlen_le hl2 hl3)
    · exact rayPrefix_ne_of_not_comm hx1 hx2 hnc12 (hlen_le hl1 hl2)
    · exact rayPrefix_ne_of_not_comm hx1 hx4 hnc14 (hlen_le hl1 hl4)
    · exact rayPrefix_ne_of_not_comm hx1 hx3 hnc13 (hlen_le hl1 hl3)
    · exact (rayPrefix_ne_of_not_comm hx2 hx4 hnc24 (hlen_le hl2 hl4)).symm
    · exact (rayPrefix_ne_of_not_comm hx1 hx4 hnc14 (hlen_le hl1 hl4)).symm
    · exact (rayPrefix_ne_of_not_comm hx3 hx4 hnc34 (hlen_le hl3 hl4)).symm
    · exact (rayPrefix_ne_of_not_comm hx2 hx3 hnc23 (hlen_le hl2 hl3)).symm
    · exact (rayPrefix_ne_of_not_comm hx1 hx3 hnc13 (hlen_le hl1 hl3)).symm
    · exact rayPrefix_ne_of_not_comm hx3 hx4 hnc34 (hlen_le hl3 hl4)
  have hpref_len : ∀ lb : Fin 2 × Bool, (prefOf lb).length = L := by
    rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [prefOf, length_rayPrefix]
  -- Apply `ping_pong_step` for any letter `lb` acting on `w` outside `prefOf (lb.1, !lb.2)`.
  have hstep_lb : ∀ (lb : Fin 2 × Bool) (w : F2),
      ¬ (prefOf (lb.1, !lb.2) <+: w.toWord) →
      prefOf lb <+: (φ (FreeGroup.mk [lb]) * w).toWord := by
    rintro ⟨i, b⟩ w hw
    fin_cases i <;> cases b <;> dsimp only at hw ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hw ⊢
    · -- `(0, false)` -> `U⁻¹ = x2^(6N) * (x1⁻¹)^(6N)`
      have hUinv : φ (FreeGroup.mk [(0, false)]) = x2 ^ (6 * N) * (x1⁻¹) ^ (6 * N) := by
        have hmk : FreeGroup.mk [(0, false)] = (FreeGroup.of (0 : Fin 2))⁻¹ := rfl
        rw [hmk, map_inv, FreeGroup.lift_apply_of]; simp [U, mul_inv_rev, inv_pow]
      rw [hUinv]
      exact ping_pong_step hx2 hx1 hL1 (by omega) (by omega)
        ((rayPrefix_ne_of_not_comm (inv_ne_one.mpr hx1) (inv_ne_one.mpr hx2) (hnc_inv hnc12)
          (by rw [hinv_len, hinv_len]; exact hlen_le hl1 hl2)).symm) hw
    · -- `(0, true)` -> `U = x1^(6N) * (x2⁻¹)^(6N)`
      have hU : φ (FreeGroup.mk [(0, true)]) = x1 ^ (6 * N) * (x2⁻¹) ^ (6 * N) := by
        have hmk : FreeGroup.mk [(0, true)] = FreeGroup.of (0 : Fin 2) := rfl
        rw [hmk, FreeGroup.lift_apply_of]; simp [U, inv_pow]
      rw [hU]
      exact ping_pong_step hx1 hx2 hL1 (by omega) (by omega)
        (rayPrefix_ne_of_not_comm (inv_ne_one.mpr hx1) (inv_ne_one.mpr hx2) (hnc_inv hnc12)
          (by rw [hinv_len, hinv_len]; exact hlen_le hl1 hl2)) hw
    · -- `(1, false)` -> `V⁻¹ = x4^(2N) * (x3⁻¹)^(3N)`
      have hVinv : φ (FreeGroup.mk [(1, false)]) = x4 ^ (2 * N) * (x3⁻¹) ^ (3 * N) := by
        have hmk : FreeGroup.mk [(1, false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
        rw [hmk, map_inv, FreeGroup.lift_apply_of]; simp [V, mul_inv_rev, inv_pow]
      rw [hVinv]
      exact ping_pong_step hx4 hx3 hL1 (by omega) (by omega)
        ((rayPrefix_ne_of_not_comm (inv_ne_one.mpr hx3) (inv_ne_one.mpr hx4) (hnc_inv hnc34)
          (by rw [hinv_len, hinv_len]; exact hlen_le hl3 hl4)).symm) hw
    · -- `(1, true)` -> `V = x3^(3N) * (x4⁻¹)^(2N)`
      have hV : φ (FreeGroup.mk [(1, true)]) = x3 ^ (3 * N) * (x4⁻¹) ^ (2 * N) := by
        have hmk : FreeGroup.mk [(1, true)] = FreeGroup.of (1 : Fin 2) := rfl
        rw [hmk, FreeGroup.lift_apply_of]; simp [V, inv_pow]
      rw [hV]
      exact ping_pong_step hx3 hx4 hL1 (by omega) (by omega)
        (rayPrefix_ne_of_not_comm (inv_ne_one.mpr hx3) (inv_ne_one.mpr hx4) (hnc_inv hnc34)
          (by rw [hinv_len, hinv_len]; exact hlen_le hl3 hl4)) hw
  -- Induction on nonempty reduced word `L0`: `prefOf (head L0) <+: (φ (mk L0)).toWord`.
  have hping : ∀ (L0 : List (Fin 2 × Bool)) (a : Fin 2 × Bool),
      FreeGroup.IsReduced (a :: L0) → prefOf a <+: (φ (FreeGroup.mk (a :: L0))).toWord := by
    intro L0
    induction L0 with
    | nil =>
        intro a _
        have h1 : φ (FreeGroup.mk [a]) = φ (FreeGroup.mk [a]) * 1 := (mul_one _).symm
        rw [h1]
        apply hstep_lb a 1
        intro hpre
        have hlen := hpre.length_le
        rw [FreeGroup.toWord_one, List.length_nil, hpref_len] at hlen
        omega
    | cons b rest ih =>
        intro a hred
        have hred' : FreeGroup.IsReduced (b :: rest) := isReduced_of_subword hred ⟨[a], [], by simp⟩
        have ihb := ih b hred'
        have hne : b ≠ (a.1, !a.2) := by
          intro heq
          have hch := (FreeGroup.isReduced_cons_cons.mp hred).1
          rw [heq] at hch
          cases ha2 : a.2 <;> simp [ha2] at hch
        have hnot : ¬ (prefOf (a.1, !a.2) <+: (φ (FreeGroup.mk (b :: rest))).toWord) := by
          intro hpre
          have heq_p : prefOf (a.1, !a.2) = prefOf b := by
            have ht1 : (φ (FreeGroup.mk (b :: rest))).toWord.take L = prefOf (a.1, !a.2) := by
              rcases hpre with ⟨r, hr⟩
              rw [← hr, List.take_append_of_le_length (by rw [hpref_len]), List.take_of_length_le (by rw [hpref_len])]
            have ht2 : (φ (FreeGroup.mk (b :: rest))).toWord.take L = prefOf b := by
              rcases ihb with ⟨r, hr⟩
              rw [← hr, List.take_append_of_le_length (by rw [hpref_len]), List.take_of_length_le (by rw [hpref_len])]
            exact ht1.symm.trans ht2
          exact hpref_ne hne heq_p.symm
        have hsplit : FreeGroup.mk (a :: b :: rest) = FreeGroup.mk [a] * FreeGroup.mk (b :: rest) := by
          rw [FreeGroup.mul_mk]; rfl
        rw [hsplit, map_mul]
        exact hstep_lb a _ hnot
  -- Conclude injectivity from trivial kernel!
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  have hred := FreeGroup.isReduced_toWord (x := w)
  cases htw : w.toWord with
  | nil => exact hne (FreeGroup.toWord_eq_nil_iff.mp htw)
  | cons a rest =>
      rw [htw] at hred
      have hpre := hping rest a hred
      have hmk : FreeGroup.mk (a :: rest) = w := by rw [← htw, FreeGroup.mk_toWord]
      rw [hmk, hw, FreeGroup.toWord_one] at hpre
      have hlen := hpre.length_le
      rw [List.length_nil, hpref_len] at hlen
      omega

/-- Elementary finite `ℓ²` squared norm of a finitely supported function `φ : F2 →₀ ℝ`. -/
private noncomputable def l2sq (φ : F2 →₀ ℝ) : ℝ :=
  ∑ x ∈ φ.support, (φ x) ^ 2

private lemma l2sq_nonneg (φ : F2 →₀ ℝ) : 0 ≤ l2sq φ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma sq_le_l2sq (φ : F2 →₀ ℝ) (x : F2) : (φ x) ^ 2 ≤ l2sq φ := by
  by_cases hx : x ∈ φ.support
  · exact Finset.single_le_sum (f := fun y => (φ y) ^ 2) (fun _ _ => sq_nonneg _) hx
  · rw [Finsupp.notMem_support_iff.mp hx, zero_pow two_ne_zero]
    exact l2sq_nonneg φ

/-- Inner product `∑ x, φ x * φ (x * s)` for finitely supported `φ`. -/
private noncomputable def shiftInner (φ : F2 →₀ ℝ) (s : F2) : ℝ :=
  ∑ x ∈ φ.support, φ x * φ (x * s)

private lemma shiftInner_le_l2sq (φ : F2 →₀ ℝ) (s : F2) : shiftInner φ s ≤ l2sq φ := by
  classical
  let T : Finset F2 := φ.support ∪ φ.support.image (· * s⁻¹)
  have h1 : shiftInner φ s = ∑ x ∈ T, φ x * φ (x * s) := by
    dsimp [shiftInner]
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  have h2 : ∑ x ∈ T, (φ x) ^ 2 = l2sq φ := by
    dsimp [l2sq]
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_pow two_ne_zero]
  have h3 : ∑ x ∈ T, (φ (x * s)) ^ 2 = l2sq φ := by
    dsimp [l2sq]
    have hbij : ∑ x ∈ φ.support.image (· * s⁻¹), (φ (x * s)) ^ 2 = ∑ y ∈ φ.support, (φ y) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab => mul_right_cancel hab)]
      refine Finset.sum_congr rfl (fun y _ => by simp)
    rw [← hbij]
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hx
    have hnot : x * s ∉ φ.support := fun hm =>
      hx (Finset.mem_image.mpr ⟨x * s, hm, by simp⟩)
    rw [Finsupp.notMem_support_iff.mp hnot, zero_pow two_ne_zero]
  have hamgm : ∑ x ∈ T, φ x * φ (x * s) ≤ ∑ x ∈ T, ((φ x) ^ 2 / 2 + (φ (x * s)) ^ 2 / 2) :=
    Finset.sum_le_sum (fun x _ => by nlinarith [sq_nonneg (φ x - φ (x * s))])
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h2, h3] at hamgm
  linarith

/-- Oriented-tree AM-GM Kesten bound on `F2`: `∑ s ∈ S2, shiftInner ψ s ≤ 2 * √3 * l2sq ψ`. -/
private lemma kesten_freeGroup (ψ : F2 →₀ ℝ) :
    ∑ s ∈ S2, shiftInner ψ s ≤ 2 * Real.sqrt 3 * l2sq ψ := by
  classical
  have hS2_mem : ∀ s : F2, s ∈ S2 ↔ ∃ a : Fin 2 × Bool, s = FreeGroup.mk [a] := by
    intro s
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, genA, genB]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(0, true), rfl⟩
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(1, true), rfl⟩
      · exact ⟨(1, false), rfl⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      fin_cases i <;> cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  have hS2_card : S2.card = 4 := by
    have h1 : genA ≠ genA⁻¹ := by
      intro h; have := congr_arg FreeGroup.toWord h; simp [genA, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    have h2 : genA ≠ genB := fun h => by
      have := FreeGroup.of_injective h; norm_num at this
    have h3 : genA ≠ genB⁻¹ := by
      intro h; have := congr_arg FreeGroup.toWord h; simp [genA, genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    have h4 : genA⁻¹ ≠ genB := by
      intro h; have := congr_arg FreeGroup.toWord h; simp [genA, genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    have h5 : genA⁻¹ ≠ genB⁻¹ := fun h => h2 (inv_injective h)
    have h6 : genB ≠ genB⁻¹ := by
      intro h; have := congr_arg FreeGroup.toWord h; simp [genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    simp [S2, h1, h2, h3, h4, h5, h6]
  have hS2_toWord : ∀ s ∈ S2, ∃ a : Fin 2 × Bool, s.toWord = [a] := by
    intro s hs
    rcases (hS2_mem s).mp hs with ⟨a, rfl⟩
    exact ⟨a, by rw [FreeGroup.toWord_mk, FreeGroup.reduce_singleton]⟩
  -- For any `x : F2` and `s ∈ S2`, `(x * s).toWord.length` is either `|x| + 1` or `|x| - 1`.
  have hstep_len : ∀ (x : F2) (s : F2), s ∈ S2 →
      (x * s).toWord.length = x.toWord.length + 1 ∨ (x * s).toWord.length + 1 = x.toWord.length := by
    intro x s hs
    obtain ⟨b, hb⟩ := hS2_toWord s hs
    rw [FreeGroup.toWord_mul, hb]
    cases hx : x.toWord using List.reverseRecOn with
    | nil => left; simp
    | append_singleton pre a =>
        have hred_x : FreeGroup.IsReduced (pre ++ [a]) := by rw [← hx]; exact FreeGroup.isReduced_toWord
        have hred_pre : FreeGroup.IsReduced pre := isReduced_of_subword hred_x ⟨[], [a], by simp⟩
        by_cases hcan : a.1 = b.1 ∧ a.2 = !b.2
        · right
          rcases a with ⟨xa, ba⟩
          rcases b with ⟨xb, bb⟩
          dsimp only at hcan
          rcases hcan with ⟨rfl, rfl⟩
          have hstep : FreeGroup.Red.Step (pre ++ [(xa, !bb)] ++ [(xa, bb)]) (pre ++ []) := by
            simpa [List.append_assoc] using (FreeGroup.Red.Step.not_rev (L₁ := pre) (L₂ := []) (x := xa) (b := bb))
          rw [FreeGroup.reduce.Step.eq hstep, List.append_nil, hred_pre.reduce_eq]
          simp
        · left
          have hred_all : FreeGroup.IsReduced ((pre ++ [a]) ++ [b]) := by
            have hch : FreeGroup.IsReduced ([a] ++ [b]) := by
              rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
              exact ⟨fun heq => by cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all, FreeGroup.IsReduced.singleton⟩
            simpa [List.append_assoc] using
              FreeGroup.IsReduced.append_overlap hred_x hch (by simp)
          rw [hred_all.reduce_eq]
          simp
  let isChild : F2 → F2 → Bool := fun x s => decide (x.toWord.length < (x * s).toWord.length)
  have hisChild_flip : ∀ (x : F2) (s : F2), s ∈ S2 → isChild (x * s) s⁻¹ = !(isChild x s) := by
    intro x s hs
    dsimp [isChild]
    rw [mul_inv_cancel_right]
    rcases hstep_len x s hs with h | h
    · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  -- Count parents of `x`: `0` if `x = 1`, `1` if `x ≠ 1`!
  have hparent_card : ∀ x : F2,
      (S2.filter (fun s => isChild x s = false)).card = if x = 1 then 0 else 1 := by
    intro x
    cases hx : x.toWord using List.reverseRecOn with
    | nil =>
        have hx1 : x = 1 := FreeGroup.toWord_eq_nil_iff.mp hx
        rw [if_pos hx1]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs
        dsimp [isChild]
        rcases hS2_toWord s hs with ⟨a, ha⟩
        simp [hx1, ha]
    | append_singleton pre a =>
        have hx_ne : x ≠ 1 := fun h => by rw [h, FreeGroup.toWord_one] at hx; simp at hx
        rw [if_neg hx_ne]
        let sPar : F2 := FreeGroup.mk [(a.1, !a.2)]
        have hsPar_mem : sPar ∈ S2 := (hS2_mem sPar).mpr ⟨(a.1, !a.2), rfl⟩
        have hfilt : S2.filter (fun s => isChild x s = false) = {sPar} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hs, hfalse⟩
            obtain ⟨b, hb⟩ := hS2_toWord s hs
            have hnot_lt : ¬ (x.toWord.length < (x * s).toWord.length) := by
              simpa [isChild] using hfalse
            by_contra hne
            have hnot_can : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := by
              rintro ⟨h1, h2⟩
              apply hne
              have hba : b = (a.1, !a.2) :=
                Prod.ext h1.symm (by cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all)
              rw [← FreeGroup.mk_toWord (x := s), hb, hba]
            have hred_x : FreeGroup.IsReduced (pre ++ [a]) := by rw [← hx]; exact FreeGroup.isReduced_toWord
            have hred_all : FreeGroup.IsReduced ((pre ++ [a]) ++ [b]) := by
              have hch : FreeGroup.IsReduced ([a] ++ [b]) := by
                rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
                exact ⟨fun heq => by cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all, FreeGroup.IsReduced.singleton⟩
              simpa [List.append_assoc] using FreeGroup.IsReduced.append_overlap hred_x hch (by simp)
            have hlen_gt : (x * s).toWord.length = x.toWord.length + 1 := by
              rw [FreeGroup.toWord_mul, hx, hb, hred_all.reduce_eq]; simp
            omega
          · rintro rfl
            refine ⟨hsPar_mem, ?_⟩
            dsimp [isChild]
            have hred_x : FreeGroup.IsReduced (pre ++ [a]) := by rw [← hx]; exact FreeGroup.isReduced_toWord
            have hred_pre : FreeGroup.IsReduced pre := isReduced_of_subword hred_x ⟨[], [a], by simp⟩
            have hlen_dec : (x * sPar).toWord.length = pre.length := by
              rw [FreeGroup.toWord_mul, hx, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
              have hstep : FreeGroup.Red.Step (pre ++ [a] ++ [(a.1, !a.2)]) (pre ++ []) := by
                rcases a with ⟨xa, ba⟩
                simpa [List.append_assoc] using (FreeGroup.Red.Step.not_rev (L₁ := pre) (L₂ := []) (x := xa) (b := !ba))
              rw [FreeGroup.reduce.Step.eq hstep, List.append_nil, hred_pre.reduce_eq]
            rw [hlen_dec, hx]
            simp
        rw [hfilt, Finset.card_singleton]
  -- Finite domain `T` containing `ψ.support` and all its `S2`-neighbors.
  let T : Finset F2 := ψ.support ∪ S2.biUnion (fun s => ψ.support.image (· * s))
  have hsub_T : ψ.support ⊆ T := Finset.subset_union_left
  have hshift_T : ∀ s ∈ S2, ∀ y ∈ ψ.support, y * s⁻¹ ∈ T := by
    intro s hs y hy
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s⁻¹, ?_, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
    exact generates_S2.1 s hs
  have hLHS : ∑ s ∈ S2, shiftInner ψ s = ∑ s ∈ S2, ∑ x ∈ T, ψ x * ψ (x * s) := by
    refine Finset.sum_congr rfl (fun s _ => ?_)
    dsimp [shiftInner]
    apply Finset.sum_subset hsub_T
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  let wgt : Bool → ℝ := fun b => if b then 1 / (2 * Real.sqrt 3) else Real.sqrt 3 / 2
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hamgm : ∀ (u v : ℝ) (b : Bool), u * v ≤ wgt b * u ^ 2 + wgt (!b) * v ^ 2 := by
    intro u v b
    have hmul_pos : 0 < 2 * Real.sqrt 3 := by positivity
    cases b
    · dsimp [wgt]
      have h1 : 0 ≤ (Real.sqrt 3 * u - v) ^ 2 := sq_nonneg _
      have h2 : 2 * Real.sqrt 3 * (u * v) ≤ 2 * Real.sqrt 3 * (Real.sqrt 3 / 2 * u ^ 2 + 1 / (2 * Real.sqrt 3) * v ^ 2) := by
        have hrhs : 2 * Real.sqrt 3 * (Real.sqrt 3 / 2 * u ^ 2 + 1 / (2 * Real.sqrt 3) * v ^ 2) =
            3 * u ^ 2 + v ^ 2 := by
          field_simp [ne_of_gt hsqrt3_pos]; nlinarith [hsqrt3_sq]
        rw [hrhs]; nlinarith [h1, hsqrt3_sq]
      exact le_of_mul_le_mul_left h2 hmul_pos
    · dsimp [wgt]
      have h1 : 0 ≤ (u - Real.sqrt 3 * v) ^ 2 := sq_nonneg _
      have h2 : 2 * Real.sqrt 3 * (u * v) ≤ 2 * Real.sqrt 3 * (1 / (2 * Real.sqrt 3) * u ^ 2 + Real.sqrt 3 / 2 * v ^ 2) := by
        have hrhs : 2 * Real.sqrt 3 * (1 / (2 * Real.sqrt 3) * u ^ 2 + Real.sqrt 3 / 2 * v ^ 2) =
            u ^ 2 + 3 * v ^ 2 := by
          field_simp [ne_of_gt hsqrt3_pos]; nlinarith [hsqrt3_sq]
        rw [hrhs]; nlinarith [h1, hsqrt3_sq]
      exact le_of_mul_le_mul_left h2 hmul_pos
  have hsum_le : ∑ s ∈ S2, ∑ x ∈ T, ψ x * ψ (x * s) ≤
      (∑ s ∈ S2, ∑ x ∈ T, wgt (isChild x s) * (ψ x) ^ 2) +
      (∑ s ∈ S2, ∑ x ∈ T, wgt (!(isChild x s)) * (ψ (x * s)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x _ => hamgm (ψ x) (ψ (x * s)) (isChild x s))
  -- Simplify first double sum to `ψ.support`.
  have hpart1 : ∑ s ∈ S2, ∑ x ∈ T, wgt (isChild x s) * (ψ x) ^ 2 =
      ∑ y ∈ ψ.support, (∑ s ∈ S2, wgt (isChild y s)) * (ψ y) ^ 2 := by
    rw [Finset.sum_comm]
    have h1 : ∑ x ∈ T, ∑ s ∈ S2, wgt (isChild x s) * (ψ x) ^ 2 =
        ∑ y ∈ ψ.support, ∑ s ∈ S2, wgt (isChild y s) * (ψ y) ^ 2 := by
      symm
      apply Finset.sum_subset hsub_T
      intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx]
    rw [h1]
    refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
  -- Reindex second double sum via `y = x * s`, `s ↦ s⁻¹`.
  have hpart2 : ∑ s ∈ S2, ∑ x ∈ T, wgt (!(isChild x s)) * (ψ (x * s)) ^ 2 =
      ∑ y ∈ ψ.support, (∑ s ∈ S2, wgt (isChild y s)) * (ψ y) ^ 2 := by
    have hinner : ∀ s ∈ S2, ∑ x ∈ T, wgt (!(isChild x s)) * (ψ (x * s)) ^ 2 =
        ∑ y ∈ ψ.support, wgt (isChild y s⁻¹) * (ψ y) ^ 2 := by
      intro s hs
      have hsub_img : ψ.support.image (· * s⁻¹) ⊆ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact hshift_T s hs y hy
      have h1 : ∑ x ∈ T, wgt (!(isChild x s)) * (ψ (x * s)) ^ 2 =
          ∑ x ∈ ψ.support.image (· * s⁻¹), wgt (!(isChild x s)) * (ψ (x * s)) ^ 2 := by
        symm
        apply Finset.sum_subset hsub_img
        intro x _ hx
        have hnot : x * s ∉ ψ.support := fun hm => hx (Finset.mem_image.mpr ⟨x * s, hm, by simp⟩)
        simp [Finsupp.notMem_support_iff.mp hnot]
      rw [h1, Finset.sum_image (fun a _ b _ hab => mul_right_cancel hab)]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hflip := hisChild_flip (y * s⁻¹) s hs
      rw [inv_mul_cancel_right] at hflip
      rw [inv_mul_cancel_right, hflip]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_bij (fun s _ => s⁻¹) (fun s hs => generates_S2.1 s hs)
      (fun _ _ _ _ h => inv_injective h)
      (fun s hs => ⟨s⁻¹, generates_S2.1 s hs, inv_inv s⟩) (fun _ _ => rfl)
  -- Evaluate the vertex weight `2 * ∑ s ∈ S2, wgt (isChild y s) ≤ 2 * √3`.
  have hvtx_le : ∀ y : F2, 2 * ∑ s ∈ S2, wgt (isChild y s) ≤ 2 * Real.sqrt 3 := by
    intro y
    let S_par := S2.filter (fun s => isChild y s = false)
    let S_ch := S2.filter (fun s => isChild y s = true)
    have hunion : S2 = S_ch ∪ S_par := by
      ext s; simp only [S_ch, S_par, Finset.mem_union, Finset.mem_filter]
      cases isChild y s <;> simp
    have hdisj : Disjoint S_ch S_par := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [S_ch, S_par, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; exact Bool.noConfusion h2.2
    have hcard_add : S_ch.card + S_par.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hunion, hS2_card]
    have hsum_split : ∑ s ∈ S2, wgt (isChild y s) =
        (S_ch.card : ℝ) * (1 / (2 * Real.sqrt 3)) + (S_par.card : ℝ) * (Real.sqrt 3 / 2) := by
      rw [hunion, Finset.sum_union hdisj]
      have h1 : ∑ s ∈ S_ch, wgt (isChild y s) = (S_ch.card : ℝ) * (1 / (2 * Real.sqrt 3)) := by
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
          Finset.sum_const, nsmul_eq_mul]; rfl
      have h2 : ∑ s ∈ S_par, wgt (isChild y s) = (S_par.card : ℝ) * (Real.sqrt 3 / 2) := by
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
          Finset.sum_const, nsmul_eq_mul]; rfl
      rw [h1, h2]
    rw [hsum_split]
    have hp := hparent_card y
    by_cases hy1 : y = 1
    · rw [if_pos hy1] at hp
      change S_par.card = 0 at hp
      have hch : S_ch.card = 4 := by omega
      rw [hp, hch]; push_cast
      have hgoal : 2 * (4 * (1 / (2 * Real.sqrt 3)) + 0 * (Real.sqrt 3 / 2)) * Real.sqrt 3 ≤
          2 * Real.sqrt 3 * Real.sqrt 3 := by
        have hL : 2 * (4 * (1 / (2 * Real.sqrt 3)) + 0 * (Real.sqrt 3 / 2)) * Real.sqrt 3 = 4 := by
          field_simp [ne_of_gt hsqrt3_pos]; ring
        rw [hL]; nlinarith [hsqrt3_sq]
      exact le_of_mul_le_mul_right hgoal hsqrt3_pos
    · rw [if_neg hy1] at hp
      change S_par.card = 1 at hp
      have hch : S_ch.card = 3 := by omega
      rw [hp, hch]; push_cast
      have hEq : 2 * (3 * (1 / (2 * Real.sqrt 3)) + 1 * (Real.sqrt 3 / 2)) = 2 * Real.sqrt 3 := by
        field_simp [ne_of_gt hsqrt3_pos]; nlinarith [hsqrt3_sq]
      linarith
  rw [hLHS]
  calc ∑ s ∈ S2, ∑ x ∈ T, ψ x * ψ (x * s)
      ≤ (∑ y ∈ ψ.support, (∑ s ∈ S2, wgt (isChild y s)) * (ψ y) ^ 2) +
        (∑ y ∈ ψ.support, (∑ s ∈ S2, wgt (isChild y s)) * (ψ y) ^ 2) := by
          rw [hpart1, hpart2] at hsum_le; exact hsum_le
    _ = ∑ y ∈ ψ.support, (2 * ∑ s ∈ S2, wgt (isChild y s)) * (ψ y) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun y _ => by ring)
    _ ≤ ∑ y ∈ ψ.support, (2 * Real.sqrt 3) * (ψ y) ^ 2 :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hvtx_le y) (sq_nonneg _))
    _ = 2 * Real.sqrt 3 * l2sq ψ := by rw [← Finset.mul_sum]; rfl

/-- Transfer `kesten_freeGroup` along any injective hom `ι : F2 →* F2` by left-coset decomposition. -/
private lemma kesten_coset_transfer {ι : F2 →* F2} (hι : Function.Injective ι) (φ : F2 →₀ ℝ) :
    shiftInner φ (ι genA) + shiftInner φ (ι genA⁻¹) +
      shiftInner φ (ι genB) + shiftInner φ (ι genB⁻¹) ≤ 2 * Real.sqrt 3 * l2sq φ := by
  classical
  let H : Subgroup F2 := ι.range
  let q : F2 → Quotient (QuotientGroup.leftRel H) := Quotient.mk (QuotientGroup.leftRel H)
  let C : Finset (Quotient (QuotientGroup.leftRel H)) := φ.support.image q
  have hrep : ∀ c ∈ C, ∃ r : F2, q r = c := fun c hc => by
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  -- Pick a representative `rep c` for each coset `c : Quotient (QuotientGroup.leftRel H)`.
  let rep : Quotient (QuotientGroup.leftRel H) → F2 := fun c => Quotient.out c
  have hq_rep : ∀ c, q (rep c) = c := fun c => Quotient.out_eq c
  -- For each coset `c`, define `ψ c : F2 →₀ ℝ` by `ψ c w = φ (rep c * ι w)`.
  have hpre_fin : ∀ c, Function.Injective (fun w : F2 => rep c * ι w) := fun c w1 w2 h =>
    hι (mul_left_cancel h)
  let ψ : Quotient (QuotientGroup.leftRel H) → (F2 →₀ ℝ) := fun c =>
    Finsupp.onFinset
      (φ.support.filterMap (fun x => if h : (rep c)⁻¹ * x ∈ H then some (Classical.choose h) else none)
        (by
          intro a b x ha hb
          simp only [Option.mem_def] at ha hb
          split_ifs at ha hb with ha_mem hb_mem
          have ha_eq : Classical.choose ha_mem = x := Option.some.inj ha
          have hb_eq : Classical.choose hb_mem = x := Option.some.inj hb
          have h1 : ι (Classical.choose ha_mem) = (rep c)⁻¹ * a := Classical.choose_spec ha_mem
          have h2 : ι (Classical.choose hb_mem) = (rep c)⁻¹ * b := Classical.choose_spec hb_mem
          rw [ha_eq] at h1; rw [hb_eq] at h2
          exact mul_left_cancel (h1.symm.trans h2)))
      (fun w => φ (rep c * ι w))
      (by
        intro w hw
        have hmem : rep c * ι w ∈ φ.support := Finsupp.mem_support_iff.mpr hw
        rw [Finset.mem_filterMap]
        refine ⟨rep c * ι w, hmem, ?_⟩
        have hH : (rep c)⁻¹ * (rep c * ι w) ∈ H := by rw [inv_mul_cancel_left]; exact ⟨w, rfl⟩
        rw [dif_pos hH]
        congr 1
        apply hι
        have hspec := Classical.choose_spec hH
        exact hspec.trans (inv_mul_cancel_left (rep c) (ι w)))
  have hψ_apply : ∀ c w, ψ c w = φ (rep c * ι w) := fun _ _ => rfl
  -- Sum of `l2sq (ψ c)` over `c ∈ C` equals `l2sq φ`.
  have hl2_sum : ∑ c ∈ C, l2sq (ψ c) = l2sq φ := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := φ.support) (t := C) (g := q)
      (fun x hx => Finset.mem_image_of_mem q hx) (fun x => (φ x) ^ 2)
    dsimp only [l2sq]
    rw [← hfib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    refine Finset.sum_bij (fun w _ => rep c * ι w) ?_ (fun _ _ _ _ h => hpre_fin c h) ?_ (fun _ _ => rfl)
    · intro w hw
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [← hψ_apply]; exact Finsupp.mem_support_iff.mp hw), ?_⟩
      have hrel : QuotientGroup.leftRel H (rep c) (rep c * ι w) := by
        rw [QuotientGroup.leftRel_apply, inv_mul_cancel_left]; exact ⟨w, rfl⟩
      exact (Quotient.sound hrel).symm.trans (hq_rep c)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_supp, hqx⟩
      have hrel : QuotientGroup.leftRel H (rep c) x := Quotient.exact ((hq_rep c).trans hqx.symm)
      rw [QuotientGroup.leftRel_apply] at hrel
      rcases hrel with ⟨w, hw⟩
      refine ⟨w, Finsupp.mem_support_iff.mpr ?_, ?_⟩
      · rw [hψ_apply]
        have hEq : rep c * ι w = x := by rw [hw, mul_inv_cancel_left]
        rw [hEq]
        exact Finsupp.mem_support_iff.mp hx_supp
      · rw [hw, mul_inv_cancel_left]
  -- Similarly, for any `s ∈ S2`, `∑ c ∈ C, shiftInner (ψ c) s = shiftInner φ (ι s)`.
  have hshift_sum : ∀ s : F2, ∑ c ∈ C, shiftInner (ψ c) s = shiftInner φ (ι s) := by
    intro s
    have hfib := Finset.sum_fiberwise_of_maps_to (s := φ.support) (t := C) (g := q)
      (fun x hx => Finset.mem_image_of_mem q hx) (fun x => φ x * φ (x * ι s))
    dsimp only [shiftInner]
    rw [← hfib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    refine Finset.sum_bij (fun w _ => rep c * ι w) ?_ (fun _ _ _ _ h => hpre_fin c h) ?_ ?_
    · intro w hw
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [← hψ_apply]; exact Finsupp.mem_support_iff.mp hw), ?_⟩
      have hrel : QuotientGroup.leftRel H (rep c) (rep c * ι w) := by
        rw [QuotientGroup.leftRel_apply, inv_mul_cancel_left]; exact ⟨w, rfl⟩
      exact (Quotient.sound hrel).symm.trans (hq_rep c)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_supp, hqx⟩
      have hrel : QuotientGroup.leftRel H (rep c) x := Quotient.exact ((hq_rep c).trans hqx.symm)
      rw [QuotientGroup.leftRel_apply] at hrel
      rcases hrel with ⟨w, hw⟩
      have hEq : rep c * ι w = x := by rw [hw, mul_inv_cancel_left]
      exact ⟨w, Finsupp.mem_support_iff.mpr (by rw [hψ_apply, hEq]; exact Finsupp.mem_support_iff.mp hx_supp), hEq⟩
    · intro w _
      rw [hψ_apply, hψ_apply, ι.map_mul, mul_assoc]
  -- Now apply `kesten_freeGroup` to each `ψ c` and sum over `c ∈ C`!
  have hS2_sum : ∀ ψ0 : F2 →₀ ℝ,
      ∑ s ∈ S2, shiftInner ψ0 s =
        shiftInner ψ0 genA + shiftInner ψ0 genA⁻¹ + shiftInner ψ0 genB + shiftInner ψ0 genB⁻¹ := by
    intro ψ0
    have h1 : genA ≠ genA⁻¹ := fun h => by
      have := congr_arg FreeGroup.toWord h; simp [genA, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    have h2 : genA ≠ genB := fun h => by have := FreeGroup.of_injective h; norm_num at this
    have h3 : genA ≠ genB⁻¹ := fun h => by
      have := congr_arg FreeGroup.toWord h; simp [genA, genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    have h4 : genA⁻¹ ≠ genB := fun h => by
      have := congr_arg FreeGroup.toWord h; simp [genA, genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    have h5 : genA⁻¹ ≠ genB⁻¹ := fun h => h2 (inv_injective h)
    have h6 : genB ≠ genB⁻¹ := fun h => by
      have := congr_arg FreeGroup.toWord h; simp [genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
    simp [S2, h1, h2, h3, h4, h5, h6]
    ring
  calc shiftInner φ (ι genA) + shiftInner φ (ι genA⁻¹) + shiftInner φ (ι genB) + shiftInner φ (ι genB⁻¹)
      = ∑ c ∈ C, (shiftInner (ψ c) genA + shiftInner (ψ c) genA⁻¹ +
          shiftInner (ψ c) genB + shiftInner (ψ c) genB⁻¹) := by
          rw [← hshift_sum genA, ← hshift_sum genA⁻¹, ← hshift_sum genB, ← hshift_sum genB⁻¹]
          simp only [Finset.sum_add_distrib]
    _ = ∑ c ∈ C, ∑ s ∈ S2, shiftInner (ψ c) s :=
          Finset.sum_congr rfl (fun c _ => (hS2_sum (ψ c)).symm)
    _ ≤ ∑ c ∈ C, (2 * Real.sqrt 3 * l2sq (ψ c)) :=
          Finset.sum_le_sum (fun c _ => kesten_freeGroup (ψ c))
    _ = 2 * Real.sqrt 3 * l2sq φ := by rw [← Finset.mul_sum, hl2_sum]

/-- Right-convolution operator `(convOp q φ) x = ∑ g ∈ q.support, q g * φ (x * g⁻¹)`. -/
private noncomputable def convOp (q φ : F2 →₀ ℝ) : F2 →₀ ℝ :=
  ∑ g ∈ q.support, q g • Finsupp.equivMapDomain (Equiv.mulRight g) φ

private lemma convOp_apply (q φ : F2 →₀ ℝ) (x : F2) :
    convOp q φ x = ∑ g ∈ q.support, q g * φ (x * g⁻¹) := by
  dsimp [convOp]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.equivMapDomain_apply]
  rfl

/-- Discrete convolution product on `F2 →₀ ℝ`. -/
private noncomputable def mulFinsupp (q1 q2 : F2 →₀ ℝ) : F2 →₀ ℝ :=
  ∑ g ∈ q1.support, ∑ h ∈ q2.support, (q1 g * q2 h) • Finsupp.single (g * h) 1

private lemma mulFinsupp_apply (q1 q2 : F2 →₀ ℝ) (z : F2) :
    mulFinsupp q1 q2 z = ∑ g ∈ q1.support, ∑ h ∈ q2.support, if g * h = z then q1 g * q2 h else 0 := by
  dsimp [mulFinsupp]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

private lemma mulFinsupp_nonneg {q1 q2 : F2 →₀ ℝ} (h1 : ∀ g, 0 ≤ q1 g) (h2 : ∀ g, 0 ≤ q2 g) :
    ∀ z, 0 ≤ mulFinsupp q1 q2 z := fun z => by
  rw [mulFinsupp_apply]
  exact Finset.sum_nonneg (fun g _ => Finset.sum_nonneg (fun h _ => by
    split_ifs
    · exact mul_nonneg (h1 g) (h2 h)
    · exact le_rfl))

private lemma mulFinsupp_sum {q1 q2 : F2 →₀ ℝ} :
    ∑ z ∈ (mulFinsupp q1 q2).support, mulFinsupp q1 q2 z =
      (∑ g ∈ q1.support, q1 g) * (∑ h ∈ q2.support, q2 h) := by
  classical
  let S : Finset F2 := (q1.support ×ˢ q2.support).image (fun p => p.1 * p.2)
  have hsub : (mulFinsupp q1 q2).support ⊆ S := by
    intro z hz
    rw [Finsupp.mem_support_iff, mulFinsupp_apply] at hz
    by_contra hnot
    apply hz
    apply Finset.sum_eq_zero
    intro g hg
    apply Finset.sum_eq_zero
    intro h hh
    rw [if_neg (fun heq => hnot (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, heq⟩))]
  have h1 : ∑ z ∈ (mulFinsupp q1 q2).support, mulFinsupp q1 q2 z = ∑ z ∈ S, mulFinsupp q1 q2 z := by
    apply Finset.sum_subset hsub
    intro z _ hz; exact Finsupp.notMem_support_iff.mp hz
  rw [h1]
  simp_rw [mulFinsupp_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S)]
  have hinner : ∀ g ∈ q1.support, ∀ h ∈ q2.support,
      ∑ z ∈ S, (if g * h = z then q1 g * q2 h else 0) = q1 g * q2 h := by
    intro g hg h hh
    rw [Finset.sum_ite_eq S (g * h)]
    exact if_pos (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩)
  calc ∑ g ∈ q1.support, ∑ h ∈ q2.support, ∑ z ∈ S, (if g * h = z then q1 g * q2 h else 0)
      = ∑ g ∈ q1.support, ∑ h ∈ q2.support, q1 g * q2 h :=
          Finset.sum_congr rfl (fun g hg => Finset.sum_congr rfl (fun h hh => hinner g hg h hh))
    _ = (∑ g ∈ q1.support, q1 g) * (∑ h ∈ q2.support, q2 h) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun g _ => (Finset.mul_sum _ _ _).symm)

private lemma mulFinsupp_pos_of_pos {q1 q2 : F2 →₀ ℝ} (h1 : ∀ x, 0 ≤ q1 x) (h2 : ∀ x, 0 ≤ q2 x)
    {g h : F2} (hg : 0 < q1 g) (hh : 0 < q2 h) : 0 < mulFinsupp q1 q2 (g * h) := by
  rw [mulFinsupp_apply]
  have hmem1 : g ∈ q1.support := Finsupp.mem_support_iff.mpr (ne_of_gt hg)
  have hmem2 : h ∈ q2.support := Finsupp.mem_support_iff.mpr (ne_of_gt hh)
  have hle1 : q1 g * q2 h ≤ ∑ h' ∈ q2.support, if g * h' = g * h then q1 g * q2 h' else 0 := by
    have := Finset.single_le_sum (f := fun h' => if g * h' = g * h then q1 g * q2 h' else 0)
      (fun h' _ => by split_ifs; exact mul_nonneg (h1 g) (h2 h'); exact le_rfl) hmem2
    simpa using this
  have hle2 : (∑ h' ∈ q2.support, if g * h' = g * h then q1 g * q2 h' else 0) ≤
      ∑ g' ∈ q1.support, ∑ h' ∈ q2.support, if g' * h' = g * h then q1 g' * q2 h' else 0 :=
    Finset.single_le_sum (f := fun g' => ∑ h' ∈ q2.support, if g' * h' = g * h then q1 g' * q2 h' else 0)
      (fun g' _ => Finset.sum_nonneg (fun h' _ => by split_ifs; exact mul_nonneg (h1 g') (h2 h'); exact le_rfl)) hmem1
  exact lt_of_lt_of_le (mul_pos hg hh) (hle1.trans hle2)

private lemma convOp_comp (q1 q2 φ : F2 →₀ ℝ) :
    convOp q2 (convOp q1 φ) = convOp (mulFinsupp q1 q2) φ := by
  classical
  ext x
  rw [convOp_apply, convOp_apply]
  simp_rw [convOp_apply]
  let S : Finset F2 := (q1.support ×ˢ q2.support).image (fun p => p.1 * p.2)
  have hsub : (mulFinsupp q1 q2).support ⊆ S := by
    intro z hz
    rw [Finsupp.mem_support_iff, mulFinsupp_apply] at hz
    by_contra hnot
    apply hz
    apply Finset.sum_eq_zero; intro g hg
    apply Finset.sum_eq_zero; intro h hh
    rw [if_neg (fun heq => hnot (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, heq⟩))]
  have hRHS : ∑ z ∈ (mulFinsupp q1 q2).support, mulFinsupp q1 q2 z * φ (x * z⁻¹) =
      ∑ z ∈ S, mulFinsupp q1 q2 z * φ (x * z⁻¹) := by
    apply Finset.sum_subset hsub; intro z _ hz; simp [Finsupp.notMem_support_iff.mp hz]
  rw [hRHS]
  simp_rw [mulFinsupp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  have h1 : ∑ z ∈ S, (if g * h = z then q1 g * q2 h else 0) * φ (x * z⁻¹) =
      q1 g * q2 h * φ (x * (g * h)⁻¹) := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq S (g * h),
      if_pos (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩)]
  rw [h1, mul_inv_rev, mul_assoc]
  ring

/-- Expansion of `l2sq (convOp q φ)` into pairwise `shiftInner` terms. -/
private lemma l2sq_convOp_eq (q φ : F2 →₀ ℝ) :
    l2sq (convOp q φ) = ∑ g ∈ q.support, ∑ h ∈ q.support, q g * q h * shiftInner φ (g * h⁻¹) := by
  classical
  let T : Finset F2 := q.support.biUnion (fun g => φ.support.image (· * g))
  have hsub : (convOp q φ).support ⊆ T := by
    intro x hx
    rw [Finsupp.mem_support_iff, convOp_apply] at hx
    by_contra hnot
    apply hx
    apply Finset.sum_eq_zero
    intro g hg
    have hnot_φ : x * g⁻¹ ∉ φ.support := fun hm =>
      hnot (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨x * g⁻¹, hm, by simp⟩⟩)
    rw [Finsupp.notMem_support_iff.mp hnot_φ, mul_zero]
  have hl2 : l2sq (convOp q φ) = ∑ x ∈ T, (convOp q φ x) ^ 2 := by
    dsimp [l2sq]
    apply Finset.sum_subset hsub
    intro x _ hx; rw [Finsupp.notMem_support_iff.mp hx, zero_pow two_ne_zero]
  rw [hl2]
  simp_rw [convOp_apply, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have hrew : ∀ x : F2, q g * φ (x * g⁻¹) * (q h * φ (x * h⁻¹)) =
      q g * q h * (φ (x * g⁻¹) * φ (x * h⁻¹)) := fun _ => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  congr 1
  have hsub_g : φ.support.image (· * g) ⊆ T :=
    Finset.subset_biUnion_of_mem (fun g0 => φ.support.image (· * g0)) hg
  have hrestrict : ∑ x ∈ T, φ (x * g⁻¹) * φ (x * h⁻¹) =
      ∑ x ∈ φ.support.image (· * g), φ (x * g⁻¹) * φ (x * h⁻¹) := by
    symm
    apply Finset.sum_subset hsub_g
    intro x _ hx
    have hnot : x * g⁻¹ ∉ φ.support := fun hm => hx (Finset.mem_image.mpr ⟨x * g⁻¹, hm, by simp⟩)
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  rw [hrestrict, Finset.sum_image (fun a _ b _ hab => mul_right_cancel hab)]
  dsimp [shiftInner]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [mul_inv_cancel_right, mul_assoc]

private lemma l2sq_convOp_le {q : F2 →₀ ℝ} (hq_nn : ∀ g, 0 ≤ q g)
    (hq_sum : ∑ g ∈ q.support, q g = 1) (φ : F2 →₀ ℝ) :
    l2sq (convOp q φ) ≤ l2sq φ := by
  rw [l2sq_convOp_eq]
  calc ∑ g ∈ q.support, ∑ h ∈ q.support, q g * q h * shiftInner φ (g * h⁻¹)
      ≤ ∑ g ∈ q.support, ∑ h ∈ q.support, q g * q h * l2sq φ :=
          Finset.sum_le_sum (fun g _ => Finset.sum_le_sum (fun h _ =>
            mul_le_mul_of_nonneg_left (shiftInner_le_l2sq φ _) (mul_nonneg (hq_nn g) (hq_nn h))))
    _ = (∑ g ∈ q.support, q g) * (∑ h ∈ q.support, q h) * l2sq φ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = l2sq φ := by rw [hq_sum, one_mul, one_mul]

/-- Spectral contraction of `convOp (convPow (6 * N))` for any finitely supported non-commuting `q`. -/
private lemma exists_convOp_contraction {q : F2 →₀ ℝ}
    (hq_nn : ∀ g, 0 ≤ q g) (hq_sum : ∑ g ∈ q.support, q g = 1)
    {h₁ h₂ : F2} (hh₁ : 0 < q h₁) (hh₂ : 0 < q h₂) (hnc : h₁ * h₂ ≠ h₂ * h₁) :
    ∃ (k : ℕ) (ρ0 : ℝ), 1 ≤ k ∧ 0 < ρ0 ∧ ρ0 < 1 ∧
      ∀ φ : F2 →₀ ℝ, l2sq ((convOp q)^[k] φ) ≤ ρ0 * l2sq φ := by
  classical
  obtain ⟨N, hN1, hι⟩ := exists_ping_pong_free hnc
  set k := 6 * N
  have hk1 : 1 ≤ k := by omega
  let qPow : ℕ → (F2 →₀ ℝ) := Nat.rec (Finsupp.single 1 1) (fun _ prev => mulFinsupp prev q)
  have hqPow_nn : ∀ m x, 0 ≤ qPow m x := by
    intro m
    induction m with
    | zero => intro x; dsimp [qPow]; by_cases h : 1 = x <;> simp [h]
    | succ m ih => exact mulFinsupp_nonneg ih hq_nn
  have hqPow_sum : ∀ m, ∑ x ∈ (qPow m).support, qPow m x = 1 := by
    intro m
    induction m with
    | zero => simp [qPow]
    | succ m ih => dsimp [qPow]; rw [mulFinsupp_sum, ih, hq_sum, one_mul]
  have hiter : ∀ m (φ : F2 →₀ ℝ), (convOp q)^[m] φ = convOp (qPow m) φ := by
    intro m
    induction m with
    | zero =>
        intro φ
        ext x
        simp [qPow, convOp_apply]
    | succ m ih =>
        intro φ
        rw [Function.iterate_succ_apply', ih, convOp_comp]
  have hqPow_mul_pos : ∀ {m1 m2 : ℕ} {g1 g2 : F2},
      0 < qPow m1 g1 → 0 < qPow m2 g2 → 0 < qPow (m1 + m2) (g1 * g2) := by
    intro m1 m2
    induction m2 with
    | zero =>
        intro g1 g2 h1 h2
        have hg2 : g2 = 1 := by
          by_contra hne
          dsimp [qPow] at h2
          rw [Finsupp.single_apply, if_neg (Ne.symm hne)] at h2
          linarith
        subst hg2; simpa using h1
    | succ m2 ih =>
        intro g1 g2 h1 h2
        have h2' : 0 < mulFinsupp (qPow m2) q g2 := h2
        rw [mulFinsupp_apply] at h2'
        have hex : ∃ a ∈ (qPow m2).support, ∃ b ∈ q.support, a * b = g2 := by
          by_contra hall
          push Not at hall
          have h0 : (∑ a ∈ (qPow m2).support, ∑ b ∈ q.support, if a * b = g2 then qPow m2 a * q b else 0) = 0 :=
            Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => if_neg (hall a ha b hb)))
          linarith
        rcases hex with ⟨a, ha, b, hb, hab⟩
        have ha_pos : 0 < qPow m2 a := lt_of_le_of_ne (hqPow_nn m2 a) (Ne.symm (Finsupp.mem_support_iff.mp ha))
        have hb_pos : 0 < q b := lt_of_le_of_ne (hq_nn b) (Ne.symm (Finsupp.mem_support_iff.mp hb))
        have hprev := ih h1 ha_pos
        have hstep := mulFinsupp_pos_of_pos (hqPow_nn (m1 + m2)) hq_nn hprev hb_pos
        rw [mul_assoc, hab] at hstep
        rw [Nat.add_succ]
        exact hstep
  have hq1_pos : ∀ {g : F2}, 0 < q g → 0 < qPow 1 g := by
    intro g hg
    have h1 : 0 < qPow 0 1 := by simp [qPow]
    simpa [qPow] using mulFinsupp_pos_of_pos (hqPow_nn 0) hq_nn h1 hg
  have hqPow_pow_pos : ∀ {m : ℕ} {g : F2}, 0 < qPow m g → ∀ r : ℕ, 0 < qPow (m * r) (g ^ r) := by
    intro m g hg r
    induction r with
    | zero => simp [qPow]
    | succ r ih =>
        rw [Nat.mul_succ, pow_succ]
        exact hqPow_mul_pos ih hg
  -- All 4 target elements `p1, p2, p3, p4` have strictly positive weight in `qPow k`!
  let p1 : F2 := h₁ ^ (6 * N)
  let p2 : F2 := h₂ ^ (6 * N)
  let p3 : F2 := (h₁ * h₂) ^ (3 * N)
  let p4 : F2 := (h₁ ^ 2 * h₂) ^ (2 * N)
  have hp1_pos : 0 < qPow k p1 := by
    have := hqPow_pow_pos (m := 1) (hq1_pos hh₁) (6 * N); rwa [one_mul] at this
  have hp2_pos : 0 < qPow k p2 := by
    have := hqPow_pow_pos (m := 1) (hq1_pos hh₂) (6 * N); rwa [one_mul] at this
  have hp3_pos : 0 < qPow k p3 := by
    have h12 : 0 < qPow 2 (h₁ * h₂) := hqPow_mul_pos (m1 := 1) (m2 := 1) (hq1_pos hh₁) (hq1_pos hh₂)
    have hrew : 2 * (3 * N) = k := by omega
    rw [← hrew]; exact hqPow_pow_pos h12 (3 * N)
  have hp4_pos : 0 < qPow k p4 := by
    have h11 : 0 < qPow 2 (h₁ ^ 2) := by
      rw [pow_two]; exact hqPow_mul_pos (m1 := 1) (m2 := 1) (hq1_pos hh₁) (hq1_pos hh₁)
    have h112 : 0 < qPow 3 (h₁ ^ 2 * h₂) := hqPow_mul_pos (m1 := 2) (m2 := 1) h11 (hq1_pos hh₂)
    have hrew : 3 * (2 * N) = k := by omega
    rw [← hrew]; exact hqPow_pow_pos h112 (2 * N)
  set Qk := qPow k
  let U : F2 := p1 * p2⁻¹
  let V : F2 := p3 * p4⁻¹
  let ι : F2 →* F2 := FreeGroup.lift (fun i : Fin 2 => if i = 0 then U else V)
  have hιU : ι genA = U := by simp [ι, genA, FreeGroup.lift_apply_of]
  have hιU' : ι genA⁻¹ = U⁻¹ := by rw [map_inv, hιU]
  have hιV : ι genB = V := by simp [ι, genB, FreeGroup.lift_apply_of]
  have hιV' : ι genB⁻¹ = V⁻¹ := by rw [map_inv, hιV]
  -- The 4 pairs `(p1, p2), (p2, p1), (p3, p4), (p4, p3)` are pairwise distinct in `Qk.support ×ˢ Qk.support`!
  let four : Finset (F2 × F2) := {(p1, p2), (p2, p1), (p3, p4), (p4, p3)}
  have hne_pair : ∀ (x y : F2 × F2), x.1 * x.2⁻¹ ≠ y.1 * y.2⁻¹ → x ≠ y :=
    fun x y h heq => h (by rw [heq])
  have hU_ne_Ui : U ≠ U⁻¹ := fun h => by
    have heq : ι genA = ι genA⁻¹ := by rw [hιU, hιU']; exact h
    have := congr_arg FreeGroup.toWord (hι heq)
    simp [genA, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hU_ne_V : U ≠ V := fun h => by
    have heq : ι genA = ι genB := by rw [hιU, hιV]; exact h
    have := FreeGroup.of_injective (hι heq); norm_num at this
  have hU_ne_Vi : U ≠ V⁻¹ := fun h => by
    have heq : ι genA = ι genB⁻¹ := by rw [hιU, hιV']; exact h
    have := congr_arg FreeGroup.toWord (hι heq)
    simp [genA, genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hUi_ne_V : U⁻¹ ≠ V := fun h => by
    have heq : ι genA⁻¹ = ι genB := by rw [hιU', hιV]; exact h
    have := congr_arg FreeGroup.toWord (hι heq)
    simp [genA, genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hUi_ne_Vi : U⁻¹ ≠ V⁻¹ := fun h => hU_ne_V (inv_injective h)
  have hV_ne_Vi : V ≠ V⁻¹ := fun h => by
    have heq : ι genB = ι genB⁻¹ := by rw [hιV, hιV']; exact h
    have := congr_arg FreeGroup.toWord (hι heq)
    simp [genB, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hfour_sub : four ⊆ Qk.support ×ˢ Qk.support := by
    intro ab hab
    have h1 : p1 ∈ Qk.support := Finsupp.mem_support_iff.mpr (ne_of_gt hp1_pos)
    have h2 : p2 ∈ Qk.support := Finsupp.mem_support_iff.mpr (ne_of_gt hp2_pos)
    have h3 : p3 ∈ Qk.support := Finsupp.mem_support_iff.mpr (ne_of_gt hp3_pos)
    have h4 : p4 ∈ Qk.support := Finsupp.mem_support_iff.mpr (ne_of_gt hp4_pos)
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> exact Finset.mem_product.mpr ⟨by assumption, by assumption⟩
  have hfour_card : four.card = 4 := by
    have h12 : (p1, p2) ≠ (p2, p1) := hne_pair _ _ (by simpa [U, mul_inv_rev] using hU_ne_Ui)
    have h13 : (p1, p2) ≠ (p3, p4) := hne_pair _ _ hU_ne_V
    have h14 : (p1, p2) ≠ (p4, p3) := hne_pair _ _ (by simpa [U, V, mul_inv_rev] using hU_ne_Vi)
    have h23 : (p2, p1) ≠ (p3, p4) := hne_pair _ _ (by simpa [U, V, mul_inv_rev] using hUi_ne_V)
    have h24 : (p2, p1) ≠ (p4, p3) := hne_pair _ _ (by simpa [U, V, mul_inv_rev] using hUi_ne_Vi)
    have h34 : (p3, p4) ≠ (p4, p3) := hne_pair _ _ (by simpa [V, mul_inv_rev] using hV_ne_Vi)
    simp [four, h12, h13, h14, h23, h24, h34]
  set δ : ℝ := min (Qk p1 * Qk p2) (Qk p3 * Qk p4)
  have hδ_pos : 0 < δ := lt_min (mul_pos hp1_pos hp2_pos) (mul_pos hp3_pos hp4_pos)
  have hδ_le : ∀ ab ∈ four, δ ≤ Qk ab.1 * Qk ab.2 := by
    intro ab hab
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab with rfl | rfl | rfl | rfl
    · exact min_le_left _ _
    · rw [mul_comm]; exact min_le_left _ _
    · exact min_le_right _ _
    · rw [mul_comm]; exact min_le_right _ _
  have hQk_sum : ∑ x ∈ Qk.support, Qk x = 1 := hqPow_sum k
  have h4δ_le1 : 4 * δ ≤ 1 := by
    have hsum_all : ∑ ab ∈ Qk.support ×ˢ Qk.support, Qk ab.1 * Qk ab.2 = 1 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, hQk_sum, mul_one]
      exact hQk_sum
    calc 4 * δ = ∑ _ab ∈ four, δ := by rw [Finset.sum_const, hfour_card, nsmul_eq_mul]; norm_num
      _ ≤ ∑ ab ∈ four, Qk ab.1 * Qk ab.2 := Finset.sum_le_sum hδ_le
      _ ≤ ∑ ab ∈ Qk.support ×ˢ Qk.support, Qk ab.1 * Qk ab.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hfour_sub (fun ab _ _ => mul_nonneg (hqPow_nn k ab.1) (hqPow_nn k ab.2))
      _ = 1 := hsum_all
  have h4_gt : 2 * Real.sqrt 3 < 4 := by
    have hsq : (2 * Real.sqrt 3) ^ 2 < 4 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  set ρ0 : ℝ := 1 - (4 - 2 * Real.sqrt 3) * δ
  have hρ0_lt1 : ρ0 < 1 := by dsimp [ρ0]; nlinarith
  have hρ0_pos : 0 < ρ0 := by
    dsimp [ρ0]
    have h1 : 2 * Real.sqrt 3 * δ > 0 := mul_pos (by positivity) hδ_pos
    nlinarith
  refine ⟨k, ρ0, hk1, hρ0_pos, hρ0_lt1, fun φ => ?_⟩
  rw [hiter k φ, l2sq_convOp_eq, ← Finset.sum_product']
  -- Peel `δ` off the 4 pairs in `four`!
  let rem : F2 × F2 → ℝ := fun ab => if ab ∈ four then Qk ab.1 * Qk ab.2 - δ else Qk ab.1 * Qk ab.2
  have hrem_nn : ∀ ab ∈ Qk.support ×ˢ Qk.support, 0 ≤ rem ab := by
    intro ab _
    dsimp [rem]
    split_ifs with h
    · linarith [hδ_le ab h]
    · exact mul_nonneg (hqPow_nn k ab.1) (hqPow_nn k ab.2)
  have hrem_sum : ∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab = 1 - 4 * δ := by
    have hsum_all : ∑ ab ∈ Qk.support ×ˢ Qk.support, Qk ab.1 * Qk ab.2 = 1 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, hQk_sum, mul_one]
      exact hQk_sum
    have hsplit : ∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab =
        (∑ ab ∈ Qk.support ×ˢ Qk.support, Qk ab.1 * Qk ab.2) -
          ∑ ab ∈ Qk.support ×ˢ Qk.support, (if ab ∈ four then δ else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ab _ => by dsimp [rem]; split_ifs <;> ring)
    rw [hsplit, hsum_all, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hfour_sub,
      Finset.sum_const, hfour_card, nsmul_eq_mul]
    norm_num
  have hpeel : ∑ ab ∈ Qk.support ×ˢ Qk.support, Qk ab.1 * Qk ab.2 * shiftInner φ (ab.1 * ab.2⁻¹) =
      (∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab * shiftInner φ (ab.1 * ab.2⁻¹)) +
      δ * ∑ ab ∈ four, shiftInner φ (ab.1 * ab.2⁻¹) := by
    have hfour_ind : δ * ∑ ab ∈ four, shiftInner φ (ab.1 * ab.2⁻¹) =
        ∑ ab ∈ Qk.support ×ˢ Qk.support, if ab ∈ four then δ * shiftInner φ (ab.1 * ab.2⁻¹) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hf_eq : (Qk.support ×ˢ Qk.support).filter (· ∈ four) = four := by
        ext ab; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hfour_sub h, h⟩⟩
      rw [hf_eq]
    rw [hfour_ind, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ab _ => by dsimp [rem]; split_ifs <;> ring)
  have hfour_eval : ∑ ab ∈ four, shiftInner φ (ab.1 * ab.2⁻¹) =
      shiftInner φ (ι genA) + shiftInner φ (ι genA⁻¹) + shiftInner φ (ι genB) + shiftInner φ (ι genB⁻¹) := by
    have h12 : (p1, p2) ≠ (p2, p1) := hne_pair _ _ (by simpa [U, mul_inv_rev] using hU_ne_Ui)
    have h13 : (p1, p2) ≠ (p3, p4) := hne_pair _ _ hU_ne_V
    have h14 : (p1, p2) ≠ (p4, p3) := hne_pair _ _ (by simpa [U, V, mul_inv_rev] using hU_ne_Vi)
    have h23 : (p2, p1) ≠ (p3, p4) := hne_pair _ _ (by simpa [U, V, mul_inv_rev] using hUi_ne_V)
    have h24 : (p2, p1) ≠ (p4, p3) := hne_pair _ _ (by simpa [U, V, mul_inv_rev] using hUi_ne_Vi)
    have h34 : (p3, p4) ≠ (p4, p3) := hne_pair _ _ (by simpa [V, mul_inv_rev] using hV_ne_Vi)
    simp only [four, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, or_self, not_false_eq_true, Finset.sum_singleton, hιU, hιU', hιV, hιV']
    have hUi_eq : p2 * p1⁻¹ = U⁻¹ := by dsimp [U]; rw [mul_inv_rev, inv_inv]
    have hVi_eq : p4 * p3⁻¹ = V⁻¹ := by dsimp [V]; rw [mul_inv_rev, inv_inv]
    rw [hUi_eq, hVi_eq]
    ring
  rw [hpeel, hfour_eval]
  have h1 : ∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab * shiftInner φ (ab.1 * ab.2⁻¹) ≤
      (1 - 4 * δ) * l2sq φ := by
    calc ∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab * shiftInner φ (ab.1 * ab.2⁻¹)
        ≤ ∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab * l2sq φ :=
            Finset.sum_le_sum (fun ab hab => mul_le_mul_of_nonneg_left (shiftInner_le_l2sq φ _) (hrem_nn ab hab))
      _ = (∑ ab ∈ Qk.support ×ˢ Qk.support, rem ab) * l2sq φ := (Finset.sum_mul _ _ _).symm
      _ = (1 - 4 * δ) * l2sq φ := by rw [hrem_sum]
  have h2 : δ * (shiftInner φ (ι genA) + shiftInner φ (ι genA⁻¹) +
      shiftInner φ (ι genB) + shiftInner φ (ι genB⁻¹)) ≤ δ * (2 * Real.sqrt 3 * l2sq φ) :=
    mul_le_mul_of_nonneg_left (kesten_coset_transfer hι φ) (le_of_lt hδ_pos)
  dsimp [ρ0]
  linarith

end PingPongAndKesten

/-!
## Part 5: Proof of `¬ OMA.S_mo_211438.Implication true` via Prefix Green Function + Borel–Cantelli
-/

section NotImplicationTrue

/-- Right-walk position `W n ω = (position ω n)⁻¹`, satisfying `W (n + 1) ω = W n ω * (ω n)⁻¹`. -/
private def rightWalk (ω : ℕ → F2) (n : ℕ) : F2 :=
  (OMA.S_mo_211438.position ω n)⁻¹

private lemma rightWalk_zero (ω : ℕ → F2) : rightWalk ω 0 = 1 := by
  simp [rightWalk, OMA.S_mo_211438.position]

private lemma rightWalk_succ (ω : ℕ → F2) (n : ℕ) :
    rightWalk ω (n + 1) = rightWalk ω n * (ω n)⁻¹ := by
  simp [rightWalk, OMA.S_mo_211438.position, mul_inv_rev]

private lemma rightWalk_add (ω : ℕ → F2) (t0 d : ℕ) :
    (rightWalk ω t0)⁻¹ * rightWalk ω (t0 + d) = rightWalk (fun m => ω (m + t0)) d := by
  induction d with
  | zero => simp [rightWalk_zero]
  | succ d ih =>
      rw [Nat.add_succ, rightWalk_succ, rightWalk_succ, ← mul_assoc, ih, Nat.add_comm d t0]

/-- Finite ball `{ g : F2 | g.toWord.length ≤ R }` constructed explicitly as a `Finset F2`. -/
private noncomputable def ballF2 (R : ℕ) : Finset F2 := by
  classical
  exact (Finset.range (R + 1)).biUnion (fun k =>
    (Finset.univ : Finset (Fin k → Fin 2 × Bool)).image (fun f => FreeGroup.mk (List.ofFn f)))

private lemma mem_ballF2_of_length_le {R : ℕ} {g : F2} (hg : g.toWord.length ≤ R) :
    g ∈ ballF2 R := by
  classical
  refine Finset.mem_biUnion.mpr ⟨g.toWord.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hg), ?_⟩
  refine Finset.mem_image.mpr ⟨fun i : Fin g.toWord.length => g.toWord[i.1]'i.2, Finset.mem_univ _, ?_⟩
  have hof : List.ofFn (fun i : Fin g.toWord.length => g.toWord[i.1]'i.2) = g.toWord :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hof, FreeGroup.mk_toWord]

/-- First prefix hitting lemma: if `v` is NOT a prefix of `x.toWord`, IS a prefix of `(x * z).toWord`,
then `(x * z).toWord = v ++ s` with `s.length < z.toWord.length`. -/
private lemma first_hit_tail_bound {x z : F2} {v : List (Fin 2 × Bool)}
    (hnot : ¬ (v <+: x.toWord)) (hhit : v <+: (x * z).toWord) :
    ∃ s : List (Fin 2 × Bool), (x * z).toWord = v ++ s ∧ s.length < z.toWord.length := by
  rw [FreeGroup.toWord_mul] at hhit ⊢
  obtain ⟨p, q, c, hp, hq, hred⟩ :=
    reduce_append_split (L₁ := x.toWord) (L₂ := z.toWord)
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  rw [hred] at hhit ⊢
  rcases hhit with ⟨s, hs⟩
  refine ⟨s, hs.symm, ?_⟩
  have hp_lt : p.length < v.length := by
    by_contra hge
    push Not at hge
    apply hnot
    have htake := congr_arg (List.take v.length) hs
    rw [List.take_left' rfl, List.take_append_of_le_length hge] at htake
    rw [hp, htake]
    exact (List.take_prefix v.length p).trans ⟨c, rfl⟩
  have hlen1 := congr_arg List.length hs
  have hlen2 := congr_arg List.length hq
  simp only [List.length_append] at hlen1 hlen2
  omega

/-- Shift invariance of `Measure.infinitePi (fun _ : ℕ => ν)` under `ω ↦ (fun m => ω (m + t0))`. -/
private lemma infinitePi_map_shift {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (t0 : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun (ω : ℕ → α) (m : ℕ) => ω (m + t0)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  classical
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  have hmeas : Measurable (fun (ω : ℕ → α) (m : ℕ) => ω (m + t0)) :=
    measurable_pi_lambda _ (fun m => measurable_pi_apply (m + t0))
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  let s' : Finset ℕ := s.image (· + t0)
  let t' : ℕ → Set α := fun j => if t0 ≤ j then t (j - t0) else Set.univ
  have hpre : (fun (ω : ℕ → α) (m : ℕ) => ω (m + t0)) ⁻¹' (Set.pi (s : Set ℕ) t) =
      Set.pi (s' : Set ℕ) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, t']
    constructor
    · rintro h j ⟨m, hm, rfl⟩
      rw [if_pos (Nat.le_add_left t0 m), Nat.add_sub_cancel]
      exact h m hm
    · intro h m hm
      have h1 := h (m + t0) ⟨m, hm, rfl⟩
      rwa [if_pos (Nat.le_add_left t0 m), Nat.add_sub_cancel] at h1
  rw [hpre, Measure.infinitePi_pi _ (fun j _ => by
    dsimp [t']; split_ifs; exact ht _; exact MeasurableSet.univ)]
  rw [Finset.prod_image (fun a _ b _ hab => by omega)]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  dsimp [t']
  rw [if_pos (Nat.le_add_left t0 m), Nat.add_sub_cancel]

/-- Finite-step transition law of `rightWalk` matches iterated `convOp`. -/
private lemma rightWalk_law_eq_iter {μ : PMF F2} (hfin : μ.support.Finite) :
    letI : MeasurableSpace F2 := ⊤
    let K : Finset F2 := hfin.toFinset
    let q : F2 →₀ ℝ := ∑ g ∈ K, (μ g).toReal • Finsupp.single g⁻¹ 1
    ∀ (n : ℕ) (x : F2),
      Measure.infinitePi (fun _ : ℕ => μ.toMeasure) {ω : ℕ → F2 | rightWalk ω n = x} =
        ENNReal.ofReal (((convOp q)^[n] (Finsupp.single 1 1)) x) := by
  classical
  let : MeasurableSpace F2 := ⊤
  intro K q
  let P : Measure (ℕ → F2) := Measure.infinitePi (fun _ : ℕ => μ.toMeasure)
  have hμ_K : μ.toMeasure (K : Set F2) = 1 := by
    rw [PMF.toMeasure_apply_finset]
    have htsum : ∑ g ∈ K, μ g = ∑' g : F2, μ g := by
      rw [tsum_eq_sum]
      intro g hg
      have hnot : g ∉ μ.support := fun hm => hg (hfin.mem_toFinset.mpr hm)
      exact (PMF.apply_eq_zero_iff μ g).mpr hnot
    rw [htsum, μ.tsum_coe]
  have hμ_ne_top : ∀ g : F2, μ g ≠ ⊤ := fun g => ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one μ g) ENNReal.one_lt_top)
  have hq_apply : ∀ g' : F2, q g' = if g'⁻¹ ∈ K then (μ g'⁻¹).toReal else 0 := by
    intro g'
    dsimp [q]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hrew : ∀ g : F2, (if g⁻¹ = g' then (μ g).toReal else 0) = if g = g'⁻¹ then (μ g).toReal else 0 := by
      intro g; by_cases h : g = g'⁻¹
      · subst h; simp
      · have h' : g⁻¹ ≠ g' := fun heq => h (by rw [← heq, inv_inv])
        simp [h, h']
    simp_rw [hrew]
    rw [Finset.sum_ite_eq' K g'⁻¹]
  have hq_nn : ∀ g', 0 ≤ q g' := fun g' => by rw [hq_apply]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
  -- Prove nonnegativity of iterates `(convOp q)^[n] (Finsupp.single 1 1)`.
  have hiter_nn : ∀ (n : ℕ) (x : F2), 0 ≤ ((convOp q)^[n] (Finsupp.single 1 1)) x := by
    intro n
    induction n with
    | zero => intro x; by_cases h : 1 = x <;> simp [h]
    | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', convOp_apply]
        exact Finset.sum_nonneg (fun g _ => mul_nonneg (hq_nn g) (ih _))
  -- Also express `P {ω | rightWalk ω n = x}` via finite cylinder decomposition on `Finset.range n`.
  have hcompl_zero : ∀ m : ℕ, P {ω : ℕ → F2 | ω m ∉ K} = 0 := by
    intro m
    have heq : {ω : ℕ → F2 | ω m ∉ K} = Set.pi ({m} : Finset ℕ) (fun _ => (K : Set F2)ᶜ) := by
      ext ω; simp
    rw [heq, Measure.infinitePi_pi _ (fun _ _ => MeasurableSpace.measurableSet_top), Finset.prod_singleton]
    have h1 : μ.toMeasure (K : Set F2)ᶜ = 1 - μ.toMeasure (K : Set F2) := by
      rw [measure_compl MeasurableSpace.measurableSet_top (measure_ne_top _ _), measure_univ]
    rw [h1, hμ_K, tsub_self]
  intro n
  induction n with
  | zero =>
      intro x
      by_cases hx : 1 = x
      · subst hx
        have : {ω : ℕ → F2 | rightWalk ω 0 = 1} = Set.univ := by ext ω; simp [rightWalk_zero]
        rw [this, measure_univ]; simp
      · have : {ω : ℕ → F2 | rightWalk ω 0 = x} = ∅ := by ext ω; simp [rightWalk_zero, hx]
        rw [this, measure_empty]; simp [hx]
  | succ n ih =>
      intro x
      -- Partition `{ω | rightWalk ω (n + 1) = x}` by `ω n = g` (`g ∈ K`) up to null set `ω n ∉ K`.
      have hAE : P {ω : ℕ → F2 | rightWalk ω (n + 1) = x} =
          P (⋃ g ∈ K, {ω : ℕ → F2 | rightWalk ω n = x * g ∧ ω n = g}) := by
        apply le_antisymm
        · calc P {ω : ℕ → F2 | rightWalk ω (n + 1) = x}
              ≤ P ((⋃ g ∈ K, {ω : ℕ → F2 | rightWalk ω n = x * g ∧ ω n = g}) ∪ {ω : ℕ → F2 | ω n ∉ K}) := by
                  apply measure_mono
                  intro ω hω
                  by_cases hK : ω n ∈ K
                  · left
                    refine Set.mem_biUnion hK ⟨?_, rfl⟩
                    have h1 : rightWalk ω n * (ω n)⁻¹ = x := by rw [← rightWalk_succ]; exact hω
                    calc rightWalk ω n = (rightWalk ω n * (ω n)⁻¹) * ω n := by group
                      _ = x * ω n := by rw [h1]
                  · right; exact hK
            _ ≤ P (⋃ g ∈ K, {ω : ℕ → F2 | rightWalk ω n = x * g ∧ ω n = g}) + P {ω : ℕ → F2 | ω n ∉ K} :=
                measure_union_le _ _
            _ = P (⋃ g ∈ K, {ω : ℕ → F2 | rightWalk ω n = x * g ∧ ω n = g}) := by rw [hcompl_zero n, add_zero]
        · apply measure_mono
          intro ω hω
          rcases Set.mem_iUnion₂.mp hω with ⟨g, _, h1, h2⟩
          change rightWalk ω (n + 1) = x
          rw [rightWalk_succ, h1, h2, mul_inv_cancel_right]
      -- Measurability and factorization of `{ω | rightWalk ω n = y ∧ ω n = g}` via `Finset.range (n + 1)`.
      have hfact : ∀ (y g : F2),
          P {ω : ℕ → F2 | rightWalk ω n = y ∧ ω n = g} =
            P {ω : ℕ → F2 | rightWalk ω n = y} * μ g := by
        intro y g
        -- Restrict both sides to `∀ i < n, ω i ∈ K` (complement has measure 0!).
        let good : Set (ℕ → F2) := Set.pi (Finset.range n : Set ℕ) (fun _ => (K : Set F2))
        have hgood_compl : P goodᶜ = 0 := by
          have h1 : P good = 1 := by
            dsimp [good, P]
            rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSpace.measurableSet_top)]
            simp [hμ_K]
          rw [measure_compl (MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSpace.measurableSet_top))
            (measure_ne_top _ _), measure_univ, h1, tsub_self]
        let Fset : Finset (Fin n → K) := Finset.univ.filter (fun f =>
          (List.ofFn (fun i : Fin n => ((f i).1)⁻¹)).prod = y)
        have hwalk_eq : ∀ (ω : ℕ → F2), rightWalk ω n = (List.ofFn (fun i : Fin n => (ω i.1)⁻¹)).prod := by
          intro ω
          clear ih hAE hgood_compl Fset
          induction n with
          | zero => simp [rightWalk_zero]
          | succ m ihm =>
              rw [rightWalk_succ, ihm, List.ofFn_succ', List.prod_concat]
              rfl
        have hbox : ∀ f : Fin n → K,
            P (Set.pi (Finset.range n : Set ℕ) (fun i => if h : i < n then {(f ⟨i, h⟩).1} else Set.univ)) =
              ∏ i : Fin n, μ (f i).1 := by
          intro f
          dsimp [P]
          rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSpace.measurableSet_top)]
          rw [← Fin.prod_univ_eq_prod_range (fun i => μ.toMeasure (if h : i < n then {(f ⟨i, h⟩).1} else Set.univ)) n]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [dif_pos i.2, PMF.toMeasure_apply_singleton μ (f i).1 MeasurableSpace.measurableSet_top]
        have hbox_ext : ∀ f : Fin n → K,
            P (Set.pi (Finset.range (n + 1) : Set ℕ) (fun i =>
                if h : i < n then {(f ⟨i, h⟩).1} else {g})) =
              (∏ i : Fin n, μ (f i).1) * μ g := by
          intro f
          dsimp [P]
          rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSpace.measurableSet_top), Finset.prod_range_succ]
          rw [dif_neg (lt_irrefl n), PMF.toMeasure_apply_singleton μ g MeasurableSpace.measurableSet_top]
          congr 1
          rw [← Fin.prod_univ_eq_prod_range (fun i => μ.toMeasure (if h : i < n then {(f ⟨i, h⟩).1} else {g})) n]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [dif_pos i.2, PMF.toMeasure_apply_singleton μ (f i).1 MeasurableSpace.measurableSet_top]
        have hset1 : {ω : ℕ → F2 | rightWalk ω n = y} ∩ good =
            ⋃ f ∈ Fset, Set.pi (Finset.range n : Set ℕ) (fun i => if h : i < n then {(f ⟨i, h⟩).1} else Set.univ) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Finset.mem_coe,
            Finset.mem_range, good, Fset, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hw, hK⟩
            refine ⟨fun i => ⟨ω i.1, hK i.1 i.2⟩, ?_, fun i hi => by rw [dif_pos hi]; rfl⟩
            rw [← hwalk_eq ω]; exact hw
          · rintro ⟨f, hf, hpi⟩
            refine ⟨?_, fun i hi => ?_⟩
            · rw [hwalk_eq ω, ← hf]
              congr 1; apply congr_arg List.ofFn; funext i
              have h1 := hpi i.1 i.2
              rw [dif_pos i.2, Set.mem_singleton_iff] at h1
              rw [h1]
            · have h1 := hpi i hi
              rw [dif_pos hi, Set.mem_singleton_iff] at h1
              rw [h1]; exact (f ⟨i, hi⟩).2
        have hset2 : {ω : ℕ → F2 | rightWalk ω n = y ∧ ω n = g} ∩ good =
            ⋃ f ∈ Fset, Set.pi (Finset.range (n + 1) : Set ℕ) (fun i => if h : i < n then {(f ⟨i, h⟩).1} else {g}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Finset.mem_coe,
            Finset.mem_range, good, Fset, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hw, hwn⟩, hK⟩
            refine ⟨fun i => ⟨ω i.1, hK i.1 i.2⟩, ?_, fun i hi => ?_⟩
            · rw [← hwalk_eq ω]; exact hw
            · by_cases hin : i < n
              · rw [dif_pos hin]; rfl
              · have hieq : i = n := by omega
                rw [dif_neg hin, hieq]; exact hwn
          · rintro ⟨f, hf, hpi⟩
            refine ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
            · rw [hwalk_eq ω, ← hf]
              congr 1; apply congr_arg List.ofFn; funext i
              have h1 := hpi i.1 (Nat.lt_succ_of_lt i.2)
              rw [dif_pos i.2, Set.mem_singleton_iff] at h1
              rw [h1]
            · have h1 := hpi n (Nat.lt_succ_self n)
              rw [dif_neg (lt_irrefl n), Set.mem_singleton_iff] at h1
              exact h1
            · have h1 := hpi i (Nat.lt_succ_of_lt hi)
              rw [dif_pos hi, Set.mem_singleton_iff] at h1
              rw [h1]; exact (f ⟨i, hi⟩).2
        have hdisj1 : Set.Pairwise (Fset : Set (Fin n → K)) (fun f1 f2 => Disjoint
            (Set.pi (Finset.range n : Set ℕ) (fun i => if h : i < n then {(f1 ⟨i, h⟩).1} else Set.univ))
            (Set.pi (Finset.range n : Set ℕ) (fun i => if h : i < n then {(f2 ⟨i, h⟩).1} else Set.univ))) := by
          intro f1 _ f2 _ hne
          rw [Set.disjoint_left]
          intro ω h1 h2
          apply hne
          ext i
          have hm1 := h1 i.1 (Finset.mem_range.mpr i.2)
          have hm2 := h2 i.1 (Finset.mem_range.mpr i.2)
          dsimp only at hm1 hm2
          rw [dif_pos i.2, Set.mem_singleton_iff] at hm1 hm2
          exact hm1.symm.trans hm2
        have hdisj2 : Set.Pairwise (Fset : Set (Fin n → K)) (fun f1 f2 => Disjoint
            (Set.pi (Finset.range (n + 1) : Set ℕ) (fun i => if h : i < n then {(f1 ⟨i, h⟩).1} else {g}))
            (Set.pi (Finset.range (n + 1) : Set ℕ) (fun i => if h : i < n then {(f2 ⟨i, h⟩).1} else {g}))) := by
          intro f1 _ f2 _ hne
          rw [Set.disjoint_left]
          intro ω h1 h2
          apply hne
          ext i
          have hm1 := h1 i.1 (Finset.mem_range.mpr (Nat.lt_succ_of_lt i.2))
          have hm2 := h2 i.1 (Finset.mem_range.mpr (Nat.lt_succ_of_lt i.2))
          dsimp only at hm1 hm2
          rw [dif_pos i.2, Set.mem_singleton_iff] at hm1 hm2
          exact hm1.symm.trans hm2
        have hP_inter : ∀ A : Set (ℕ → F2), P A = P (A ∩ good) := by
          intro A
          apply le_antisymm
          · calc P A ≤ P ((A ∩ good) ∪ goodᶜ) := measure_mono (fun ω hω => by
                    by_cases hg : ω ∈ good; left; exact ⟨hω, hg⟩; right; exact hg)
              _ ≤ P (A ∩ good) + P goodᶜ := measure_union_le _ _
              _ = P (A ∩ good) := by rw [hgood_compl, add_zero]
          · exact measure_mono Set.inter_subset_left
        rw [hP_inter {ω | rightWalk ω n = y ∧ ω n = g}, hP_inter {ω | rightWalk ω n = y}, hset1, hset2]
        rw [measure_biUnion_finset hdisj1 (fun f _ => MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSpace.measurableSet_top)),
            measure_biUnion_finset hdisj2 (fun f _ => MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSpace.measurableSet_top))]
        simp_rw [hbox, hbox_ext, Finset.sum_mul]
      -- Combine using disjointness over `g ∈ K`!
      have hdisjK : Set.Pairwise (K : Set F2) (fun g1 g2 => Disjoint
          {ω : ℕ → F2 | rightWalk ω n = x * g1 ∧ ω n = g1}
          {ω : ℕ → F2 | rightWalk ω n = x * g2 ∧ ω n = g2}) := by
        intro g1 _ g2 _ hne
        rw [Set.disjoint_left]
        rintro ω ⟨_, h1⟩ ⟨_, h2⟩
        exact hne (h1.symm.trans h2)
      have hmeas_ev : ∀ g : F2, MeasurableSet {ω : ℕ → F2 | rightWalk ω n = x * g ∧ ω n = g} := by
        intro g
        have hcountF2 : Countable F2 :=
          Function.Injective.countable (fun a b (h : a.toWord = b.toWord) => by
            rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b), h])
        have hmul_m : Measurable (fun p : F2 × F2 => p.1 * p.2) := fun s _ => by
          have heq : (fun p : F2 × F2 => p.1 * p.2) ⁻¹' s =
              ⋃ p ∈ (fun p : F2 × F2 => p.1 * p.2) ⁻¹' s, ({p.1} : Set F2) ×ˢ ({p.2} : Set F2) := by
            ext ⟨a, b⟩; simp
          rw [heq]
          exact MeasurableSet.biUnion (Set.to_countable _)
            (fun _ _ => MeasurableSpace.measurableSet_top.prod MeasurableSpace.measurableSet_top)
        have hm1 : Measurable (fun ω : ℕ → F2 => rightWalk ω n) := by
          clear ih hAE hfact hdisjK
          induction n with
          | zero => simp_rw [rightWalk_zero]; exact measurable_const
          | succ m ihm =>
              simp_rw [rightWalk_succ]
              have hinv_m : Measurable (fun z : F2 => z⁻¹) := fun _ _ => MeasurableSpace.measurableSet_top
              exact hmul_m.comp (ihm.prodMk (hinv_m.comp (measurable_pi_apply m)))
        exact (hm1 (t := {x * g}) MeasurableSpace.measurableSet_top).inter
          ((measurable_pi_apply n : Measurable (fun ω : ℕ → F2 => ω n)) (t := {g}) MeasurableSpace.measurableSet_top)
      rw [hAE, measure_biUnion_finset hdisjK (fun g _ => hmeas_ev g)]
      simp_rw [hfact]
      dsimp only [P]
      simp_rw [ih]
      rw [Function.iterate_succ_apply', convOp_apply]
      have hq_supp : q.support ⊆ K.image (·⁻¹) := by
        intro g' hg'
        rw [Finsupp.mem_support_iff, hq_apply] at hg'
        by_cases hmem : g'⁻¹ ∈ K
        · exact Finset.mem_image.mpr ⟨g'⁻¹, hmem, inv_inv g'⟩
        · rw [if_neg hmem] at hg'; exact absurd rfl hg'
      have hsum_q : ∑ g' ∈ q.support, q g' * ((convOp q)^[n] (Finsupp.single 1 1)) (x * g'⁻¹) =
          ∑ g ∈ K, (μ g).toReal * ((convOp q)^[n] (Finsupp.single 1 1)) (x * g) := by
        have h1 : ∑ g' ∈ q.support, q g' * ((convOp q)^[n] (Finsupp.single 1 1)) (x * g'⁻¹) =
            ∑ g' ∈ K.image (·⁻¹), q g' * ((convOp q)^[n] (Finsupp.single 1 1)) (x * g'⁻¹) := by
          apply Finset.sum_subset hq_supp
          intro g' _ hg'; rw [Finsupp.notMem_support_iff.mp hg', zero_mul]
        rw [h1, Finset.sum_image (fun a _ b _ hab => inv_injective hab)]
        refine Finset.sum_congr rfl (fun g hg => ?_)
        rw [hq_apply, inv_inv, if_pos hg]
      rw [hsum_q, ENNReal.ofReal_sum_of_nonneg (fun g _ => mul_nonneg ENNReal.toReal_nonneg (hiter_nn n _))]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hμ_ne_top g), mul_comm]

/-- Exponential pointwise decay for any non-commuting finitely supported `μ` on `F2`. -/
private lemma rightWalk_pointwise_exp_decay {μ : PMF F2} (hfin : μ.support.Finite)
    {g₁ g₂ : F2} (hg₁ : g₁ ∈ hfin.toFinset) (hg₂ : g₂ ∈ hfin.toFinset) (hnc : g₁ * g₂ ≠ g₂ * g₁) :
    letI : MeasurableSpace F2 := ⊤
    ∃ (C0 ρ : ℝ), 0 < C0 ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (x : F2),
        Measure.infinitePi (fun _ : ℕ => μ.toMeasure) {ω : ℕ → F2 | rightWalk ω n = x} ≤
          ENNReal.ofReal (C0 * ρ ^ n) := by
  classical
  let : MeasurableSpace F2 := ⊤
  let K : Finset F2 := hfin.toFinset
  let q : F2 →₀ ℝ := ∑ g ∈ K, (μ g).toReal • Finsupp.single g⁻¹ 1
  have hμ_ne_top : ∀ g : F2, μ g ≠ ⊤ := fun g => ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one μ g) ENNReal.one_lt_top)
  have hq_apply : ∀ g' : F2, q g' = if g'⁻¹ ∈ K then (μ g'⁻¹).toReal else 0 := by
    intro g'
    dsimp [q]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hrew : ∀ g : F2, (if g⁻¹ = g' then (μ g).toReal else 0) = if g = g'⁻¹ then (μ g).toReal else 0 := by
      intro g; by_cases h : g = g'⁻¹
      · subst h; simp
      · have h' : g⁻¹ ≠ g' := fun heq => h (by rw [← heq, inv_inv])
        simp [h, h']
    simp_rw [hrew]
    rw [Finset.sum_ite_eq' K g'⁻¹]
  have hq_nn : ∀ g', 0 ≤ q g' := fun g' => by rw [hq_apply]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
  have hq_sum : ∑ g' ∈ q.support, q g' = 1 := by
    have hsub : q.support ⊆ K.image (·⁻¹) := by
      intro g' hg'
      rw [Finsupp.mem_support_iff, hq_apply] at hg'
      by_cases hm : g'⁻¹ ∈ K
      · exact Finset.mem_image.mpr ⟨g'⁻¹, hm, inv_inv g'⟩
      · rw [if_neg hm] at hg'; exact absurd rfl hg'
    have h1 : ∑ g' ∈ q.support, q g' = ∑ g' ∈ K.image (·⁻¹), q g' := by
      apply Finset.sum_subset hsub; intro g' _ hg'; exact Finsupp.notMem_support_iff.mp hg'
    rw [h1, Finset.sum_image (fun a _ b _ hab => inv_injective hab)]
    have hcongr : ∑ g ∈ K, q g⁻¹ = ∑ g ∈ K, (μ g).toReal :=
      Finset.sum_congr rfl (fun g hg => by rw [hq_apply, inv_inv, if_pos hg])
    rw [hcongr, ← ENNReal.toReal_sum (fun g _ => hμ_ne_top g)]
    have htsum : ∑ g ∈ K, μ g = ∑' g : F2, μ g := by
      rw [tsum_eq_sum]; intro g hg
      exact (PMF.apply_eq_zero_iff μ g).mpr (fun hm => hg (hfin.mem_toFinset.mpr hm))
    rw [htsum, μ.tsum_coe, ENNReal.toReal_one]
  have hh₁_pos : 0 < q g₁⁻¹ := by
    rw [hq_apply, inv_inv, if_pos hg₁]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff μ g₁).mp (hfin.mem_toFinset.mp hg₁)) (hμ_ne_top g₁)
  have hh₂_pos : 0 < q g₂⁻¹ := by
    rw [hq_apply, inv_inv, if_pos hg₂]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff μ g₂).mp (hfin.mem_toFinset.mp hg₂)) (hμ_ne_top g₂)
  have hnc' : g₁⁻¹ * g₂⁻¹ ≠ g₂⁻¹ * g₁⁻¹ := fun h => hnc (by
    have := congr_arg Inv.inv h; simpa [mul_inv_rev] using this.symm)
  obtain ⟨k, ρ0, hk1, hρ0_pos, hρ0_lt1, hcontr⟩ := exists_convOp_contraction hq_nn hq_sum hh₁_pos hh₂_pos hnc'
  have hiter_le : ∀ r (φ : F2 →₀ ℝ), l2sq ((convOp q)^[r] φ) ≤ l2sq φ := by
    intro r
    induction r with
    | zero => intro φ; exact le_rfl
    | succ r ih =>
        intro φ
        rw [Function.iterate_succ_apply']
        exact (l2sq_convOp_le hq_nn hq_sum _).trans (ih φ)
  have hiter_mul : ∀ m (φ : F2 →₀ ℝ), l2sq ((convOp q)^[k * m] φ) ≤ ρ0 ^ m * l2sq φ := by
    intro m
    induction m with
    | zero => intro φ; simp
    | succ m ih =>
        intro φ
        rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, pow_succ]
        calc l2sq ((convOp q)^[k] ((convOp q)^[k * m] φ))
            ≤ ρ0 * l2sq ((convOp q)^[k * m] φ) := hcontr _
          _ ≤ ρ0 * (ρ0 ^ m * l2sq φ) := mul_le_mul_of_nonneg_left (ih φ) (le_of_lt hρ0_pos)
          _ = ρ0 ^ m * ρ0 * l2sq φ := by ring
  set ρ : ℝ := ρ0 ^ ((1 : ℝ) / (2 * (k : ℝ)))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hρ0_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (le_of_lt hρ0_pos) hρ0_lt1 (by positivity)
  set C0 : ℝ := 1 / Real.sqrt ρ0
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨C0, ρ, hC0_pos, hρ_pos, hρ_lt1, fun n x => ?_⟩
  rw [rightWalk_law_eq_iter hfin n x]
  apply ENNReal.ofReal_le_ofReal
  set φn : F2 →₀ ℝ := (convOp q)^[n] (Finsupp.single 1 1)
  have hl2_1 : l2sq (Finsupp.single (1 : F2) (1 : ℝ)) = 1 := by simp [l2sq]
  have hdiv_eq : n = n % k + k * (n / k) := by
    have := Nat.mod_add_div n k; omega
  have hl2_n : l2sq φn ≤ ρ0 ^ (n / k) := by
    dsimp [φn]
    conv_lhs => rw [hdiv_eq, Function.iterate_add_apply]
    calc l2sq ((convOp q)^[n % k] ((convOp q)^[k * (n / k)] (Finsupp.single 1 1)))
        ≤ l2sq ((convOp q)^[k * (n / k)] (Finsupp.single 1 1)) := hiter_le _ _
      _ ≤ ρ0 ^ (n / k) * l2sq (Finsupp.single 1 1) := hiter_mul _ _
      _ = ρ0 ^ (n / k) := by rw [hl2_1, mul_one]
  have hsq_le : (φn x) ^ 2 ≤ (C0 * ρ ^ n) ^ 2 := by
    have h1 : (φn x) ^ 2 ≤ ρ0 ^ ((n / k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact (sq_le_l2sq φn x).trans hl2_n
    have h2 : (C0 * ρ ^ n) ^ 2 = ρ0 ^ (((n : ℝ) / (k : ℝ)) - 1) := by
      dsimp [C0, ρ]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hρ0_pos), ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ0_pos),
        ← Real.rpow_mul (le_of_lt hρ0_pos)]
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hρ0_pos]
      congr 1
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne]
      ring
    rw [h2]
    refine h1.trans (Real.rpow_le_rpow_of_exponent_ge hρ0_pos (le_of_lt hρ0_lt1) ?_)
    have hnat : n < k * (n / k + 1) := by
      have := Nat.mod_add_div n k
      have hmod : n % k < k := Nat.mod_lt n (by omega)
      nlinarith
    have hreal : (n : ℝ) ≤ (k : ℝ) * ((n / k : ℕ) + 1) := by exact_mod_cast le_of_lt hnat
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    linarith
  have hnn : 0 ≤ C0 * ρ ^ n := by positivity
  nlinarith [sq_nonneg (φn x - C0 * ρ ^ n)]

/-- `ZeroSpeed fTM μ` holds for EVERY finitely supported `μ : PMF F2`! -/
private lemma zeroSpeed_fTM_of_finite (μ : PMF F2) (hfin : μ.support.Finite) :
    OMA.S_mo_211438.ZeroSpeed fTM μ := by
  classical
  let : MeasurableSpace F2 := ⊤
  let K : Finset F2 := hfin.toFinset
  let P : Measure (ℕ → F2) := Measure.infinitePi (fun _ : ℕ => μ.toMeasure)
  -- Full-measure event `ΩK = {ω | ∀ m, ω m ∈ K}`.
  let ΩK : Set (ℕ → F2) := Set.univ.pi (fun _ : ℕ => (K : Set F2))
  have hμ_K : μ.toMeasure (K : Set F2) = 1 := by
    rw [PMF.toMeasure_apply_finset]
    have htsum : ∑ g ∈ K, μ g = ∑' g : F2, μ g := by
      rw [tsum_eq_sum]; intro g hg
      exact (PMF.apply_eq_zero_iff μ g).mpr (fun hm => hg (hfin.mem_toFinset.mpr hm))
    rw [htsum, μ.tsum_coe]
  have hΩK_meas : MeasurableSet ΩK :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => MeasurableSpace.measurableSet_top)
  have hP_ΩK : P ΩK = 1 := by
    dsimp [P, ΩK]
    rw [Measure.infinitePi_pi_univ _ (fun _ => MeasurableSpace.measurableSet_top)]
    simp [hμ_K]
  have hae_ΩK : ∀ᵐ ω ∂P, ω ∈ ΩK := by
    rw [ae_iff]
    change P ΩKᶜ = 0
    rw [measure_compl hΩK_meas (measure_ne_top _ _), measure_univ, hP_ΩK, tsub_self]
  by_cases hcomm : ∀ g ∈ K, ∀ h ∈ K, g * h = h * g
  · -- Case 1: `K` pairwise commutes ⇒ `fTM (position ω n)` is uniformly bounded on `ΩK`!
    let Bconst : ℝ := ∑ g ∈ K, 5 * (g.toWord.length : ℝ)
    have hbd : ∀ ω ∈ ΩK, ∀ n : ℕ, fTM (OMA.S_mo_211438.position ω n) ≤ Bconst := by
      intro ω hω n
      -- Express `position ω n` as `∏ g ∈ K, g ^ (count g n)` using commutativity on `K`!
      let cnt : F2 → ℕ → ℕ := fun g m => (Finset.range m).filter (fun i => ω i = g) |>.card
      have hprod_eq : ∀ m : ℕ, OMA.S_mo_211438.position ω m = (K.toList.map (fun g => g ^ cnt g m)).prod := by
        have hcomm_pow : ∀ (a : F2), a ∈ K → ∀ (L : List F2), (∀ b ∈ L, b ∈ K) →
            ∀ (e : F2 → ℕ), a * (L.map (fun g => g ^ e g)).prod = (L.map (fun g => g ^ e g)).prod * a := by
          intro a ha L hL e
          induction L with
          | nil => simp
          | cons b L ih =>
              simp only [List.map_cons, List.prod_cons]
              have hab : a * b ^ e b = b ^ e b * a :=
                Commute.pow_right (hcomm a ha b (hL b List.mem_cons_self)) (e b)
              calc a * (b ^ e b * (L.map (fun g => g ^ e g)).prod)
                  = (a * b ^ e b) * (L.map (fun g => g ^ e g)).prod := (mul_assoc _ _ _).symm
                _ = (b ^ e b * a) * (L.map (fun g => g ^ e g)).prod := by rw [hab]
                _ = b ^ e b * (a * (L.map (fun g => g ^ e g)).prod) := mul_assoc _ _ _
                _ = b ^ e b * ((L.map (fun g => g ^ e g)).prod * a) := by rw [ih (fun c hc => hL c (List.mem_cons_of_mem b hc))]
                _ = (b ^ e b * (L.map (fun g => g ^ e g)).prod) * a := (mul_assoc _ _ _).symm
        intro m
        induction m with
        | zero =>
            have h0 : ∀ g : F2, cnt g 0 = 0 := fun _ => by simp [cnt]
            simp only [OMA.S_mo_211438.position, h0, pow_zero]
            have hall1 : ∀ x ∈ K.toList.map (fun _ : F2 => (1 : F2)), x = 1 := by
              intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
            exact (List.prod_eq_one hall1).symm
        | succ m ihm =>
            simp only [OMA.S_mo_211438.position, ihm]
            have hwm : ω m ∈ K := hω m trivial
            have hcnt_succ : ∀ g : F2, cnt g (m + 1) = if ω m = g then cnt g m + 1 else cnt g m := by
              intro g; dsimp [cnt]; rw [Finset.range_add_one, Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (by simp)]
              · rfl
            -- Induction on a nodup list `L` containing `ω m` (with elements in `K`):
            have hstep_list : ∀ (L : List F2), L.Nodup → (∀ b ∈ L, b ∈ K) → ω m ∈ L →
                ω m * (L.map (fun g => g ^ cnt g m)).prod = (L.map (fun g => g ^ cnt g (m + 1))).prod := by
              intro L hnd hLK hmem
              induction L with
              | nil => cases hmem
              | cons b rest ihr =>
                  simp only [List.map_cons, List.prod_cons]
                  rcases List.nodup_cons.mp hnd with ⟨hb_not, hnd_rest⟩
                  have hrestK : ∀ c ∈ rest, c ∈ K := fun c hc => hLK c (List.mem_cons_of_mem b hc)
                  by_cases hbw : ω m = b
                  · subst hbw
                    have hrest_eq : rest.map (fun g => g ^ cnt g (m + 1)) = rest.map (fun g => g ^ cnt g m) := by
                      refine List.map_congr_left (fun g hg => ?_)
                      have hne : ω m ≠ g := fun heq => hb_not (heq ▸ hg)
                      rw [hcnt_succ g, if_neg hne]
                    rw [hcnt_succ (ω m), if_pos rfl, hrest_eq, ← mul_assoc, ← pow_succ']
                  · have hmem_rest : ω m ∈ rest := (List.mem_cons.mp hmem).resolve_left hbw
                    rw [hcnt_succ b, if_neg hbw]
                    have hcb : ω m * b ^ cnt b m = b ^ cnt b m * ω m :=
                      Commute.pow_right (hcomm (ω m) hwm b (hLK b List.mem_cons_self)) (cnt b m)
                    calc ω m * (b ^ cnt b m * (rest.map (fun g => g ^ cnt g m)).prod)
                        = (ω m * b ^ cnt b m) * (rest.map (fun g => g ^ cnt g m)).prod := (mul_assoc _ _ _).symm
                      _ = b ^ cnt b m * (ω m * (rest.map (fun g => g ^ cnt g m)).prod) := by rw [hcb, mul_assoc]
                      _ = b ^ cnt b m * (rest.map (fun g => g ^ cnt g (m + 1))).prod := by
                          rw [ihr hnd_rest hrestK hmem_rest]
            exact hstep_list K.toList (Finset.nodup_toList K) (fun b hb => Finset.mem_toList.mp hb)
              (Finset.mem_toList.mpr hwm)
      rw [hprod_eq n]
      calc fTM (K.toList.map (fun g => g ^ cnt g n)).prod
          ≤ ((K.toList.map (fun g => g ^ cnt g n)).map fTM).sum := fTM_list_prod_le _
        _ = (K.toList.map (fun g => fTM (g ^ cnt g n))).sum := by rw [List.map_map]; rfl
        _ ≤ (K.toList.map (fun g => 5 * (g.toWord.length : ℝ))).sum := by
            have hle : ∀ L : List F2, (L.map (fun g => fTM (g ^ cnt g n))).sum ≤
                (L.map (fun g => 5 * (g.toWord.length : ℝ))).sum := by
              intro L
              induction L with
              | nil => simp
              | cons a L ihL =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_le_add (fTM_pow_le a (cnt a n)) ihL
            exact hle K.toList
        _ = Bconst := by
              dsimp [Bconst]
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
              rfl
    filter_upwards [hae_ΩK] with ω hω
    refine squeeze_zero (fun n => div_nonneg (fTM_nonneg _) (Nat.cast_nonneg n))
      (fun n => by
        by_cases hn : n = 0
        · subst hn; simp
        · exact div_le_div_of_nonneg_right (hbd ω hω n) (Nat.cast_nonneg n))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  · -- Case 2: `∃ g₁ ∈ K, ∃ g₂ ∈ K, g₁ * g₂ ≠ g₂ * g₁` ⇒ exponential decay + Green function + Borel-Cantelli!
    push Not at hcomm
    rcases hcomm with ⟨g₁, hg₁, g₂, hg₂, hnc⟩
    obtain ⟨C0, ρ, hC0_pos, hρ_pos, hρ_lt1, hdecay⟩ := rightWalk_pointwise_exp_decay hfin hg₁ hg₂ hnc
    set R : ℕ := max 1 (K.sup (fun g => g.toWord.length))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_bound : ∀ g ∈ K, g⁻¹.toWord.length ≤ R := fun g hg => by
      rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      exact le_trans (Finset.le_sup (f := fun x : F2 => x.toWord.length) hg) (le_max_right 1 _)
    have hwalk_len : ∀ ω ∈ ΩK, ∀ t : ℕ, (rightWalk ω t).toWord.length ≤ t * R := by
      intro ω hω t
      induction t with
      | zero => simp [rightWalk_zero]
      | succ t iht =>
          rw [rightWalk_succ]
          have h1 : (rightWalk ω t * (ω t)⁻¹).toWord.length ≤
              (rightWalk ω t).toWord.length + (ω t)⁻¹.toWord.length :=
            FreeGroup.norm_mul_le _ _
          have h2 : (ω t)⁻¹.toWord.length ≤ R := hR_bound (ω t) (hω t trivial)
          nlinarith
    -- Geometric tail bound: `η = ρ ^ (1 / R) < 1`.
    set η : ℝ := ρ ^ ((1 : ℝ) / (R : ℝ))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hρ_pos _
    have hη_lt1 : η < 1 := Real.rpow_lt_one (le_of_lt hρ_pos) hρ_lt1 (by positivity)
    set C2 : ℝ := ((ballF2 R).card : ℝ) * (C0 / (1 - ρ))
    have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
    -- Prefix Green-function bound: `P {ω ∈ ΩK | w <+: (rightWalk ω m).toWord} ≤ ofReal (C2 * η ^ w.length)`.
    have hprob_prefix : ∀ (w : List (Fin 2 × Bool)), 1 ≤ w.length → ∀ (m : ℕ),
        P {ω | ω ∈ ΩK ∧ w <+: (rightWalk ω m).toWord} ≤ ENNReal.ofReal (C2 * η ^ w.length) := by
      intro w hw1 m
      set tmin : ℕ := (w.length + R - 1) / R
      have htmin_le : (w.length : ℝ) / (R : ℝ) ≤ (tmin : ℝ) := by
        have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
        rw [div_le_iff₀ hR_pos]
        have hnat : w.length ≤ tmin * R := by
          dsimp [tmin]
          have hdm := Nat.div_add_mod (w.length + R - 1) R
          have hmod : (w.length + R - 1) % R < R := Nat.mod_lt _ (by omega)
          have hsub : w.length + R - 1 + 1 = w.length + R := by omega
          have hcomm : R * ((w.length + R - 1) / R) = (w.length + R - 1) / R * R := Nat.mul_comm _ _
          omega
        exact_mod_cast hnat
      have hsub : {ω | ω ∈ ΩK ∧ w <+: (rightWalk ω m).toWord} ⊆
          ⋃ s ∈ ballF2 R, ⋃ t ∈ Finset.Icc tmin m, {ω | rightWalk ω t = FreeGroup.mk w * s} := by
        intro ω ⟨hωK, hpre⟩
        have hex : ∃ t : ℕ, w <+: (rightWalk ω t).toWord := ⟨m, hpre⟩
        let t := Nat.find hex
        have ht_spec : w <+: (rightWalk ω t).toWord := Nat.find_spec hex
        have ht_le : t ≤ m := Nat.find_min' hex hpre
        have ht_pos : 1 ≤ t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          rw [ht0, rightWalk_zero, FreeGroup.toWord_one] at ht_spec
          have := ht_spec.length_le; rw [List.length_nil] at this; omega
        have ht_prev : ¬ (w <+: (rightWalk ω (t - 1)).toWord) :=
          Nat.find_min hex (by omega)
        have hstep_eq : rightWalk ω t = rightWalk ω (t - 1) * (ω (t - 1))⁻¹ := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this, rightWalk_succ]
        rw [hstep_eq] at ht_spec
        obtain ⟨s, hs_eq, hs_len⟩ := first_hit_tail_bound ht_prev ht_spec
        rw [← hstep_eq] at hs_eq
        have hs_leR : s.length ≤ R := le_trans (le_of_lt hs_len) (hR_bound (ω (t - 1)) (hωK (t - 1) trivial))
        have hs_red : FreeGroup.IsReduced s :=
          isReduced_of_subword (FreeGroup.isReduced_toWord (x := rightWalk ω t)) ⟨w, [], by simp [hs_eq]⟩
        have hmk_s_mem : FreeGroup.mk s ∈ ballF2 R :=
          mem_ballF2_of_length_le (by rw [FreeGroup.toWord_mk, hs_red.reduce_eq]; exact hs_leR)
        have ht_ge : tmin ≤ t := by
          have hw_le_tR : w.length ≤ t * R := by
            calc w.length ≤ (rightWalk ω t).toWord.length := by rw [hs_eq, List.length_append]; omega
              _ ≤ t * R := hwalk_len ω hωK t
          dsimp [tmin]
          have hlt : (w.length + R - 1) / R < t + 1 := by
            apply Nat.div_lt_of_lt_mul
            have hcomm : t * R = R * t := Nat.mul_comm t R
            have hsucc : R * (t + 1) = R * t + R := Nat.mul_succ R t
            omega
          omega
        refine Set.mem_biUnion hmk_s_mem (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨ht_ge, ht_le⟩) ?_)
        change rightWalk ω t = FreeGroup.mk w * FreeGroup.mk s
        rw [← FreeGroup.mk_toWord (x := rightWalk ω t), hs_eq, FreeGroup.mul_mk]
      have hgeom : ∑ t ∈ Finset.Icc tmin m, C0 * ρ ^ t ≤ (C0 / (1 - ρ)) * η ^ w.length := by
        have h1 : ∑ t ∈ Finset.Icc tmin m, ρ ^ t ≤ ρ ^ tmin / (1 - ρ) := by
          have hsub_sum : (1 - ρ) * ∑ t ∈ Finset.Icc tmin m, ρ ^ t ≤ ρ ^ tmin := by
            by_cases hle : tmin ≤ m
            · have htele : (1 - ρ) * ∑ j ∈ Finset.range (m - tmin + 1), ρ ^ (tmin + j) =
                  ρ ^ tmin - ρ ^ (m + 1) := by
                have hpull : ∑ j ∈ Finset.range (m - tmin + 1), ρ ^ (tmin + j) =
                    ρ ^ tmin * ∑ j ∈ Finset.range (m - tmin + 1), ρ ^ j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by rw [pow_add])
                rw [hpull, mul_left_comm, mul_comm (1 - ρ), geom_sum_mul_neg]
                have : tmin + (m - tmin + 1) = m + 1 := by omega
                rw [mul_sub, mul_one, ← pow_add, this]
              have hbij : ∑ t ∈ Finset.Icc tmin m, ρ ^ t =
                  ∑ j ∈ Finset.range (m - tmin + 1), ρ ^ (tmin + j) := by
                refine Finset.sum_bij (fun t _ => t - tmin)
                  (fun t ht => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega))
                  (fun a ha b hb hab => by rw [Finset.mem_Icc] at ha hb; omega)
                  (fun j hj => ⟨tmin + j, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
                  (fun t ht => by rw [Finset.mem_Icc] at ht; congr 1; omega)
              rw [hbij, htele]
              linarith [pow_nonneg (le_of_lt hρ_pos) (m + 1)]
            · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, mul_zero]
              exact pow_nonneg (le_of_lt hρ_pos) tmin
          exact (le_div_iff₀ (sub_pos.mpr hρ_lt1)).mpr (by linarith)
        have hpow_le : ρ ^ tmin ≤ η ^ w.length := by
          dsimp [η]
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]
          refine Real.rpow_le_rpow_of_exponent_ge hρ_pos (le_of_lt hρ_lt1) ?_
          rw [one_div, inv_mul_eq_div]
          exact htmin_le
        calc ∑ t ∈ Finset.Icc tmin m, C0 * ρ ^ t
            = C0 * ∑ t ∈ Finset.Icc tmin m, ρ ^ t := (Finset.mul_sum _ _ _).symm
          _ ≤ C0 * (ρ ^ tmin / (1 - ρ)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hC0_pos)
          _ = (C0 / (1 - ρ)) * ρ ^ tmin := by ring
          _ ≤ (C0 / (1 - ρ)) * η ^ w.length := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      calc P {ω | ω ∈ ΩK ∧ w <+: (rightWalk ω m).toWord}
          ≤ P (⋃ s ∈ ballF2 R, ⋃ t ∈ Finset.Icc tmin m, {ω | rightWalk ω t = FreeGroup.mk w * s}) :=
              measure_mono hsub
        _ ≤ ∑ s ∈ ballF2 R, P (⋃ t ∈ Finset.Icc tmin m, {ω | rightWalk ω t = FreeGroup.mk w * s}) :=
              measure_biUnion_finset_le _ _
        _ ≤ ∑ s ∈ ballF2 R, ∑ t ∈ Finset.Icc tmin m, P {ω | rightWalk ω t = FreeGroup.mk w * s} :=
              Finset.sum_le_sum (fun _ _ => measure_biUnion_finset_le _ _)
        _ ≤ ∑ _s ∈ ballF2 R, ∑ t ∈ Finset.Icc tmin m, ENNReal.ofReal (C0 * ρ ^ t) :=
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun t _ => hdecay t _))
        _ = ∑ _s ∈ ballF2 R, ENNReal.ofReal (∑ t ∈ Finset.Icc tmin m, C0 * ρ ^ t) := by
              refine Finset.sum_congr rfl (fun _ _ =>
                (ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity)).symm)
        _ ≤ ∑ _s ∈ ballF2 R, ENNReal.ofReal ((C0 / (1 - ρ)) * η ^ w.length) :=
              Finset.sum_le_sum (fun _ _ => ENNReal.ofReal_le_ofReal hgeom)
        _ = ENNReal.ofReal (C2 * η ^ w.length) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              dsimp [C2]; congr 1; ring
    -- Union bound for `P {ω ∈ ΩK | L ≤ maxTMWord (rightWalk ω n).toWord}` when `R + 1 ≤ L`!
    set C3 : ℝ := ((ballF2 R).card : ℝ) * ((R + 1 : ℕ) : ℝ) * 16 * C2 / (η ^ R)
    have hprob_fTM : ∀ (n L : ℕ), R + 1 ≤ L →
        P {ω | ω ∈ ΩK ∧ L ≤ maxTMWord (rightWalk ω n).toWord} ≤
          ENNReal.ofReal (C3 * ((n + 1 : ℝ) * (L : ℝ) ^ 2 * η ^ L)) := by
      intro n L hLR
      -- Build the finite set of candidate prefixes `p ++ u_tail` of length `≥ L - R`!
      let candSet : Finset (List (Fin 2 × Bool)) :=
        (ballF2 R).biUnion (fun p =>
          (Finset.range (R + 1)).biUnion (fun r =>
            (tmWords (L - r)).image (fun u => p.toWord ++ List.ofFn (fun j : Fin (L - r) => tmLetter (u j)))))
      have hcand_card : (candSet.card : ℝ) ≤ ((ballF2 R).card : ℝ) * ((R + 1 : ℕ) : ℝ) * (16 * (L : ℝ) ^ 2) := by
        have hnat : candSet.card ≤ (ballF2 R).card * ((R + 1) * (16 * L ^ 2)) := by
          calc candSet.card
              ≤ ∑ p ∈ ballF2 R, ((Finset.range (R + 1)).biUnion (fun r =>
                  (tmWords (L - r)).image (fun u => p.toWord ++ List.ofFn (fun j : Fin (L - r) => tmLetter (u j))))).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ ballF2 R, ∑ r ∈ Finset.range (R + 1), (tmWords (L - r)).card := by
                  refine Finset.sum_le_sum (fun p _ => ?_)
                  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun r _ => Finset.card_image_le))
            _ ≤ ∑ _p ∈ ballF2 R, ∑ _r ∈ Finset.range (R + 1), (16 * L ^ 2) := by
                  refine Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun r hr => ?_))
                  have hrR : r ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
                  have hLr1 : 1 ≤ L - r := by omega
                  calc (tmWords (L - r)).card ≤ 16 * (L - r) ^ 2 := card_tmWords_le (L - r) hLr1
                    _ ≤ 16 * L ^ 2 := by nlinarith [Nat.sub_le L r]
            _ = (ballF2 R).card * ((R + 1) * (16 * L ^ 2)) := by simp
        have hcast : (candSet.card : ℝ) ≤ (((ballF2 R).card * ((R + 1) * (16 * L ^ 2)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        push_cast at hcast ⊢
        linarith
      have hcand_len : ∀ w ∈ candSet, L - R ≤ w.length := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨p, _, hw1⟩
        rcases Finset.mem_biUnion.mp hw1 with ⟨r, hr, hw2⟩
        rcases Finset.mem_image.mp hw2 with ⟨u, _, rfl⟩
        have hrR : r ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        simp only [List.length_append, List.length_ofFn]
        omega
      -- Inclusion into the finite union over `t0 ∈ range (n + 1)` and `w ∈ candSet`!
      have hsub_ev : {ω | ω ∈ ΩK ∧ L ≤ maxTMWord (rightWalk ω n).toWord} ⊆
          ⋃ t0 ∈ Finset.range (n + 1), ⋃ w ∈ candSet,
            {ω | (fun m => ω (m + t0)) ∈ ΩK ∧ w <+: (rightWalk (fun m => ω (m + t0)) (n - t0)).toWord} := by
        intro ω ⟨hωK, hL_le⟩
        obtain ⟨u, hu_len, hu_inf, hu_tm⟩ := (le_maxTMWord_iff _ L).mp hL_le
        rcases hu_inf with ⟨v0, tail, hword_eq⟩
        have hv0_pre : v0 <+: (rightWalk ω n).toWord := ⟨u ++ tail, by rw [← List.append_assoc]; exact hword_eq⟩
        have hex_t0 : ∃ t : ℕ, v0 <+: (rightWalk ω t).toWord := ⟨n, hv0_pre⟩
        let t0 := Nat.find hex_t0
        have ht0_pre : v0 <+: (rightWalk ω t0).toWord := Nat.find_spec hex_t0
        have ht0_le : t0 ≤ n := Nat.find_min' hex_t0 hv0_pre
        -- Show `(rightWalk ω t0)⁻¹ * FreeGroup.mk v0 = FreeGroup.mk s` with `s.length ≤ R`!
        have hs_ex : ∃ s : List (Fin 2 × Bool), FreeGroup.IsReduced s ∧ s.length ≤ R ∧
            (rightWalk ω t0)⁻¹ * FreeGroup.mk v0 = FreeGroup.mk s := by
          by_cases ht00 : t0 = 0
          · have hv0_nil : v0 = [] := by
              rw [ht00, rightWalk_zero, FreeGroup.toWord_one] at ht0_pre
              exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ht0_pre.length_le)
            exact ⟨[], FreeGroup.IsReduced.nil, Nat.zero_le R, by simp [ht00, hv0_nil, rightWalk_zero, FreeGroup.one_eq_mk]⟩
          · have hprev : ¬ (v0 <+: (rightWalk ω (t0 - 1)).toWord) := Nat.find_min hex_t0 (by omega)
            have hstep : rightWalk ω t0 = rightWalk ω (t0 - 1) * (ω (t0 - 1))⁻¹ := by
              have : t0 = (t0 - 1) + 1 := by omega
              conv_lhs => rw [this, rightWalk_succ]
            rw [hstep] at ht0_pre
            obtain ⟨s0, hs0_eq, hs0_len⟩ := first_hit_tail_bound hprev ht0_pre
            rw [← hstep] at hs0_eq
            have hs0_red : FreeGroup.IsReduced s0 :=
              isReduced_of_subword (FreeGroup.isReduced_toWord (x := rightWalk ω t0)) ⟨v0, [], by simp [hs0_eq]⟩
            have hinv_red : FreeGroup.IsReduced (FreeGroup.invRev s0) := by
              rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev, hs0_red.reduce_eq]
            refine ⟨FreeGroup.invRev s0, hinv_red, by
              rw [FreeGroup.invRev_length]
              exact le_trans (le_of_lt hs0_len) (hR_bound (ω (t0 - 1)) (hωK (t0 - 1) trivial)), ?_⟩
            have hmk_t0 : rightWalk ω t0 = FreeGroup.mk v0 * FreeGroup.mk s0 := by
              rw [← FreeGroup.mk_toWord (x := rightWalk ω t0), hs0_eq, FreeGroup.mul_mk]
            rw [hmk_t0, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← FreeGroup.inv_mk]
        obtain ⟨s, hs_red, hs_len, hs_eq⟩ := hs_ex
        -- Now evaluate `rightWalk (fun m => ω (m + t0)) (n - t0) = FreeGroup.mk s * FreeGroup.mk (u ++ tail)`!
        have hshift_eq : rightWalk (fun m => ω (m + t0)) (n - t0) = FreeGroup.mk s * FreeGroup.mk (u ++ tail) := by
          rw [← rightWalk_add, Nat.add_sub_of_le ht0_le]
          have hmk_n : rightWalk ω n = FreeGroup.mk v0 * FreeGroup.mk (u ++ tail) := by
            rw [← FreeGroup.mk_toWord (x := rightWalk ω n), ← hword_eq, List.append_assoc, FreeGroup.mul_mk]
          rw [hmk_n, ← mul_assoc, hs_eq]
        have hut_red : FreeGroup.IsReduced (u ++ tail) :=
          isReduced_of_subword FreeGroup.isReduced_toWord ⟨v0, [], by rw [← hword_eq, List.append_assoc]; simp⟩
        obtain ⟨p, q, c, hp, hq, hred⟩ := reduce_append_split hs_red hut_red
        have hshift_word : (rightWalk (fun m => ω (m + t0)) (n - t0)).toWord = p ++ q := by
          rw [hshift_eq, FreeGroup.mul_mk, FreeGroup.toWord_mk, hred]
        have hc_leR : c.length ≤ R := by
          have := congr_arg List.length hp; rw [List.length_append] at this; omega
        have hp_leR : p.length ≤ R := by
          have := congr_arg List.length hp; rw [List.length_append] at this; omega
        have hp_red : FreeGroup.IsReduced p := isReduced_of_subword hs_red ⟨[], c, by simp [hp]⟩
        set r := c.length
        have hdrop_pre : u.drop r <+: q := by
          have h1 := congr_arg (List.drop r) hq
          rw [List.drop_append_of_le_length (by omega), List.drop_left' (by rw [FreeGroup.invRev_length])] at h1
          exact ⟨tail, h1⟩
        have hu_drop_tm : IsTMFactor (u.drop r) :=
          isTMFactor_infix hu_tm (List.drop_suffix r u).isInfix
        rcases hu_drop_tm with ⟨i0, hi0⟩
        have hulen_drop : (u.drop r).length = L - r := by rw [List.length_drop, hu_len]
        let uBin : Fin (L - r) → Bool := fun j => tm (i0 + j.1)
        have huBin_mem : uBin ∈ tmWords (L - r) := by
          simp only [tmWords, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i0, fun _ => rfl⟩
        have hu_drop_eq : u.drop r = List.ofFn (fun j : Fin (L - r) => tmLetter (uBin j)) := by
          apply List.ext_getElem (by rw [hulen_drop, List.length_ofFn])
          intro j hj1 hj2
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hj1, hi0, List.getElem?_ofFn, dif_pos hj1]
          simp [uBin]
        let pElem : F2 := FreeGroup.mk p
        have hpElem_mem : pElem ∈ ballF2 R :=
          mem_ballF2_of_length_le (by dsimp [pElem]; rw [hp_red.reduce_eq]; exact hp_leR)
        have hpElem_word : pElem.toWord = p := by dsimp [pElem]; rw [hp_red.reduce_eq]
        let wCand : List (Fin 2 × Bool) := pElem.toWord ++ List.ofFn (fun j : Fin (L - r) => tmLetter (uBin j))
        have hwCand_mem : wCand ∈ candSet :=
          Finset.mem_biUnion.mpr ⟨pElem, hpElem_mem,
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hc_leR),
              Finset.mem_image.mpr ⟨uBin, huBin_mem, rfl⟩⟩⟩
        refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le ht0_le))
          (Set.mem_biUnion hwCand_mem ⟨fun m _ => hωK (m + t0) trivial, ?_⟩)
        rw [hshift_word]
        dsimp [wCand]
        rw [hpElem_word, ← hu_drop_eq]
        exact List.prefix_append_right_inj p |>.mpr hdrop_pre
      -- Apply shift invariance + `hprob_prefix` to each `(t0, w)`!
      have hterm : ∀ t0 ∈ Finset.range (n + 1), ∀ w ∈ candSet,
          P {ω | (fun m => ω (m + t0)) ∈ ΩK ∧ w <+: (rightWalk (fun m => ω (m + t0)) (n - t0)).toWord} ≤
            ENNReal.ofReal (C2 * η ^ (L - R)) := by
        intro t0 _ w hw
        have hlen_w : L - R ≤ w.length := hcand_len w hw
        have hlen_1 : 1 ≤ w.length := by omega
        -- Shift invariance of `P`!
        let sh : (ℕ → F2) → (ℕ → F2) := fun ω m => ω (m + t0)
        have hmeas_sh : Measurable sh := measurable_pi_lambda _ (fun m => measurable_pi_apply (m + t0))
        have hmeas_target : MeasurableSet {ω : ℕ → F2 | ω ∈ ΩK ∧ w <+: (rightWalk ω (n - t0)).toWord} := by
          have hcountF2 : Countable F2 :=
            Function.Injective.countable (fun a b (h : a.toWord = b.toWord) => by
              rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b), h])
          have hmul_m : Measurable (fun p : F2 × F2 => p.1 * p.2) := fun s _ => by
            have heq : (fun p : F2 × F2 => p.1 * p.2) ⁻¹' s =
                ⋃ p ∈ (fun p : F2 × F2 => p.1 * p.2) ⁻¹' s, ({p.1} : Set F2) ×ˢ ({p.2} : Set F2) := by
              ext ⟨a, b⟩; simp
            rw [heq]
            exact MeasurableSet.biUnion (Set.to_countable _)
              (fun _ _ => MeasurableSpace.measurableSet_top.prod MeasurableSpace.measurableSet_top)
          have hm : Measurable (fun ω : ℕ → F2 => rightWalk ω (n - t0)) := by
            generalize n - t0 = d
            induction d with
            | zero => simp_rw [rightWalk_zero]; exact measurable_const
            | succ d ihd =>
                simp_rw [rightWalk_succ]
                have hinv_m : Measurable (fun z : F2 => z⁻¹) := fun _ _ => MeasurableSpace.measurableSet_top
                exact hmul_m.comp (ihd.prodMk (hinv_m.comp (measurable_pi_apply d)))
          exact hΩK_meas.inter (hm (t := {y : F2 | w <+: y.toWord}) MeasurableSpace.measurableSet_top)
        have hEq_shift : P {ω | sh ω ∈ ΩK ∧ w <+: (rightWalk (sh ω) (n - t0)).toWord} =
            P {ω | ω ∈ ΩK ∧ w <+: (rightWalk ω (n - t0)).toWord} := by
          have h1 := Measure.map_apply hmeas_sh hmeas_target (μ := P)
          rw [infinitePi_map_shift μ.toMeasure t0] at h1
          exact h1.symm
        rw [hEq_shift]
        refine (hprob_prefix w hlen_1 (n - t0)).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hη_pos) (le_of_lt hη_lt1) hlen_w) hC2_nn
      calc P {ω | ω ∈ ΩK ∧ L ≤ maxTMWord (rightWalk ω n).toWord}
          ≤ ∑ t0 ∈ Finset.range (n + 1), ∑ w ∈ candSet,
              P {ω | (fun m => ω (m + t0)) ∈ ΩK ∧ w <+: (rightWalk (fun m => ω (m + t0)) (n - t0)).toWord} :=
              (measure_mono hsub_ev).trans ((measure_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum (fun _ _ => measure_biUnion_finset_le _ _)))
        _ ≤ ∑ _t0 ∈ Finset.range (n + 1), ∑ _w ∈ candSet, ENNReal.ofReal (C2 * η ^ (L - R)) :=
              Finset.sum_le_sum (fun t0 ht0 => Finset.sum_le_sum (fun w hw => hterm t0 ht0 w hw))
        _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (candSet.card : ℝ) * (C2 * η ^ (L - R))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (C3 * ((n + 1 : ℝ) * (L : ℝ) ^ 2 * η ^ L)) := by
              apply ENNReal.ofReal_le_ofReal
              have hη_split : η ^ (L - R) = η ^ L / η ^ R := by
                have hRle : R ≤ L := by omega
                rw [eq_div_iff (ne_of_gt (pow_pos hη_pos R)), ← pow_add, Nat.sub_add_cancel hRle]
              rw [hη_split]
              have hstep1 : ((n + 1 : ℕ) : ℝ) * (candSet.card : ℝ) * (C2 * (η ^ L / η ^ R)) ≤
                  ((n + 1 : ℕ) : ℝ) * (((ballF2 R).card : ℝ) * ((R + 1 : ℕ) : ℝ) * (16 * (L : ℝ) ^ 2)) *
                    (C2 * (η ^ L / η ^ R)) := by
                have hfac_nn : 0 ≤ C2 * (η ^ L / η ^ R) := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcand_card (Nat.cast_nonneg _)) hfac_nn
              refine hstep1.trans (le_of_eq ?_)
              dsimp [C3]; push_cast; ring
    -- Apply First Borel-Cantelli for each `ε = 1 / (k + 1)`!
    have hBC : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        fTM (OMA.S_mo_211438.position ω n) < ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (n : ℝ) := by
      intro k
      set ε : ℝ := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      let A : ℕ → Set (ℕ → F2) := fun n =>
        {ω | ω ∈ ΩK ∧ ε * (n : ℝ) ≤ fTM (OMA.S_mo_211438.position ω n)}
      set N0 : ℕ := (k + 1) * (R + 1)
      -- Show `∑' n, P (A n) ≠ ⊤` by comparing tail `n ≥ N0` to `C * n^3 * (η^ε)^n`!
      set r : ℝ := η ^ ε
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hη_pos _
      have hr_lt1 : r < 1 := Real.rpow_lt_one (le_of_lt hη_pos) hη_lt1 hε_pos
      have htail_le : ∀ n : ℕ, N0 ≤ n →
          P (A n) ≤ ENNReal.ofReal (C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) := by
        intro n hn
        set L := Nat.ceil (ε * (n : ℝ))
        have hLR : R + 1 ≤ L := by
          have h1 : ((R + 1 : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
            dsimp [ε, N0] at *
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
            have : (R + 1) * (k + 1) ≤ n := by nlinarith
            exact_mod_cast this
          exact Nat.cast_le.mp (le_trans h1 (Nat.le_ceil _))
        have hL_le : (L : ℝ) ≤ (n + 1 : ℝ) := by
          have h1 : ε * (n : ℝ) ≤ (n : ℝ) := by
            have hε1 : ε ≤ 1 := by
              dsimp [ε]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos k
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have h2 : (L : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith
        have hηL_le : η ^ L ≤ r ^ n := by
          dsimp [r]
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hη_pos)]
          exact Real.rpow_le_rpow_of_exponent_ge hη_pos (le_of_lt hη_lt1) (Nat.le_ceil _)
        have hsubA : A n ⊆ {ω | ω ∈ ΩK ∧ L ≤ maxTMWord (rightWalk ω n).toWord} := by
          intro ω ⟨hωK, hge⟩
          refine ⟨hωK, ?_⟩
          have hge' : ε * (n : ℝ) ≤ (maxTMWord (rightWalk ω n).toWord : ℝ) := hge
          exact Nat.ceil_le.mpr hge'
        refine (measure_mono hsubA).trans ((hprob_fTM n L hLR).trans (ENNReal.ofReal_le_ofReal ?_))
        have hC3_nn : 0 ≤ C3 := by dsimp [C3]; positivity
        apply mul_le_mul_of_nonneg_left _ hC3_nn
        have hsq : (L : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
        calc (n + 1 : ℝ) * (L : ℝ) ^ 2 * η ^ L
            ≤ (n + 1 : ℝ) * (n + 1 : ℝ) ^ 2 * r ^ n := by
                have h1 : (n + 1 : ℝ) * (L : ℝ) ^ 2 ≤ (n + 1 : ℝ) * (n + 1 : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
                calc (n + 1 : ℝ) * (L : ℝ) ^ 2 * η ^ L
                    ≤ (n + 1 : ℝ) * (n + 1 : ℝ) ^ 2 * η ^ L :=
                        mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hη_pos) L)
                  _ ≤ (n + 1 : ℝ) * (n + 1 : ℝ) ^ 2 * r ^ n :=
                        mul_le_mul_of_nonneg_left hηL_le (by positivity)
          _ = (n + 1 : ℝ) ^ 3 * r ^ n := by ring
      have hsumm_real : Summable (fun n : ℕ => C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) := by
        have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr_pos]; exact hr_lt1
        have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
        have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
        have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
        have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
        have hexp : (fun n : ℕ => C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) =
            fun n : ℕ => C3 * ((n : ℝ) ^ 3 * r ^ n + 3 * ((n : ℝ) ^ 2 * r ^ n) +
              3 * ((n : ℝ) ^ 1 * r ^ n) + (n : ℝ) ^ 0 * r ^ n) := by
          ext n; ring
        rw [hexp]
        exact (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).mul_left C3
      have htsum_ne_top : ∑' n : ℕ, P (A n) ≠ ⊤ := by
        let bound : ℕ → ℝ≥0∞ := fun n =>
          if n < N0 then 1 else ENNReal.ofReal (C3 * ((n + 1 : ℝ) ^ 3 * r ^ n))
        have hle_b : ∀ n : ℕ, P (A n) ≤ bound n := fun n => by
          dsimp [bound]
          split_ifs with h
          · exact prob_le_one
          · exact htail_le n (not_lt.mp h)
        have hbound_ne : ∑' n : ℕ, bound n ≠ ⊤ := by
          have hle_sum : ∀ n : ℕ, bound n ≤
              (if n < N0 then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) := by
            intro n; dsimp [bound]; split_ifs <;> simp
          have hfin_part : ∑' n : ℕ, (if n < N0 then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
            rw [tsum_eq_sum (s := Finset.range N0) (fun n hn => by
              rw [if_neg (fun hlt => hn (Finset.mem_range.mpr hlt))])]
            exact ENNReal.sum_ne_top.mpr (fun _ _ => by split_ifs <;> simp)
          have hC3_nn' : 0 ≤ C3 := by dsimp [C3]; positivity
          have hreal_part : ∑' n : ℕ, ENNReal.ofReal (C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) ≠ ⊤ := by
            have hle_tsum : ∑' n : ℕ, ENNReal.ofReal (C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) ≤
                ENNReal.ofReal (∑' n : ℕ, C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) := by
              rw [ENNReal.tsum_eq_iSup_sum]
              refine iSup_le (fun s => ?_)
              rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
              apply ENNReal.ofReal_le_ofReal
              exact hsumm_real.sum_le_tsum s (fun n _ => by positivity)
            exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_tsum
          have htot : ∑' n : ℕ, bound n ≤
              (∑' n : ℕ, if n < N0 then (1 : ℝ≥0∞) else 0) +
              ∑' n : ℕ, ENNReal.ofReal (C3 * ((n + 1 : ℝ) ^ 3 * r ^ n)) := by
            rw [← ENNReal.tsum_add]
            exact ENNReal.tsum_le_tsum hle_sum
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_part, hreal_part⟩) htot
        exact ne_top_of_le_ne_top hbound_ne (ENNReal.tsum_le_tsum hle_b)
      have hlim0 : P (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
      have hae_not_lim : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by
        rw [ae_iff]; simpa using hlim0
      filter_upwards [hae_ΩK, hae_not_lim] with ω hωK hnot
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hnot
      filter_upwards [hnot] with n hn
      by_contra hge
      push Not at hge
      exact hn ⟨hωK, hge⟩
    have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
        fTM (OMA.S_mo_211438.position ω n) < ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (n : ℝ) :=
      ae_all_iff.mpr hBC
    filter_upwards [hae_all] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω k)
    refine ⟨max N 1, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (fTM_nonneg _) (Nat.cast_nonneg n))]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
    have hlt := hN n (le_trans (le_max_left N 1) hn)
    have hdiv : fTM (OMA.S_mo_211438.position ω n) / (n : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      (div_lt_iff₀ hn_pos).mpr hlt
    push_cast at hdiv
    exact lt_trans hdiv hk

/-- Proof of the second conjunct: `¬ OMA.S_mo_211438.Implication true`. -/
private theorem not_implication_true : ¬ OMA.S_mo_211438.Implication true := by
  intro himp
  have hunif : OMA.S_mo_211438.UniformSublinear S2 fTM :=
    himp F2 S2 generates_S2 fTM fTM_subadd (fun μ hfin => zeroSpeed_fTM_of_finite μ (hfin rfl))
  exact not_uniformSublinear_fTM hunif

end NotImplicationTrue

end MO211438Proof

theorem OMA.solution : type_of% @OMA.S_mo_211438.main :=
  ⟨MO211438Proof.implication_false, MO211438Proof.not_implication_true⟩

