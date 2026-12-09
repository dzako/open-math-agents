import OMAReductions.R_mo_14303_R1

-- Step mo-14303.R1.H2: hypothesis H2 of reduction mo-14303.R1
-- Credit: @aren209

open Set Filter Topology MeasureTheory

private noncomputable def pCell (d : ℝ) (k : ℤ) (u : ℝ) : ℝ :=
  u + d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ)) * (u - (k : ℝ) - 1)

private noncomputable def wCell (d : ℝ) (k : ℤ) (u : ℝ) : ℝ :=
  1 / d + d * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1 / 2)

private lemma glue_on {f : ℤ → ℝ → ℝ}
    (hm : ∀ k : ℤ, f k ((k : ℝ) + 1) = f (k + 1) ((k : ℝ) + 1))
    (k : ℤ) : EqOn (fun u => f ⌊u⌋ u) (f k) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro u hu
  rcases lt_or_eq_of_le hu.2 with h | h
  · simp [Int.floor_eq_iff.mpr ⟨hu.1, h⟩]
  · subst u
    change f ⌊(k : ℝ) + 1⌋ ((k : ℝ) + 1) = f k ((k : ℝ) + 1)
    rw [Int.floor_add_one, Int.floor_intCast, hm]

private lemma continuous_glue {f : ℤ → ℝ → ℝ} (hc : ∀ k, Continuous (f k))
    (hm : ∀ k : ℤ, f k ((k : ℝ) + 1) = f (k + 1) ((k : ℝ) + 1)) :
    Continuous (fun u => f ⌊u⌋ u) := by
  have hcov : (⋃ k : ℤ, Icc (k : ℝ) ((k : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro u
    exact mem_iUnion.mpr ⟨⌊u⌋, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  have hbot : Tendsto (fun k : ℤ => (k : ℝ) + 1) atBot atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (⌊b⌋ - 1)] with k hk
    have hh : k + 1 ≤ ⌊b⌋ := by omega
    exact (by exact_mod_cast hh : (k : ℝ) + 1 ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
  have hfinite : LocallyFinite (fun k : ℤ => Icc (k : ℝ) ((k : ℝ) + 1)) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop hbot
  exact hfinite.continuous hcov (fun _ => isClosed_Icc)
    (fun k => (hc k).continuousOn.congr (glue_on hm k))

private lemma across_cells {R : ℝ → ℝ → Prop}
    (htrans : ∀ ⦃a b c⦄, a ≤ b → b ≤ c → R a b → R b c → R a c)
    (hcell : ∀ (k : ℤ) ⦃a b⦄, a ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      b ∈ Icc (k : ℝ) ((k : ℝ) + 1) → a ≤ b → R a b)
    {a b : ℝ} (hab : a ≤ b) : R a b := by
  have hcast : ∀ (k : ℤ), R (k : ℝ) ((k : ℝ) + 1) :=
    fun k => hcell k ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hn : ∀ (k : ℤ) (m : ℕ), R (k : ℝ) ((k + (m : ℤ) : ℤ) : ℝ) := by
    intro k m
    induction m with
    | zero => simpa using hcell k ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ le_rfl
    | succ m ih =>
      have hm0 : (k : ℝ) ≤ ((k + (m : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : k ≤ k + (m : ℤ))
      have hm1 : ((k + (m : ℤ) : ℤ) : ℝ) ≤ ((k + (m : ℤ) : ℤ) : ℝ) + 1 := by linarith
      have h := htrans hm0 hm1 ih (hcast (k + (m : ℤ)))
      push_cast at h ⊢
      simpa [add_assoc] using h
  by_cases he : ⌊a⌋ = ⌊b⌋
  · exact hcell ⌊a⌋ ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
      ⟨by rw [he]; exact Int.floor_le b, by rw [he]; exact (Int.lt_floor_add_one b).le⟩ hab
  · have hlt : ⌊a⌋ + 1 ≤ ⌊b⌋ :=
      Int.add_one_le_iff.mpr (lt_of_le_of_ne (Int.floor_mono hab) he)
    have h₁ : R a ((⌊a⌋ : ℝ) + 1) :=
      hcell _ ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩
        ⟨by linarith, le_rfl⟩ (Int.lt_floor_add_one a).le
    have h₂ : R ((⌊a⌋ : ℝ) + 1) (⌊b⌋ : ℝ) := by
      have hdiff : 0 ≤ ⌊b⌋ - (⌊a⌋ + 1) := sub_nonneg.mpr hlt
      have h := hn (⌊a⌋ + 1) (⌊b⌋ - (⌊a⌋ + 1)).toNat
      rw [Int.toNat_of_nonneg hdiff] at h
      convert h using 1
      · push_cast
        rfl
      · congr 1
        omega
    have h₃ : R (⌊b⌋ : ℝ) b :=
      hcell _ ⟨le_rfl, by linarith⟩ ⟨Int.floor_le b, (Int.lt_floor_add_one b).le⟩
        (Int.floor_le b)
    have ha1 : a ≤ (⌊a⌋ : ℝ) + 1 := (Int.lt_floor_add_one a).le
    have h1b : (⌊a⌋ : ℝ) + 1 ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hlt
    have hbb : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    exact htrans (ha1.trans h1b) hbb (htrans ha1 h1b h₁ h₂) h₃

private lemma pCell_match (d : ℝ) (k : ℤ) :
    pCell d k ((k : ℝ) + 1) = pCell d (k + 1) ((k : ℝ) + 1) := by
  dsimp [pCell]
  push_cast
  ring

private lemma wCell_match (d : ℝ) (k : ℤ) :
    wCell d k ((k : ℝ) + 1) = wCell d (k + 1) ((k : ℝ) + 1) := by
  dsimp [wCell]
  push_cast
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private lemma pCell_mem_Ioo {d u : ℝ} {k : ℤ} (hd0 : 0 < d) (hd1 : d < 1)
    (hu1 : (k : ℝ) < u) (hu2 : u < (k : ℝ) + 1) :
    (k : ℝ) < pCell d k u ∧ pCell d k u < (k : ℝ) + 1 := by
  have hd2 : d ^ 2 / 2 < 1 / 2 := by nlinarith
  have hd2pos : 0 < d ^ 2 / 2 := by positivity
  have h1 : |(-1 : ℝ) ^ k| = 1 := by
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow, abs_one]
    · rw [hk.neg_one_zpow, abs_neg, abs_one]
  have hlow : -(d ^ 2 / 2) ≤ d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1) := by
    have habs : |d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1)| ≤ d ^ 2 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hd2pos, h1, mul_one]
      have hub : |u - (k : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    exact (abs_le.mp habs).1
  have hup : -(d ^ 2 / 2) ≤ d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ)) := by
    have habs : |d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ))| ≤ d ^ 2 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hd2pos, h1, mul_one]
      have hub : |u - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    exact (abs_le.mp habs).1
  have hA : 0 < (u - (k : ℝ)) * (1 + d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1)) := by
    apply mul_pos (by linarith)
    linarith
  have hB : 0 < ((k : ℝ) + 1 - u) * (1 + d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ))) := by
    apply mul_pos (by linarith)
    linarith
  constructor
  · have heq : pCell d k u - (k : ℝ) =
        (u - (k : ℝ)) * (1 + d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1)) := by
      dsimp [pCell]; ring
    linarith
  · have heq : (k : ℝ) + 1 - pCell d k u =
        ((k : ℝ) + 1 - u) * (1 + d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ))) := by
      dsimp [pCell]; ring
    linarith

private lemma hasDerivAt_pCell_comp (n k : ℤ) (d θ s : ℝ) (hd0 : d ≠ 0) :
    HasDerivAt (fun t => (n : ℝ) + pCell d k (θ + (t - (n : ℝ)) / d))
      (wCell d k (θ + (s - (n : ℝ)) / d)) s := by
  have hu : HasDerivAt (fun t => θ + (t - (n : ℝ)) / d) (1 / d) s := by
    simpa using (((hasDerivAt_id s).sub_const (n : ℝ)).div_const d).const_add θ
  have hf : ∀ u : ℝ, HasDerivAt (pCell d k) (1 + d ^ 2 * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1 / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x => x - (k : ℝ)) 1 u := by simpa using (hasDerivAt_id u).sub_const (k : ℝ)
    have h2 : HasDerivAt (fun x => x - (k : ℝ) - 1) 1 u := by
      simpa using ((hasDerivAt_id u).sub_const (k : ℝ)).sub_const 1
    have h12 := (h1.const_mul (d ^ 2 / 2 * (-1 : ℝ) ^ k)).mul h2
    have hsum := (hasDerivAt_id u).add h12
    have hfn_eq : pCell d k = fun x => x + d ^ 2 / 2 * (-1 : ℝ) ^ k * (x - (k : ℝ)) * (x - (k : ℝ) - 1) :=
      rfl
    have hmul_eq : (fun x => x + d ^ 2 / 2 * (-1 : ℝ) ^ k * (x - (k : ℝ)) * (x - (k : ℝ) - 1)) =
        (id + (fun y => d ^ 2 / 2 * (-1 : ℝ) ^ k * (y - (k : ℝ))) * fun x => x - (k : ℝ) - 1) := by
      funext x
      simp [mul_assoc]
    have hderiv_eq : 1 + (d ^ 2 / 2 * (-1 : ℝ) ^ k * 1 * (u - (k : ℝ) - 1) +
        d ^ 2 / 2 * (-1 : ℝ) ^ k * (u - (k : ℝ)) * 1) =
        1 + d ^ 2 * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1 / 2) := by ring
    rw [hfn_eq, hmul_eq, ← hderiv_eq]
    exact hsum
  have hcomp := ((hf (θ + (s - (n : ℝ)) / d)).comp s hu).const_add (n : ℝ)
  have hgoal : (1 + d ^ 2 * (-1 : ℝ) ^ k * (θ + (s - (n : ℝ)) / d - (k : ℝ) - 1 / 2)) * (1 / d) =
      wCell d k (θ + (s - (n : ℝ)) / d) := by
    dsimp [wCell]
    field_simp
  exact hgoal ▸ hcomp

private lemma hasDerivAt_wCell_comp (k : ℤ) (n : ℤ) (d θ s : ℝ) (hd0 : d ≠ 0) :
    HasDerivAt (fun t => wCell d k (θ + (t - (n : ℝ)) / d)) ((-1 : ℝ) ^ k) s := by
  have hu : HasDerivAt (fun t => θ + (t - (n : ℝ)) / d) (1 / d) s := by
    simpa using (((hasDerivAt_id s).sub_const (n : ℝ)).div_const d).const_add θ
  have hlin : HasDerivAt (fun u => 1 / d + d * (-1 : ℝ) ^ k * (u - (k : ℝ) - 1 / 2))
      (d * (-1 : ℝ) ^ k * 1) (θ + (s - (n : ℝ)) / d) := by
    have h1 : HasDerivAt (fun u => u - (k : ℝ) - 1 / 2) 1 (θ + (s - (n : ℝ)) / d) := by
      simpa using ((hasDerivAt_id _).sub_const (k : ℝ)).sub_const (1 / 2)
    exact (h1.const_mul (d * (-1 : ℝ) ^ k)).const_add (1 / d)
  have hcomp := hlin.comp s hu
  have hgoal : d * (-1 : ℝ) ^ k * 1 * (1 / d) = (-1 : ℝ) ^ k := by
    field_simp
  exact hgoal ▸ hcomp

private lemma acc_integrable {x : ℝ → ℝ} (hx : Continuous x) (a b : ℝ) :
    IntervalIntegrable (fun t => (-1 : ℝ) ^ (⌊t⌋ + ⌊x t⌋)) volume a b := by
  apply intervalIntegrable_iff.mpr
  have hm : Measurable (fun t => (-1 : ℝ) ^ (⌊t⌋ + ⌊x t⌋)) :=
    (measurable_of_countable (fun k : ℤ => (-1 : ℝ) ^ k)).comp
      (Int.measurable_floor.add (Int.measurable_floor.comp hx.measurable))
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIoc a b) volume :=
    integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  exact h1.mono' hm.aestronglyMeasurable (ae_of_all _ (fun t => by
    rcases Int.even_or_odd (⌊t⌋ + ⌊x t⌋) with h | h
    · simp [h.neg_one_zpow]
    · simp [h.neg_one_zpow]))

theorem OMA.solution : OMA.R_mo_14303_R1.H2 := by
  dsimp only [OMA.R_mo_14303_R1.H2]
  intro n d θ hd0 hd1
  let P (u : ℝ) : ℝ := pCell d ⌊u⌋ u
  let W (u : ℝ) : ℝ := wCell d ⌊u⌋ u
  let u (t : ℝ) : ℝ := θ + (t - (n : ℝ)) / d
  let T (v : ℝ) : ℝ := (n : ℝ) + d * (v - θ)
  let X (t : ℝ) : ℝ := (n : ℝ) + P (u t)
  let V (t : ℝ) : ℝ := W (u t)
  have hPcont : Continuous P := continuous_glue
    (fun k => by
      unfold pCell
      fun_prop)
    (pCell_match d)
  have hWcont : Continuous W := continuous_glue
    (fun k => by
      unfold wCell
      fun_prop)
    (wCell_match d)
  have hucont : Continuous u := by
    dsimp [u]
    fun_prop
  have hXcont : Continuous X := continuous_const.add (hPcont.comp hucont)
  have hVcont : Continuous V := hWcont.comp hucont
  have hTu : ∀ t, T (u t) = t := fun t => by
    dsimp [T, u]
    field_simp
    ring
  have huT : ∀ v, u (T v) = v := fun v => by
    dsimp [T, u]
    field_simp
    ring
  have hTmono : ∀ {v₁ v₂ : ℝ}, v₁ ≤ v₂ → T v₁ ≤ T v₂ := fun h => by
    dsimp [T]
    nlinarith
  have humono : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → u t₁ ≤ u t₂ := fun {t₁ t₂} h => by
    dsimp [u]
    exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right h (n : ℝ)) hd0.le) θ
  have hustrict : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → u t₁ < u t₂ := fun {t₁ t₂} h => by
    dsimp [u]
    exact add_lt_add_right (div_lt_div_of_pos_right (sub_lt_sub_right h (n : ℝ)) hd0) θ
  refine ⟨X, V, hXcont, hVcont, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [X, P, pCell, u]
    simp
  · dsimp [X, P, pCell, u]
    have h1 : θ + ((n : ℝ) + 1 - (n : ℝ)) / d = θ + 1 / d := by ring
    rw [h1]
  · dsimp [V, W, wCell, u]
    simp
  · dsimp [V, W, wCell, u]
    have h1 : θ + ((n : ℝ) + 1 - (n : ℝ)) / d = θ + 1 / d := by ring
    rw [h1]
  · intro a b ha hb hab
    have huab : u a ≤ u b := by
      dsimp [u]
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hd0.le) _
    constructor
    · have hR1 : (∫ t in T (u a)..T (u b), V t) = X (T (u b)) - X (T (u a)) := by
        refine across_cells (R := fun v₁ v₂ => (∫ t in T v₁..T v₂, V t) = X (T v₂) - X (T v₁))
          ?_ ?_ huab
        · intro v₁ v₂ v₃ _ _ h12 h23
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hVcont.intervalIntegrable _ _) (hVcont.intervalIntegrable _ _), h12, h23]
          ring
        · intro k v₁ v₂ hv₁ hv₂ hv12
          have ht12 : T v₁ ≤ T v₂ := hTmono hv12
          let Xk (t : ℝ) : ℝ := (n : ℝ) + pCell d k (u t)
          let Vk (t : ℝ) : ℝ := wCell d k (u t)
          have hVk_cont : Continuous Vk := by
            dsimp [Vk, wCell, u]
            fun_prop
          have hftc : (∫ t in T v₁..T v₂, Vk t) = Xk (T v₂) - Xk (T v₁) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ => hasDerivAt_pCell_comp n k d θ t hd0.ne')
              (hVk_cont.intervalIntegrable _ _)
          have hVeq : (Ioo (T v₁) (T v₂)).EqOn V Vk := by
            intro t ht
            have hut : u t ∈ Icc (k : ℝ) ((k : ℝ) + 1) := by
              have hule1 : v₁ ≤ u t := by simpa [huT] using humono ht.1.le
              have hule2 : u t ≤ v₂ := by simpa [huT] using humono ht.2.le
              exact ⟨hv₁.1.trans hule1, hule2.trans hv₂.2⟩
            exact glue_on (wCell_match d) k hut
          have hX1 : X (T v₁) = Xk (T v₁) := by
            dsimp [X, Xk, P]
            rw [huT]
            congr 1
            exact glue_on (pCell_match d) k hv₁
          have hX2 : X (T v₂) = Xk (T v₂) := by
            dsimp [X, Xk, P]
            rw [huT]
            congr 1
            exact glue_on (pCell_match d) k hv₂
          rw [intervalIntegral.integral_congr_Ioo_of_le ht12 hVeq, hftc, hX1, hX2]
      simpa [hTu] using hR1
    · have hR2 : ∀ (hn1 : (n : ℝ) ≤ T (u a)) (hn2 : T (u b) ≤ (n : ℝ) + 1),
          (∫ t in T (u a)..T (u b), (-1 : ℝ) ^ (⌊t⌋ + ⌊X t⌋)) = V (T (u b)) - V (T (u a)) := by
        refine across_cells (R := fun v₁ v₂ =>
          (n : ℝ) ≤ T v₁ → T v₂ ≤ (n : ℝ) + 1 →
            (∫ t in T v₁..T v₂, (-1 : ℝ) ^ (⌊t⌋ + ⌊X t⌋)) = V (T v₂) - V (T v₁)) ?_ ?_ huab
        · intro v₁ v₂ v₃ h12 h23 H12 H23 hn1 hn3
          have hT12 : T v₁ ≤ T v₂ := hTmono h12
          have hT23 : T v₂ ≤ T v₃ := hTmono h23
          have hn2a : T v₂ ≤ (n : ℝ) + 1 := hT23.trans hn3
          have hn2b : (n : ℝ) ≤ T v₂ := hn1.trans hT12
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (acc_integrable hXcont _ _) (acc_integrable hXcont _ _),
            H12 hn1 hn2a, H23 hn2b hn3]
          ring
        · intro k v₁ v₂ hv₁ hv₂ hv12 hn1 hn2
          have ht12 : T v₁ ≤ T v₂ := hTmono hv12
          let Vk (t : ℝ) : ℝ := wCell d k (u t)
          have hftc : (∫ _t in T v₁..T v₂, (-1 : ℝ) ^ k) = Vk (T v₂) - Vk (T v₁) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ => hasDerivAt_wCell_comp k n d θ t hd0.ne')
              intervalIntegrable_const
          have hAeq : (Ioo (T v₁) (T v₂)).EqOn (fun t => (-1 : ℝ) ^ (⌊t⌋ + ⌊X t⌋))
              (fun _ => (-1 : ℝ) ^ k) := by
            intro t ht
            have htn : (n : ℝ) < t ∧ t < (n : ℝ) + 1 := ⟨hn1.trans_lt ht.1, ht.2.trans_le hn2⟩
            have hfl_t : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨htn.1.le, htn.2⟩
            have hult : v₁ < u t ∧ u t < v₂ :=
              ⟨by simpa [huT] using hustrict ht.1, by simpa [huT] using hustrict ht.2⟩
            have huk : (k : ℝ) < u t ∧ u t < (k : ℝ) + 1 :=
              ⟨hv₁.1.trans_lt hult.1, hult.2.trans_le hv₂.2⟩
            have hfl_u : ⌊u t⌋ = k := Int.floor_eq_iff.mpr ⟨huk.1.le, huk.2⟩
            have hPk : (k : ℝ) < P (u t) ∧ P (u t) < (k : ℝ) + 1 := by
              have heqP : P (u t) = pCell d k (u t) := by
                dsimp [P]; rw [hfl_u]
              rw [heqP]
              exact pCell_mem_Ioo hd0 hd1 huk.1 huk.2
            have hfl_P : ⌊P (u t)⌋ = k := Int.floor_eq_iff.mpr ⟨hPk.1.le, hPk.2⟩
            have hfl_X : ⌊X t⌋ = n + k := by
              dsimp [X]
              rw [Int.floor_intCast_add, hfl_P]
            dsimp only
            rw [hfl_t, hfl_X, show n + (n + k) = 2 * n + k by omega]
            rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
            have h2n : (-1 : ℝ) ^ (2 * n) = 1 := by
              rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
            rw [h2n, one_mul]
          have hV1 : V (T v₁) = Vk (T v₁) := by
            dsimp [V, Vk, W]
            rw [huT]
            exact glue_on (wCell_match d) k hv₁
          have hV2 : V (T v₂) = Vk (T v₂) := by
            dsimp [V, Vk, W]
            rw [huT]
            exact glue_on (wCell_match d) k hv₂
          rw [intervalIntegral.integral_congr_Ioo_of_le ht12 hAeq, hftc, hV1, hV2]
      simpa [hTu] using hR2 (by simpa [hTu] using ha.1) (by simpa [hTu] using hb.2)
