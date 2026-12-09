import OMAStatements.S_mo_467201

/-!
Proof of `OMA.S_mo_467201.main`:
Given `f : ℝ → ℂ` continuous, `2π`-periodic, everywhere nonvanishing, injective on `[0, 2π)`,
with `∫ t in 0..(2π), f t = 0`, we show `(fun n : ℤ => fun t : ℝ => f (n * t))` is linearly
independent over `ℂ`.

1. Evaluating `∫ t in 0..(2π), (∑ n ∈ s, c n * f (n * t))` forces `c 0 = 0` since `f 0 ≠ 0`
   and `∫ t in 0..(2π), f (n * t) = 0` for `n ≠ 0`.
2. Splitting `f = g + h` into even (`g t = (f t + f (-t)) / 2`) and odd (`h t = (f t - f (-t)) / 2`)
   parts reduces a finite linear relation to separate relations for `g` and `h` over `n ≥ 1`.
   Moreover `g 0 = f 0 ≠ 0` and `h (π / 2) ≠ 0` (by `2π`-periodicity and `InjOn f [0, 2π)`).
3. Any continuous `2π`-periodic, zero-mean function `φ` that is even or odd and not identically
   zero has some positive-index nonzero Fourier coefficient `∫ t in 0..(2π), φ t * exp (-i d t) ≠ 0`
   (since `span ℂ (range fourier)` is dense in `C(AddCircle (2π), ℂ)`). Taking minimal
   `d₀ ≥ 1` and minimal `n₀ ≥ 1` with `w n₀ ≠ 0` isolates `w n₀ * φ̂ d₀ = 0`, contradiction.
-/

namespace OMA.P_mo_467201

open MeasureTheory Complex Filter

private noncomputable abbrev T : ℝ := 2 * Real.pi

private lemma T_pos : 0 < T := Real.two_pi_pos

private instance : Fact (0 < T) := ⟨T_pos⟩

/-- Integer shift invariance for a `T`-periodic function `φ`. -/
lemma periodic_add_int_mul (φ : ℝ → ℂ) (hper : Function.Periodic φ T) (k : ℤ) (x : ℝ) :
    φ (x + (k : ℝ) * T) = φ x := by
  simpa [zsmul_eq_mul] using hper.int_mul k x

/-- For any `T`-periodic continuous function `φ : ℝ → ℂ` with `∫ t in 0..T, φ t = 0`,
its integral over `[0, m * T]` vanishes for every `m : ℕ`. -/
lemma integral_nat_mul_T_eq_zero (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hper : Function.Periodic φ T) (hmean : (∫ t in (0 : ℝ)..T, φ t) = 0) (m : ℕ) :
    (∫ t in (0 : ℝ)..((m : ℝ) * T), φ t) = 0 := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hint1 : IntervalIntegrable φ volume 0 ((k : ℝ) * T) :=
      hcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable φ volume ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) :=
      hcont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih, zero_add]
    have hstep : (((k + 1 : ℕ) : ℝ) * T) = (k : ℝ) * T + T := by
      push_cast
      ring
    rw [hstep]
    have hshift : (∫ t in ((k : ℝ) * T)..((k : ℝ) * T + T), φ t) = ∫ t in (0 : ℝ)..T, φ t := by
      simpa using hper.intervalIntegral_add_eq ((k : ℝ) * T) 0
    rw [hshift, hmean]

/-- For `n : ℤ` with `n ≠ 0`, `∫ t in 0..T, φ (n * t) = 0` whenever `φ` is continuous,
`T`-periodic, and has zero mean on `[0, T]`. -/
lemma integral_dilate_eq_zero (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hper : Function.Periodic φ T) (hmean : (∫ t in (0 : ℝ)..T, φ t) = 0)
    (n : ℤ) (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..T, φ ((n : ℝ) * t)) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hsub : (∫ t in (0 : ℝ)..T, φ ((n : ℝ) * t)) =
      (n : ℝ)⁻¹ • ∫ u in ((n : ℝ) * 0)..((n : ℝ) * T), φ u := by
    rw [intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T) φ hnR]
  rw [hsub, mul_zero]
  rcases Int.natAbs_eq n with hpos | hneg
  · have hn_eq : (n : ℝ) = (n.natAbs : ℝ) := by
      rw [← Int.cast_natCast n.natAbs, ← hpos]
    rw [hn_eq, integral_nat_mul_T_eq_zero φ hcont hper hmean n.natAbs, smul_zero]
  · have hn_eq : (n : ℝ) = -(n.natAbs : ℝ) := by
      rw [← Int.cast_natCast n.natAbs, ← Int.cast_neg, ← hneg]
    rw [hn_eq, neg_mul]
    have hneg_int : (∫ u in (0 : ℝ)..(-((n.natAbs : ℝ) * T)), φ u) =
        - ∫ u in (-((n.natAbs : ℝ) * T))..(0 : ℝ), φ u :=
      intervalIntegral.integral_symm _ _
    have hshift : (∫ u in (-((n.natAbs : ℝ) * T))..(0 : ℝ), φ u) =
        ∫ u in (0 : ℝ)..((n.natAbs : ℝ) * T), φ u := by
      have hper_m : Function.Periodic φ ((n.natAbs : ℝ) * T) := hper.nat_mul n.natAbs
      simpa [zero_add, neg_add_cancel] using
        hper_m.intervalIntegral_add_eq (-((n.natAbs : ℝ) * T)) 0
    rw [hneg_int, hshift, integral_nat_mul_T_eq_zero φ hcont hper hmean n.natAbs,
      neg_zero, smul_zero]

/-- If a nonnegative continuous function `g : ℝ → ℝ` has `∫ t in 0..T, g t = 0` (`0 < T`),
then `g t = 0` for all `t ∈ [0, T]`. -/
lemma eq_zero_on_Icc_of_integral_eq_zero (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t) (hint : (∫ t in (0 : ℝ)..T, g t) = 0) :
    ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  intro t ht
  by_contra hne
  have hgt : 0 < g t := lt_of_le_of_ne (hg_nonneg t) (Ne.symm hne)
  have hca := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t)) (g t / 2) (by linarith)
  rcases hca with ⟨δ, hδ_pos, hδ⟩
  let a : ℝ := max 0 (t - δ / 2)
  let b : ℝ := min T (t + δ / 2)
  have h0a : 0 ≤ a := le_max_left _ _
  have hab : a < b := by
    have h1 : 0 < T := T_pos
    have h2 : t - δ / 2 < T := by linarith [ht.2]
    have h3 : 0 < t + δ / 2 := by linarith [ht.1]
    have h4 : t - δ / 2 < t + δ / 2 := by linarith
    exact lt_min (max_lt h1 h2) (max_lt h3 h4)
  have hbT : b ≤ T := min_le_left _ _
  have hval : ∀ x ∈ Set.Icc a b, g t / 2 ≤ g x := by
    intro x hx
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hx1 : t - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
      have hx2 : x ≤ t + δ / 2 := hx.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hgd := hδ hdist
    rw [Real.dist_eq, abs_lt] at hgd
    linarith
  have hi1 : 0 ≤ ∫ x in (0 : ℝ)..a, g x :=
    intervalIntegral.integral_nonneg h0a fun x _ => hg_nonneg x
  have hi3 : 0 ≤ ∫ x in b..T, g x :=
    intervalIntegral.integral_nonneg hbT fun x _ => hg_nonneg x
  have hi2_ge : (b - a) * (g t / 2) ≤ ∫ x in a..b, g x := by
    have hc : ∫ _x in a..b, (g t / 2 : ℝ) = (b - a) * (g t / 2) := by
      simp [smul_eq_mul]
      ring
    rw [← hc]
    exact intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const) (hg_cont.intervalIntegrable _ _) hval
  have hpos_int : 0 < ∫ x in a..b, g x := lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (by linarith)) hi2_ge
  have hsplit : (∫ x in (0 : ℝ)..T, g x) =
      (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..b, g x) + (∫ x in b..T, g x) := by
    have h12 : (∫ x in (0 : ℝ)..b, g x) = (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..b, g x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have h23 : (∫ x in (0 : ℝ)..T, g x) = (∫ x in (0 : ℝ)..b, g x) + (∫ x in b..T, g x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    linarith
  linarith

/-- For any continuous `T`-periodic function `φ : ℝ → ℂ`, if all Fourier integrals
`∫ t in 0..T, φ t * exp (-I * k * t)` vanish (`k : ℤ`), then `φ = 0` everywhere. -/
lemma eq_zero_of_forall_fourier_eq_zero (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hper : Function.Periodic φ T)
    (hfour : ∀ k : ℤ, (∫ t in (0 : ℝ)..T, φ t * exp (-I * (k : ℂ) * (t : ℂ))) = 0) :
    ∀ t : ℝ, φ t = 0 := by
  let Φ : C(AddCircle T, ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr (by
      change Continuous (fun x : ℝ => hper.lift (x : AddCircle T))
      rw [show (fun x : ℝ => hper.lift (x : AddCircle T)) = φ from funext fun x => hper.lift_coe x]
      exact hcont)⟩
  let Lfun : C(AddCircle T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => ∫ t in (0 : ℝ)..T, ψ (t : AddCircle T) * φ t
      map_add' := fun ψ₁ ψ₂ => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact intervalIntegral.integral_add
          ((ψ₁.continuous.comp (AddCircle.continuous_mk' T)).mul hcont |>.intervalIntegrable _ _)
          ((ψ₂.continuous.comp (AddCircle.continuous_mk' T)).mul hcont |>.intervalIntegrable _ _)
      map_smul' := fun c ψ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul _ _ }
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ‖φ t‖ ≤ M := by
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, Set.left_mem_Icc.mpr T_pos.le⟩ hcont.norm.continuousOn
    exact ⟨‖φ t₀‖, norm_nonneg _, fun t ht => ht₀ ht⟩
  obtain ⟨M, hM0, hM⟩ := hM
  have hbound : ∀ ψ : C(AddCircle T, ℂ), ‖Lfun ψ‖ ≤ (T * M) * ‖ψ‖ := by
    intro ψ
    have hnorm : ∀ t ∈ Set.uIoc 0 T, ‖ψ (t : AddCircle T) * φ t‖ ≤ M * ‖ψ‖ := by
      intro t ht
      rw [Set.uIoc_of_le T_pos.le] at ht
      have ht_icc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
      rw [norm_mul]
      calc
        ‖ψ (t : AddCircle T)‖ * ‖φ t‖ ≤ ‖ψ‖ * M :=
          mul_le_mul (ContinuousMap.norm_coe_le_norm ψ _) (hM t ht_icc)
            (norm_nonneg _) (norm_nonneg _)
        _ = M * ‖ψ‖ := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    calc
      ‖Lfun ψ‖ ≤ (M * ‖ψ‖) * |T - 0| := hle
      _ = (T * M) * ‖ψ‖ := by
        rw [sub_zero, abs_of_nonneg T_pos.le]
        ring
  let L : C(AddCircle T, ℂ) →L[ℂ] ℂ := Lfun.mkContinuous (T * M) hbound
  have hker : ∀ k : ℤ, L (fourier k) = 0 := by
    intro k
    change (∫ t in (0 : ℝ)..T, (fourier (T := T) k (t : AddCircle T)) * φ t) = 0
    have hcoe : ∀ t : ℝ, (fourier (T := T) k (t : AddCircle T)) =
        exp (I * (k : ℂ) * (t : ℂ)) := by
      intro t
      rw [fourier_coe_apply]
      congr 1
      have hT_ne : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr T_pos.ne'
      dsimp [T]
      push_cast
      field_simp [Real.pi_ne_zero]
    simp_rw [hcoe]
    have hmatch := hfour (-k)
    simpa [mul_comm, mul_assoc, neg_mul] using hmatch
  have hspan : ∀ ψ ∈ Submodule.span ℂ (Set.range (fourier (T := T))), L ψ = 0 := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact hker k
    | zero => exact map_zero L
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have htop : ∀ ψ : C(AddCircle T, ℂ), L ψ = 0 := by
    intro ψ
    have hmem : ψ ∈ (Submodule.span ℂ (Set.range (fourier (T := T)))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      trivial
    have hclosed : IsClosed {g : C(AddCircle T, ℂ) | L g = 0} :=
      isClosed_singleton.preimage L.continuous
    exact hclosed.closure_subset_iff.mpr (fun x hx => hspan x hx) hmem
  have hstar : L (star Φ) = 0 := htop (star Φ)
  have hsq : (∫ t in (0 : ℝ)..T, ((‖φ t‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    have hL : (∫ t in (0 : ℝ)..T, (star Φ) (t : AddCircle T) * φ t) = 0 := hstar
    have heq : (fun t : ℝ => (star Φ) (t : AddCircle T) * φ t) =
        fun t : ℝ => ((‖φ t‖ ^ 2 : ℝ) : ℂ) := by
      ext t
      have hval : Φ (t : AddCircle T) = φ t := hper.lift_coe t
      change star (Φ (t : AddCircle T)) * φ t = _
      rw [hval, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rwa [heq] at hL
  have hsq_real : (∫ t in (0 : ℝ)..T, ‖φ t‖ ^ 2) = 0 := by
    rw [intervalIntegral.integral_ofReal] at hsq
    exact_mod_cast hsq
  have hzero_icc : ∀ t ∈ Set.Icc 0 T, φ t = 0 := by
    have h0 := eq_zero_on_Icc_of_integral_eq_zero (fun t => ‖φ t‖ ^ 2)
      ((hcont.norm).pow 2) (fun _ => sq_nonneg _) hsq_real
    intro t ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 t ht))
  intro t
  let k : ℤ := -⌊t / T⌋
  have hle : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ T_pos).mp (Int.floor_le (t / T))
  have hlt : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ T_pos).mp (Int.lt_floor_add_one (t / T))
  have hmem : t + (k : ℝ) * T ∈ Set.Icc 0 T := by
    dsimp [k]
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hk0 : φ (t + (k : ℝ) * T) = 0 := hzero_icc _ hmem
  rwa [periodic_add_int_mul φ hper k t] at hk0

/-- Fourier coefficient of a dilation `t ↦ φ (n * t)` (`n : ℕ`, `1 ≤ n`) at frequency `m : ℕ`:
equals `∫ t in 0..T, φ t * exp (-I * d * t)` if `m = d * n`, and `0` if `¬ n ∣ m`. -/
lemma integral_dilate_fourier (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hper : Function.Periodic φ T) (n m : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..T, φ ((n : ℝ) * t) * exp (-I * (m : ℂ) * (t : ℂ))) =
      if n ∣ m then
        ∫ u in (0 : ℝ)..T, φ u * exp (-I * ((m / n : ℕ) : ℂ) * (u : ℂ))
      else 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hre : (fun t : ℝ => φ ((n : ℝ) * t) * exp (-I * (m : ℂ) * (t : ℂ))) =
      fun t : ℝ => φ ((n : ℝ) * t) * exp (-I * ((m : ℂ) / (n : ℂ)) * (((n : ℝ) * t : ℝ) : ℂ)) := by
    ext t
    congr 2
    push_cast
    field_simp [hnC]
  rw [hre]
  let ψ : ℝ → ℂ := fun u => φ u * exp (-I * ((m : ℂ) / (n : ℂ)) * (u : ℂ))
  have hψ_cont : Continuous ψ :=
    hcont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hsub : (∫ t in (0 : ℝ)..T, ψ ((n : ℝ) * t)) =
      (n : ℝ)⁻¹ • ∫ u in (0 : ℝ)..((n : ℝ) * T), ψ u := by
    have hc := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T) ψ hnR
    simpa [mul_zero] using hc
  rw [hsub]
  have hsplit : ∀ k : ℕ, (∫ u in (0 : ℝ)..((k : ℝ) * T), ψ u) =
      (∑ j ∈ Finset.range k, cexp (-I * ((m : ℂ) / (n : ℂ)) * (T : ℂ)) ^ j) *
        ∫ u in (0 : ℝ)..T, ψ u := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hint1 : IntervalIntegrable ψ volume 0 ((k : ℝ) * T) := hψ_cont.intervalIntegrable _ _
      have hint2 : IntervalIntegrable ψ volume ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) :=
        hψ_cont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih, Finset.sum_range_succ]
      have hstep : (((k + 1 : ℕ) : ℝ) * T) = (k : ℝ) * T + T := by
        push_cast
        ring
      rw [hstep]
      have hshift : (∫ u in ((k : ℝ) * T)..((k : ℝ) * T + T), ψ u) =
          ∫ u in (0 : ℝ)..T, ψ (u + (k : ℝ) * T) := by
        have hc := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := T) ψ ((k : ℝ) * T)
        simp only [zero_add] at hc
        rw [add_comm ((k : ℝ) * T) T]
        exact hc.symm
      have hterm : (∫ u in (0 : ℝ)..T, ψ (u + (k : ℝ) * T)) =
          cexp (-I * ((m : ℂ) / (n : ℂ)) * (T : ℂ)) ^ k * ∫ u in (0 : ℝ)..T, ψ u := by
        have hfun : (fun u : ℝ => ψ (u + (k : ℝ) * T)) =
            fun u : ℝ => cexp (-I * ((m : ℂ) / (n : ℂ)) * (T : ℂ)) ^ k * ψ u := by
          ext u
          dsimp [ψ]
          have hper_k : φ (u + (k : ℝ) * T) = φ u := by
            simpa [mul_comm, nsmul_eq_mul] using hper.nat_mul k u
          rw [hper_k, ← Complex.exp_nat_mul]
          calc
            φ u * cexp (-I * ((m : ℂ) / (n : ℂ)) * ((u + (k : ℝ) * T : ℝ) : ℂ))
              = φ u * (cexp (-I * ((m : ℂ) / (n : ℂ)) * (u : ℂ)) *
                  cexp ((k : ℕ) * (-I * ((m : ℂ) / (n : ℂ)) * (T : ℂ)))) := by
                rw [← Complex.exp_add]
                congr 2
                push_cast
                ring
            _ = cexp ((k : ℕ) * (-I * ((m : ℂ) / (n : ℂ)) * (T : ℂ))) *
                  (φ u * cexp (-I * ((m : ℂ) / (n : ℂ)) * (u : ℂ))) := by ring
        rw [hfun, intervalIntegral.integral_const_mul]
      rw [hshift, hterm]
      ring
  rw [hsplit n]
  let ω : ℂ := cexp (-I * ((m : ℂ) / (n : ℂ)) * (T : ℂ))
  have hω_pow : ω ^ n = 1 := by
    dsimp [ω, T]
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (-I * ((m : ℂ) / (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      field_simp [hnC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hdiv
  · rcases hdiv with ⟨d, rfl⟩
    have hω_one : ω = 1 := by
      dsimp [ω, T]
      have hexp : -I * (((n * d : ℕ) : ℂ) / (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-d : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast
        field_simp [hnC]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    change (n : ℝ)⁻¹ • ((∑ _j ∈ Finset.range n, ω ^ _j) * ∫ u in (0 : ℝ)..T, ψ u) = _
    simp only [hω_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsmul : (n : ℝ)⁻¹ • ((n : ℂ) * ∫ u in (0 : ℝ)..T, ψ u) = ∫ u in (0 : ℝ)..T, ψ u := by
      rw [Complex.real_smul]
      push_cast
      field_simp [hnC]
    rw [hsmul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [ψ]
    congr 2
    rw [Nat.mul_div_cancel_left d (by omega : 0 < n)]
    push_cast
    field_simp [hnC]
  · have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hk_eq : -(m : ℂ) / (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I =
          (k : ℂ) * (2 * Real.pi * I) := by
        linear_combination hk
      have hdiv_C : -(m : ℂ) / (n : ℂ) = (k : ℂ) := by
        have hpiI : ((2 * Real.pi : ℝ) : ℂ) * I ≠ 0 :=
          mul_ne_zero (ofReal_ne_zero.mpr T_pos.ne') I_ne_zero
        calc
          -(m : ℂ) / (n : ℂ)
            = (-(m : ℂ) / (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I) /
                (((2 * Real.pi : ℝ) : ℂ) * I) := by
              field_simp [hpiI]
          _ = ((k : ℂ) * (2 * Real.pi * I)) / (((2 * Real.pi : ℝ) : ℂ) * I) := by
              rw [hk_eq]
          _ = (k : ℂ) := by push_cast; field_simp [hpiI]
      have hmn_C : -(m : ℂ) = (k : ℂ) * (n : ℂ) := by
        calc
          -(m : ℂ) = (-(m : ℂ) / (n : ℂ)) * (n : ℂ) := by field_simp [hnC]
          _ = (k : ℂ) * (n : ℂ) := by rw [hdiv_C]
      have hmn_Z : -(m : ℤ) = k * (n : ℤ) := by exact_mod_cast hmn_C
      have hnn : 0 ≤ -k := by
        by_contra hlt
        have hk_pos : 0 < k := by linarith
        have hn_pos : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
        have : k * (n : ℤ) > 0 := mul_pos hk_pos hn_pos
        linarith
      have hZ : (m : ℤ) = ((((-k).natAbs * n : ℕ) : ℤ)) := by
        rw [Nat.cast_mul, Int.natAbs_of_nonneg hnn]
        linarith
      have hnat : m = n * (-k).natAbs := by
        have : m = (-k).natAbs * n := by exact_mod_cast hZ
        rw [this, mul_comm]
      exact hdiv ⟨(-k).natAbs, hnat⟩
    have hsum_zero : ∑ j ∈ Finset.range n, ω ^ j = 0 := by
      have hgeom := mul_geom_sum ω n
      rw [hω_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)
    change (n : ℝ)⁻¹ • ((∑ j ∈ Finset.range n, ω ^ j) * ∫ u in (0 : ℝ)..T, ψ u) = 0
    rw [hsum_zero, zero_mul, smul_zero]

/-- A nonzero continuous `2π`-periodic function `φ : ℝ → ℂ` with zero mean satisfying either
even symmetry `∀ t, φ (-t) = φ t` or odd symmetry `∀ t, φ (-t) = -φ t` has linearly independent
positive integer dilations `t ↦ φ (n * t)` (`1 ≤ n ≤ N`). -/
lemma positive_dilations_zero (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hper : Function.Periodic φ T) (hmean : (∫ t in (0 : ℝ)..T, φ t) = 0)
    (hnonzero : ∃ t₀ : ℝ, φ t₀ ≠ 0)
    (hsym : (∀ t, φ (-t) = φ t) ∨ (∀ t, φ (-t) = -φ t))
    (N : ℕ) (w : ℕ → ℂ)
    (hrel : ∀ t : ℝ, (∑ n ∈ Finset.Icc 1 N, w n * φ ((n : ℝ) * t)) = 0) :
    ∀ n ∈ Finset.Icc 1 N, w n = 0 := by
  let coeff : ℤ → ℂ := fun k => ∫ t in (0 : ℝ)..T, φ t * exp (-I * (k : ℂ) * (t : ℂ))
  have hsym_coeff : ∀ k : ℤ, coeff (-k) = coeff k ∨ coeff (-k) = -coeff k := by
    intro k
    have hper_psi : Function.Periodic (fun t : ℝ => φ t * exp (-I * (k : ℂ) * (t : ℂ))) T := by
      intro t
      dsimp only
      rw [hper t]
      congr 1
      rw [show -I * (k : ℂ) * ((t + T : ℝ) : ℂ) =
          -I * (k : ℂ) * (t : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by
        dsimp [T]; push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hshift : (∫ t in (-T)..(0 : ℝ), φ t * exp (-I * (k : ℂ) * (t : ℂ))) =
        ∫ t in (0 : ℝ)..T, φ t * exp (-I * (k : ℂ) * (t : ℂ)) := by
      simpa [neg_add_cancel, zero_add] using hper_psi.intervalIntegral_add_eq (-T) 0
    rcases hsym with heven | hodd
    · left
      dsimp [coeff]
      have hrew : (fun t : ℝ => φ t * exp (-I * ((-k : ℤ) : ℂ) * (t : ℂ))) =
          fun t : ℝ => φ (-t) * exp (-I * (k : ℂ) * ((-t : ℝ) : ℂ)) := by
        ext t
        rw [heven t]
        congr 2
        push_cast
        ring
      rw [hrew, intervalIntegral.integral_comp_neg (a := 0) (b := T)
        (fun t : ℝ => φ t * exp (-I * (k : ℂ) * (t : ℂ))), neg_zero, hshift]
    · right
      dsimp [coeff]
      have hrew : (fun t : ℝ => φ t * exp (-I * ((-k : ℤ) : ℂ) * (t : ℂ))) =
          fun t : ℝ => -(φ (-t) * exp (-I * (k : ℂ) * ((-t : ℝ) : ℂ))) := by
        ext t
        have hneg : φ (-t) = -φ t := hodd t
        have hpos_eq : φ t = -φ (-t) := by
          calc
            φ t = -(-φ t) := (neg_neg _).symm
            _ = -φ (-t) := by rw [hneg]
        rw [hpos_eq]
        push_cast
        ring
      rw [hrew, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_neg (a := 0) (b := T)
          (fun t : ℝ => φ t * exp (-I * (k : ℂ) * (t : ℂ))), neg_zero, hshift]
  have hex_pos : ∃ d : ℕ, 1 ≤ d ∧ coeff d ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k : ℤ, coeff k = 0 := by
      intro k
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have hpos : 1 ≤ k.natAbs := by omega
        have hk_abs := hnone k.natAbs hpos
        have hk_eq : k = -(k.natAbs : ℤ) := by omega
        rw [hk_eq]
        rcases hsym_coeff k.natAbs with h1 | h2
        · rw [h1, hk_abs]
        · rw [h2, hk_abs, neg_zero]
      · simpa [coeff] using hmean
      · have hpos : 1 ≤ k.natAbs := by omega
        have hk_eq : k = (k.natAbs : ℤ) := by omega
        rw [hk_eq]
        exact hnone k.natAbs hpos
    rcases hnonzero with ⟨t₀, ht₀⟩
    exact ht₀ (eq_zero_of_forall_fourier_eq_zero φ hcont hper hall t₀)
  classical
  let d₀ := Nat.find hex_pos
  have hd₀_spec : 1 ≤ d₀ ∧ coeff d₀ ≠ 0 := Nat.find_spec hex_pos
  by_contra hnot
  push Not at hnot
  have hex_w : ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ w n ≠ 0 := by
    rcases hnot with ⟨n, hn, hwn⟩
    rw [Finset.mem_Icc] at hn
    exact ⟨n, hn.1, hn.2, hwn⟩
  let n₀ := Nat.find hex_w
  have hn₀_spec : 1 ≤ n₀ ∧ n₀ ≤ N ∧ w n₀ ≠ 0 := Nat.find_spec hex_w
  have hint_zero : (∫ t in (0 : ℝ)..T,
      (∑ n ∈ Finset.Icc 1 N, w n * φ ((n : ℝ) * t)) *
        exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ))) = 0 := by
    have hfun : (fun t : ℝ => (∑ n ∈ Finset.Icc 1 N, w n * φ ((n : ℝ) * t)) *
        exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ))) = fun _ => 0 := by
      ext t
      rw [hrel t, zero_mul]
    rw [hfun, intervalIntegral.integral_zero]
  have hterm_int : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun t : ℝ =>
        w n * (φ ((n : ℝ) * t) * exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ)))) volume 0 T := by
    intro n _
    refine (Continuous.mul continuous_const ((hcont.comp (continuous_const.mul continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  have hsum_int : (∫ t in (0 : ℝ)..T,
      ∑ n ∈ Finset.Icc 1 N,
        w n * (φ ((n : ℝ) * t) * exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ)))) =
      ∑ n ∈ Finset.Icc 1 N,
        w n * ∫ t in (0 : ℝ)..T,
          φ ((n : ℝ) * t) * exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ)) := by
    rw [intervalIntegral.integral_finsetSum hterm_int]
    refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  have hzero_sum : ∑ n ∈ Finset.Icc 1 N,
      w n * ∫ t in (0 : ℝ)..T,
        φ ((n : ℝ) * t) * exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ)) = 0 := by
    rw [← hsum_int]
    convert hint_zero using 2
    ext t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  have honly : ∑ n ∈ Finset.Icc 1 N,
      w n * ∫ t in (0 : ℝ)..T,
        φ ((n : ℝ) * t) * exp (-I * ((d₀ * n₀ : ℕ) : ℂ) * (t : ℂ)) =
      w n₀ * coeff d₀ := by
    rw [Finset.sum_eq_single n₀]
    · rw [integral_dilate_fourier φ hcont hper n₀ (d₀ * n₀) hn₀_spec.1]
      rw [if_pos (dvd_mul_left n₀ d₀)]
      rw [Nat.mul_div_cancel d₀ (by omega : 0 < n₀)]
      rfl
    · intro n hn hne
      rw [Finset.mem_Icc] at hn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hwn0 : w n = 0 := by
          by_contra hw
          exact Nat.find_min hex_w hlt ⟨hn.1, hn.2, hw⟩
        rw [hwn0, zero_mul]
      · rw [integral_dilate_fourier φ hcont hper n (d₀ * n₀) hn.1]
        split_ifs with hdiv
        · have hd_lt : (d₀ * n₀) / n < d₀ := by
            have hd_pos : 0 < d₀ := hd₀_spec.1
            have hmul : (d₀ * n₀) / n * n = d₀ * n₀ := Nat.div_mul_cancel hdiv
            nlinarith
          have hd_pos : 1 ≤ (d₀ * n₀) / n := by
            have hmul_pos : 0 < d₀ * n₀ := Nat.mul_pos hd₀_spec.1 hn₀_spec.1
            exact Nat.div_pos (Nat.le_of_dvd hmul_pos hdiv) hn.1
          have hcoeff0 : coeff ((d₀ * n₀) / n : ℕ) = 0 := by
            by_contra hc
            exact Nat.find_min hex_pos hd_lt ⟨hd_pos, hc⟩
          change w n * coeff ((d₀ * n₀) / n : ℕ) = 0
          rw [hcoeff0, mul_zero]
        · rw [mul_zero]
    · intro hnin
      exfalso
      exact hnin (Finset.mem_Icc.mpr ⟨hn₀_spec.1, hn₀_spec.2.1⟩)
  rw [honly] at hzero_sum
  rcases mul_eq_zero.mp hzero_sum with hw0 | hc0
  · exact hn₀_spec.2.2 hw0
  · exact hd₀_spec.2 hc0

end OMA.P_mo_467201

/-- Solution to `OMA.S_mo_467201.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  intro f hf_cont hf_per hf_ne hf_inj hf_mean
  rw [linearIndependent_iff']
  intro s c hsum
  classical
  let a : ℤ → ℂ := fun n => if n ∈ s then c n else 0
  let N : ℕ := s.sup Int.natAbs
  have ha_eval : ∀ t : ℝ, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n * f ((n : ℝ) * t) = 0 := by
    intro t
    have hpt : (∑ n ∈ s, c n • (fun x : ℝ => f ((n : ℝ) * x))) t = 0 := by
      rw [hsum]
      rfl
    have hsum_s : ∑ n ∈ s, a n * f ((n : ℝ) * t) = 0 := by
      simpa [a, Finset.sum_apply, smul_eq_mul] using hpt
    rw [← hsum_s]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      have habs : n.natAbs ≤ N := Finset.le_sup hn
      rw [Finset.mem_Icc]
      rcases Int.natAbs_eq n with h | h <;> constructor <;> omega
    · intro n _ hnin
      simp [a, hnin]
  have ha0 : a 0 = 0 := by
    have hint_zero : (∫ t in (0 : ℝ)..OMA.P_mo_467201.T,
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n * f ((n : ℝ) * t)) = 0 := by
      have hfun : (fun t : ℝ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n * f ((n : ℝ) * t)) =
          fun _ => 0 := funext ha_eval
      rw [hfun, intervalIntegral.integral_zero]
    have hterm_int : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        IntervalIntegrable (fun t : ℝ => a n * f ((n : ℝ) * t)) MeasureTheory.volume 0
          OMA.P_mo_467201.T := fun n _ =>
      (continuous_const.mul (hf_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hterm_int] at hint_zero
    have honly : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ t in (0 : ℝ)..OMA.P_mo_467201.T, a n * f ((n : ℝ) * t) =
        a 0 * ((OMA.P_mo_467201.T : ℂ) * f 0) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [intervalIntegral.integral_const_mul]
        simp [OMA.P_mo_467201.T]
      · intro n _ hne
        rw [intervalIntegral.integral_const_mul,
          OMA.P_mo_467201.integral_dilate_eq_zero f hf_cont hf_per hf_mean n hne, mul_zero]
      · intro h0
        exfalso
        apply h0
        rw [Finset.mem_Icc]
        omega
    rw [honly] at hint_zero
    rcases mul_eq_zero.mp hint_zero with ha | hT
    · exact ha
    · exfalso
      rcases mul_eq_zero.mp hT with hpi | hf0
      · have : (OMA.P_mo_467201.T : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr OMA.P_mo_467201.T_pos.ne'
        exact this hpi
      · exact hf_ne 0 hf0
  let g : ℝ → ℂ := fun t => (f t + f (-t)) / 2
  let h : ℝ → ℂ := fun t => (f t - f (-t)) / 2
  have hg_cont : Continuous g := ((hf_cont.add (hf_cont.comp continuous_neg)).div_const 2)
  have hh_cont : Continuous h := ((hf_cont.sub (hf_cont.comp continuous_neg)).div_const 2)
  have hg_per : Function.Periodic g OMA.P_mo_467201.T := fun t => by
    dsimp [g]
    have h1 := hf_per t
    have h2 : f (-(t + OMA.P_mo_467201.T)) = f (-t) := by
      rw [show -(t + OMA.P_mo_467201.T) = (-t - OMA.P_mo_467201.T) by ring]
      simpa using (hf_per (-t - OMA.P_mo_467201.T)).symm
    rw [h1, h2]
  have hh_per : Function.Periodic h OMA.P_mo_467201.T := fun t => by
    dsimp [h]
    have h1 := hf_per t
    have h2 : f (-(t + OMA.P_mo_467201.T)) = f (-t) := by
      rw [show -(t + OMA.P_mo_467201.T) = (-t - OMA.P_mo_467201.T) by ring]
      simpa using (hf_per (-t - OMA.P_mo_467201.T)).symm
    rw [h1, h2]
  have hmean_neg : (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f (-t)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := 0) (b := OMA.P_mo_467201.T)
    have hshift : (∫ t in (-OMA.P_mo_467201.T)..(0 : ℝ), f t) =
        ∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f t := by
      simpa [neg_add_cancel, zero_add] using
        hf_per.intervalIntegral_add_eq (-OMA.P_mo_467201.T) 0
    rw [neg_zero, hshift, hf_mean] at hcomp
    exact hcomp
  have hg_mean : (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, g t) = 0 := by
    dsimp [g]
    rw [intervalIntegral.integral_div]
    have hadd : (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f t + f (-t)) =
        (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f t) +
          (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f (-t)) :=
      intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _)
        ((hf_cont.comp continuous_neg).intervalIntegrable _ _)
    rw [hadd, hf_mean, hmean_neg, add_zero, zero_div]
  have hh_mean : (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, h t) = 0 := by
    dsimp [h]
    rw [intervalIntegral.integral_div]
    have hsub : (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f t - f (-t)) =
        (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f t) -
          (∫ t in (0 : ℝ)..OMA.P_mo_467201.T, f (-t)) :=
      intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
        ((hf_cont.comp continuous_neg).intervalIntegrable _ _)
    rw [hsub, hf_mean, hmean_neg, sub_zero, zero_div]
  have hg_nz : ∃ t₀, g t₀ ≠ 0 := ⟨0, by simpa [g] using hf_ne 0⟩
  have hh_nz : ∃ t₀, h t₀ ≠ 0 := by
    refine ⟨Real.pi / 2, ?_⟩
    dsimp [h]
    have hper_pt : f (-(Real.pi / 2)) = f (3 * Real.pi / 2) := by
      have h1 := hf_per (-(Real.pi / 2))
      rw [show -(Real.pi / 2) + OMA.P_mo_467201.T = 3 * Real.pi / 2 by
        dsimp [OMA.P_mo_467201.T]; ring] at h1
      exact h1.symm
    rw [hper_pt]
    intro heq
    have hsub0 : f (Real.pi / 2) - f (3 * Real.pi / 2) = 0 := by
      simpa using (div_eq_zero_iff.mp heq).resolve_right (by norm_num)
    have hf_eq : f (Real.pi / 2) = f (3 * Real.pi / 2) := sub_eq_zero.mp hsub0
    have hm1 : Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hm2 : 3 * Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hpt := hf_inj hm1 hm2 hf_eq
    linarith [Real.pi_pos]
  have hsplit_sum : ∀ t : ℝ,
      ∑ n ∈ Finset.Icc 1 N, (a n * f ((n : ℝ) * t) + a (-n) * f (-(n : ℝ) * t)) = 0 := by
    intro t
    have hbij : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert 0 ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) ∪
          (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hm1, hm2⟩
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · right; right
          refine ⟨m.natAbs, ⟨?_, ?_⟩, ?_⟩
          · omega
          · have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
            omega
          · have : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
            omega
        · left; rfl
        · right; left
          refine ⟨m.natAbs, ⟨?_, ?_⟩, ?_⟩
          · omega
          · have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
            omega
          · exact Int.natAbs_of_nonneg hm_pos.le
      · rintro (rfl | ⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩) <;> constructor <;> omega
    have hdisj_lr : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)))
        ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      rcases Finset.mem_image.mp h1 with ⟨n1, hn1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨n2, hn2, heq⟩
      rw [Finset.mem_Icc] at hn1 hn2
      omega
    have hdisj_0 : (0 : ℤ) ∉ (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) ∪
        (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨n, hn, heq⟩ | ⟨n, hn, heq⟩) <;> omega
    have hsum := ha_eval t
    rw [hbij, Finset.sum_insert hdisj_0, Finset.sum_union hdisj_lr,
      Finset.sum_image (fun x _ y _ h => by exact_mod_cast h),
      Finset.sum_image (fun x _ y _ h => by exact_mod_cast neg_inj.mp h)] at hsum
    simpa [ha0, Finset.sum_add_distrib] using hsum
  have hg_rel : ∀ t : ℝ, (∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g ((n : ℝ) * t)) = 0 := by
    intro t
    have h1 := hsplit_sum t
    have h2 := hsplit_sum (-t)
    have hadd : ∑ n ∈ Finset.Icc 1 N,
        ((a n * f ((n : ℝ) * t) + a (-n) * f (-(n : ℝ) * t)) +
         (a n * f ((n : ℝ) * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) = 0 := by
      rw [Finset.sum_add_distrib, h1, h2, add_zero]
    have hscale : ∑ n ∈ Finset.Icc 1 N, (a n + a (-n)) * g ((n : ℝ) * t) =
        (∑ n ∈ Finset.Icc 1 N,
          ((a n * f ((n : ℝ) * t) + a (-n) * f (-(n : ℝ) * t)) +
           (a n * f ((n : ℝ) * (-t)) + a (-n) * f (-(n : ℝ) * (-t))))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [g]
      have hm1 : (n : ℝ) * (-t) = -((n : ℝ) * t) := by ring
      have hm2 : -(n : ℝ) * (-t) = (n : ℝ) * t := by ring
      rw [hm1, hm2]
      ring
    rw [hscale, hadd, zero_div]
  have hh_rel : ∀ t : ℝ, (∑ n ∈ Finset.Icc 1 N, (a n - a (-n)) * h ((n : ℝ) * t)) = 0 := by
    intro t
    have h1 := hsplit_sum t
    have h2 := hsplit_sum (-t)
    have hsub : ∑ n ∈ Finset.Icc 1 N,
        ((a n * f ((n : ℝ) * t) + a (-n) * f (-(n : ℝ) * t)) -
         (a n * f ((n : ℝ) * (-t)) + a (-n) * f (-(n : ℝ) * (-t)))) = 0 := by
      rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hscale : ∑ n ∈ Finset.Icc 1 N, (a n - a (-n)) * h ((n : ℝ) * t) =
        (∑ n ∈ Finset.Icc 1 N,
          ((a n * f ((n : ℝ) * t) + a (-n) * f (-(n : ℝ) * t)) -
           (a n * f ((n : ℝ) * (-t)) + a (-n) * f (-(n : ℝ) * (-t))))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [h]
      have hm1 : (n : ℝ) * (-t) = -((n : ℝ) * t) := by ring
      have hm2 : -(n : ℝ) * (-t) = (n : ℝ) * t := by ring
      rw [hm1, hm2]
      ring
    rw [hscale, hsub, zero_div]
  have hg_zero : ∀ n ∈ Finset.Icc 1 N, a n + a (-n) = 0 :=
    OMA.P_mo_467201.positive_dilations_zero g hg_cont hg_per hg_mean hg_nz
      (Or.inl fun t => by dsimp [g]; ring) N (fun n => a n + a (-n)) hg_rel
  have hh_zero : ∀ n ∈ Finset.Icc 1 N, a n - a (-n) = 0 :=
    OMA.P_mo_467201.positive_dilations_zero h hh_cont hh_per hh_mean hh_nz
      (Or.inr fun t => by dsimp [h]; ring) N (fun n => a n - a (-n)) hh_rel
  intro n hn
  have hmem : n.natAbs ≤ N := Finset.le_sup hn
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hm : n.natAbs ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hmem⟩
    have hp := hg_zero n.natAbs hm
    have hq := hh_zero n.natAbs hm
    have hn_eq : n = -(n.natAbs : ℤ) := by omega
    have han : a n = 0 := by
      rw [hn_eq]
      linear_combination (hp - hq) / 2
    simpa [a, hn] using han
  · simpa [a, hn] using ha0
  · have hm : n.natAbs ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hmem⟩
    have hp := hg_zero n.natAbs hm
    have hq := hh_zero n.natAbs hm
    have hn_eq : n = (n.natAbs : ℤ) := by omega
    have han : a n = 0 := by
      rw [hn_eq]
      linear_combination (hp + hq) / 2
    simpa [a, hn] using han
