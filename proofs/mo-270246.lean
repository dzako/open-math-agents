import OMAStatements.S_mo_270246
import Mathlib

open OMA.S_mo_270246 Set
open scoped ContDiff

theorem OMA.mo270246_ode (Φ : ℝ → Jet → ℝ) (u : ℝ → ℝ) (hu : Continuous u) (t0 : ℝ) (ht0 : 0 ≤ t0)
    (hd : ∀ t ∈ Icc 0 t0, HasDerivAt (fun s => Φ s (jet u s)) (jet u t 0 * Φ t (jet u t)) t) :
    Φ t0 (jet u t0) * Real.exp (-∫ s in (0:ℝ)..t0, u s) = Φ 0 (jet u 0) := by
  let V : ℝ → ℝ := fun s => ∫ x in (0:ℝ)..s, u x
  have hV : ∀ t, HasDerivAt V (u t) t := fun t => (hu.integral_hasStrictDerivAt 0 t).hasDerivAt
  let h : ℝ → ℝ := fun s => Φ s (jet u s) * Real.exp (-V s)
  have hh : ∀ t ∈ Icc 0 t0, HasDerivAt h 0 t := by
    intro t ht
    have h1 := (hd t ht).mul ((hV t).neg.exp)
    have hj : jet u t 0 = u t := by simp [jet]
    rw [hj] at h1
    exact h1.congr_deriv (by ring)
  have hc := constant_of_has_deriv_right_zero (f := h) (a := 0) (b := t0)
    (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hh t (Ico_subset_Icc_self ht)).hasDerivWithinAt) t0 ⟨ht0, le_rfl⟩
  simpa [h, V] using hc

theorem OMA.mo270246_flat_left (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) (h0 : ∀ t ≤ a, f t = 0)
    (i : ℕ) : iteratedDeriv i f a = 0 := by
  have hcl : IsClosed {t | iteratedDeriv i f t = 0} :=
    isClosed_eq (hf.continuous_iteratedDeriv i (by exact_mod_cast le_top)) continuous_const
  have hsub : Iio a ⊆ {t | iteratedDeriv i f t = 0} := by
    intro t ht
    have : f =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds (show t < a from ht)) fun t' ht' => h0 t' (le_of_lt ht')
    simp only [mem_setOf_eq]
    rw [this.iteratedDeriv_eq]
    simp
  have := hcl.closure_subset_iff.mpr hsub
  rw [closure_Iio] at this
  exact this (Set.mem_Iic.mpr le_rfl)

theorem OMA.mo270246_flat_right (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) (h0 : ∀ t, a ≤ t → f t = 0)
    (i : ℕ) : iteratedDeriv i f a = 0 := by
  have hcl : IsClosed {t | iteratedDeriv i f t = 0} :=
    isClosed_eq (hf.continuous_iteratedDeriv i (by exact_mod_cast le_top)) continuous_const
  have hsub : Ioi a ⊆ {t | iteratedDeriv i f t = 0} := by
    intro t ht
    have : f =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds (show a < t from ht)) fun t' ht' => h0 t' (le_of_lt ht')
    simp only [mem_setOf_eq]
    rw [this.iteratedDeriv_eq]
    simp
  have := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioi] at this
  exact this (Set.mem_Ici.mpr le_rfl)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270246.main) := by
  intro hmain
  obtain ⟨N, r, hr, Φ, hpos, hder⟩ := hmain 0 (fun v => v 0) (by fun_prop)
  set t0 := r / 2 with ht0
  have ht0pos : 0 < t0 := by positivity
  let b : ℝ → ℝ := fun t => expNegInvGlue t * expNegInvGlue (t0 - t)
  have hb : ContDiff ℝ ∞ b :=
    expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hb0 : ∀ i, iteratedDeriv i b 0 = 0 := OMA.mo270246_flat_left b hb 0 (fun t ht => by
    simp [b, expNegInvGlue.zero_of_nonpos ht])
  have hbt : ∀ i, iteratedDeriv i b t0 = 0 := OMA.mo270246_flat_right b hb t0 (fun t ht => by
    simp [b, expNegInvGlue.zero_of_nonpos (by linarith : t0 - t ≤ 0)])
  have hbound : ∀ i, ∃ C : ℝ, ∀ t ∈ Icc 0 t0, ‖iteratedDeriv i b t‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (hb.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
  choose C hC using hbound
  set M := ∑ i ∈ Finset.range N, |C i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMb : ∀ i < N, ∀ t ∈ Icc 0 t0, |iteratedDeriv i b t| ≤ M := by
    intro i hi t ht
    calc |iteratedDeriv i b t| ≤ C i := hC i t ht
      _ ≤ |C i| := le_abs_self _
      _ ≤ M := Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr hi)
  set ε := r / (2 * (M + 1)) with hε
  have hεpos : 0 < ε := by positivity
  let u : ℝ → ℝ := fun t => ε * b t
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul hb
  have hju : ∀ t i, jet u t i = ε * iteratedDeriv i b t := by
    intro t i
    exact iteratedDeriv_const_mul ε ((hb.of_le (by exact_mod_cast le_top)).contDiffAt)
  have hZ : ∀ t, jet (fun _ => (0:ℝ)) t = fun _ => 0 := by
    intro t; funext i; simp [jet]
  have hu0 : jet u 0 = fun _ => 0 := by funext i; rw [hju, hb0]; simp
  have hut : jet u t0 = fun _ => 0 := by funext i; rw [hju, hbt]; simp
  have hin0 : ∀ t ∈ Icc 0 t0, inside N r t (fun _ => 0) := by
    intro t ht
    refine ⟨?_, fun i _ => by simpa using hr⟩
    rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hinu : ∀ t ∈ Icc 0 t0, inside N r t (jet u t) := by
    intro t ht
    refine ⟨(hin0 t ht).1, fun i hi => ?_⟩
    rw [hju, abs_mul, abs_of_pos hεpos]
    calc ε * |iteratedDeriv i b t| ≤ ε * M := by gcongr; exact hMb i hi t ht
      _ < r := by
        rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have e0 := OMA.mo270246_ode Φ (fun _ => 0) continuous_const t0 ht0pos.le (fun t ht =>
    hder (fun _ => 0) contDiff_const t (by rw [hZ]; exact hin0 t ht))
  have e1 := OMA.mo270246_ode Φ u hu.continuous t0 ht0pos.le (fun t ht =>
    hder u hu t (hinu t ht))
  rw [hZ, hZ] at e0
  rw [hu0, hut] at e1
  simp only [intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one] at e0
  rw [e0] at e1
  have hp : 0 < Φ 0 (fun _ => 0) := hpos 0 _ (hin0 0 ⟨le_rfl, ht0pos.le⟩)
  have hexp : Real.exp (-∫ s in (0:ℝ)..t0, u s) = 1 := by
    have := e1
    field_simp at this
    nlinarith [this]
  have hI : 0 < ∫ s in (0:ℝ)..t0, u s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hu.continuous.intervalIntegrable _ _) _ ht0pos
    intro t ht
    exact mul_pos hεpos (mul_pos (expNegInvGlue.pos_of_pos ht.1)
      (expNegInvGlue.pos_of_pos (by linarith [ht.2])))
  rw [Real.exp_eq_one_iff] at hexp
  linarith
