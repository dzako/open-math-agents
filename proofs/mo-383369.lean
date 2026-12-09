import OMAStatements.S_mo_383369
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_mo_383369_proof

open OMA.S_mo_383369

/-- Continuity of parametric integrals of a continuous function of a locally bounded,
pointwise continuous family, against a bounded weight. -/
theorem cont_param {X P : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [TopologicalSpace P] [FirstCountableTopology P]
    (h : ℝ → ℝ) (hh : Continuous h) (U : P → X → ℝ) (hUm : ∀ p, Measurable (U p))
    (hUc : ∀ x, Continuous fun p => U p x)
    (hUb : ∀ p0, ∃ R, ∀ᶠ p in 𝓝 p0, ∀ x, |U p x| ≤ R)
    (ψ : X → ℝ) (hψm : Measurable ψ) (D : ℝ) (hψ : ∀ x, |ψ x| ≤ D) :
    Continuous fun p => ∫ x, h (U p x) * ψ x ∂μ := by
  rw [continuous_iff_continuousAt]
  intro p0
  obtain ⟨R, hR⟩ := hUb p0
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => M * D) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun p =>
      ((hh.measurable.comp (hUm p)).mul hψm).aestronglyMeasurable
  · filter_upwards [hR] with p hp
    refine Eventually.of_forall fun x => ?_
    have h1 : U p x ∈ Set.Icc (-R) R := abs_le.1 (hp x)
    have h2 := hM _ h1
    rw [norm_mul]
    have h3 : ‖ψ x‖ ≤ D := by rw [Real.norm_eq_abs]; exact hψ x
    exact mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
  · exact Eventually.of_forall fun x =>
      ((hh.comp (hUc x)).mul continuous_const).continuousAt

theorem psi_key (g : ℝ → ℝ) (hg : Continuous g) (hmono : Monotone g) (a b : ℝ) :
    (∫ t in (0 : ℝ)..a, g t) - (∫ t in (0 : ℝ)..b, g t) ≤ g a * (a - b) := by
  rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  rcases le_total b a with hba | hab
  · calc (∫ t in b..a, g t) ≤ ∫ _ in b..a, g a :=
          intervalIntegral.integral_mono_on hba (hg.intervalIntegrable _ _)
            intervalIntegrable_const (fun t ht => hmono ht.2)
      _ = g a * (a - b) := by simp [mul_comm]
  · rw [intervalIntegral.integral_symm]
    have : (∫ _ in a..b, g a) ≤ ∫ t in a..b, g t :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hg.intervalIntegrable _ _) (fun t ht => hmono ht.1)
    simp at this
    nlinarith

theorem psi_nonneg (g : ℝ → ℝ) (hg : Continuous g) (hmono : Monotone g) (h0 : g 0 = 0) (a : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..a, g t := by
  rcases le_total 0 a with ha | ha
  · exact intervalIntegral.integral_nonneg ha (fun t ht => h0 ▸ hmono ht.1)
  · rw [intervalIntegral.integral_symm]
    have : ∫ t in a..0, g t ≤ ∫ _ in a..0, (0 : ℝ) :=
      intervalIntegral.integral_mono_on ha (hg.intervalIntegrable _ _) intervalIntegrable_const
        (fun t ht => h0 ▸ hmono ht.2)
    simp at this
    linarith

theorem expansion_add_single {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (c : Fin k → ℝ) (i : Fin k)
    (t : ℝ) (x : X) :
    expansion φ (c + Pi.single i t) x = expansion φ c x + t * φ i x := by
  unfold expansion
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem expansion_bound {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ i x, ‖φ i x‖ ≤ B) (c : Fin k → ℝ) (x : X) :
    |expansion φ c x| ≤ k * ‖c‖ * B := by
  unfold expansion
  calc |∑ i, c i * φ i x| ≤ ∑ i, |c i * φ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ‖c‖ * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have h1 : |c i| ≤ ‖c‖ := by
          have := norm_le_pi_norm c i; rwa [Real.norm_eq_abs] at this
        have h2 : |φ i x| ≤ B := by have := hφ i x; rwa [Real.norm_eq_abs] at this
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = k * ‖c‖ * B := by simp; ring

theorem expansion_meas {X : Type} [MeasurableSpace X] {k : ℕ} (φ : Fin k → X → ℝ)
    (hφ : ∀ i, Measurable (φ i)) (c : Fin k → ℝ) : Measurable (expansion φ c) := by
  unfold expansion
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (hφ i))

theorem expansion_cont {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (x : X) :
    Continuous fun c => expansion φ c x := by
  unfold expansion
  fun_prop

theorem integ_bdd {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h : ℝ → ℝ) (hh : Continuous h) (U : X → ℝ) (hU : Measurable U) (R : ℝ)
    (hR : ∀ x, |U x| ≤ R) (ψ : X → ℝ) (hψm : Measurable ψ) (D : ℝ) (hψ : ∀ x, |ψ x| ≤ D) :
    Integrable (fun x => h (U x) * ψ x) μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh.continuousOn
  refine Integrable.of_bound ((hh.measurable.comp hU).mul hψm).aestronglyMeasurable (M * D)
    (Eventually.of_forall fun x => ?_)
  have h2 := hM _ (abs_le.1 (hR x))
  rw [norm_mul]
  have h3 : ‖ψ x‖ ≤ D := by rw [Real.norm_eq_abs]; exact hψ x
  exact mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)

end OMA.S_mo_383369_proof

open OMA.S_mo_383369_proof OMA.S_mo_383369 in
theorem OMA.solution : type_of% @OMA.S_mo_383369.main := by
  intro X _ μ _ k φ lam b ζ hφm ⟨B, hB0, hB⟩ hlam hζc hζ0 hζ00 hmono hdiff hderiv
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨0, fun i => i.elim0⟩
  set g : ℝ → ℝ := fun t => ζ t * t with hgdef
  have hg : Continuous g := hζc.mul continuous_id
  have g0 : g 0 = 0 := by simp [g]
  set Ψ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g t with hΨdef
  have hΨc : Continuous Ψ :=
    intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  have hφb : ∀ i x, |φ i x| ≤ B := fun i x => by have := hB i x; rwa [Real.norm_eq_abs] at this
  let J : (Fin k → ℝ) → ℝ := fun c =>
    (∑ i, (lam i / 2 * c i ^ 2 - b i * c i)) + ∫ x, Ψ (expansion φ c x) * 1 ∂μ
  have hJc : Continuous J := by
    refine Continuous.add (by fun_prop) ?_
    refine cont_param μ Ψ hΨc (fun c x => expansion φ c x) (fun c => expansion_meas φ hφm c)
      (fun x => expansion_cont φ x) ?_ (fun _ => 1) measurable_const 1 (fun _ => by simp)
    intro p0
    refine ⟨k * (‖p0‖ + 1) * B, ?_⟩
    filter_upwards [Metric.ball_mem_nhds p0 one_pos] with p hp x
    refine (expansion_bound φ B hB0 hB p x).trans ?_
    have h1 : ‖p‖ ≤ ‖p0‖ + 1 := by
      have := norm_le_norm_add_norm_sub' p p0
      rw [Metric.mem_ball, dist_eq_norm] at hp
      linarith
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    gcongr
  -- coercivity
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set Λ := Finset.univ.inf' hne lam with hΛdef
  have hΛ : 0 < Λ := (Finset.lt_inf'_iff hne).2 (fun i _ => hlam i)
  have hΛle : ∀ i, Λ ≤ lam i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  set S := ∑ i, |b i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hJlow : ∀ c, Λ / 2 * ‖c‖ ^ 2 - S * ‖c‖ ≤ J c := by
    intro c
    have hint : 0 ≤ ∫ x, Ψ (expansion φ c x) * 1 ∂μ :=
      integral_nonneg (fun x => by simp only [mul_one]; exact psi_nonneg g hg hmono g0 _)
    have hsq : ‖c‖ ^ 2 ≤ ∑ i, c i ^ 2 := by
      have hn : ‖c‖ ≤ Real.sqrt (∑ i, c i ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => c j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      calc ‖c‖ ^ 2 ≤ (Real.sqrt (∑ i, c i ^ 2)) ^ 2 := by gcongr
        _ = ∑ i, c i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have h1 : ∑ i, (lam i / 2 * c i ^ 2 - b i * c i) ≥
        ∑ i, (Λ / 2 * c i ^ 2 - |b i| * ‖c‖) := by
      apply Finset.sum_le_sum
      intro i _
      have a1 : Λ / 2 * c i ^ 2 ≤ lam i / 2 * c i ^ 2 := by
        have := hΛle i; have := sq_nonneg (c i); nlinarith
      have a2 : b i * c i ≤ |b i| * ‖c‖ := by
        have h3 : |c i| ≤ ‖c‖ := by
          have := norm_le_pi_norm c i; rwa [Real.norm_eq_abs] at this
        calc b i * c i ≤ |b i * c i| := le_abs_self _
          _ = |b i| * |c i| := abs_mul _ _
          _ ≤ |b i| * ‖c‖ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      linarith
    have h1' : ∑ i, (Λ / 2 * c i ^ 2 - |b i| * ‖c‖) = Λ / 2 * ∑ i, c i ^ 2 - S * ‖c‖ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    show _ ≤ (∑ i, (lam i / 2 * c i ^ 2 - b i * c i)) + ∫ x, Ψ (expansion φ c x) * 1 ∂μ
    have : Λ / 2 * ‖c‖ ^ 2 ≤ Λ / 2 * ∑ i, c i ^ 2 := by
      apply mul_le_mul_of_nonneg_left hsq; linarith
    linarith
  have hlim : Tendsto J (cocompact (Fin k → ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_norm_cocompact_atTop
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop ((2 * S + 2) / Λ))] with c hc
    have h1 := hJlow c
    have h2 : (2 * S + 2) ≤ Λ * ‖c‖ := by
      rw [div_le_iff₀ hΛ] at hc; linarith
    have hn : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith
  obtain ⟨cs, hcs⟩ := hJc.exists_forall_le hlim
  refine ⟨cs, fun i => ?_⟩
  set u := expansion φ cs with hu
  have hub : ∀ x, |u x| ≤ k * ‖cs‖ * B := fun x => expansion_bound φ B hB0 hB cs x
  let H : ℝ → ℝ := fun t =>
    lam i * cs i + lam i * t / 2 - b i + ∫ x, g (u x + t * φ i x) * φ i x ∂μ
  have hHc : Continuous H := by
    refine Continuous.add (by fun_prop) ?_
    refine cont_param μ g hg (fun t x => u x + t * φ i x)
      (fun t => (expansion_meas φ hφm cs).add (measurable_const.mul (hφm i)))
      (fun x => by fun_prop) ?_ (φ i) (hφm i) B (hφb i)
    intro t0
    refine ⟨k * ‖cs‖ * B + (|t0| + 1) * B, ?_⟩
    filter_upwards [Metric.ball_mem_nhds t0 one_pos] with t ht x
    have h1 : |t| ≤ |t0| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t t0
      linarith
    calc |u x + t * φ i x| ≤ |u x| + |t * φ i x| := abs_add_le _ _
      _ ≤ k * ‖cs‖ * B + (|t0| + 1) * B := by
        rw [abs_mul]
        exact add_le_add (hub x) (mul_le_mul h1 (hφb i x) (abs_nonneg _) (by positivity))
  have hkey : ∀ t, 0 ≤ t * H t := by
    intro t
    have hmin := hcs (cs + Pi.single i t)
    set c' : Fin k → ℝ := cs + Pi.single i t with hc'
    have hexp : ∀ x, expansion φ (cs + Pi.single i t) x = u x + t * φ i x :=
      fun x => expansion_add_single φ cs i t x
    have hsum : (∑ j, (lam j / 2 * c' j ^ 2 - b j * c' j)) -
        (∑ j, (lam j / 2 * cs j ^ 2 - b j * cs j)) =
        t * (lam i * cs i + lam i * t / 2 - b i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [c', Pi.add_apply, Pi.single_eq_same]; ring
      · intro j _ hj; simp [c', Pi.single_eq_of_ne hj]
      · simp
    have hR1 : ∀ x, |expansion φ (cs + Pi.single i t) x| ≤ k * ‖cs + Pi.single i t‖ * B :=
      fun x => expansion_bound φ B hB0 hB _ x
    have hI1 := integ_bdd μ Ψ hΨc _ (expansion_meas φ hφm (cs + Pi.single i t)) _ hR1
      (fun _ => (1 : ℝ)) measurable_const 1 (fun _ => by simp)
    have hI0 := integ_bdd μ Ψ hΨc _ (expansion_meas φ hφm cs) _ hub
      (fun _ => (1 : ℝ)) measurable_const 1 (fun _ => by simp)
    have hbd2 : ∀ x, |u x + t * φ i x| ≤ k * ‖cs‖ * B + |t| * B := by
      intro x
      calc |u x + t * φ i x| ≤ |u x| + |t * φ i x| := abs_add_le _ _
        _ ≤ k * ‖cs‖ * B + |t| * B := by
          rw [abs_mul]; exact add_le_add (hub x) (mul_le_mul_of_nonneg_left (hφb i x) (abs_nonneg _))
    have hI2 := integ_bdd μ g hg _ ((expansion_meas φ hφm cs).add (measurable_const.mul (hφm i)))
      _ hbd2 (φ i) (hφm i) B (hφb i)
    have hint : (∫ x, Ψ (expansion φ (cs + Pi.single i t) x) * 1 ∂μ) -
        (∫ x, Ψ (expansion φ cs x) * 1 ∂μ) ≤ t * ∫ x, g (u x + t * φ i x) * φ i x ∂μ := by
      rw [← integral_sub hI1 hI0, ← integral_const_mul]
      refine integral_mono (hI1.sub hI0) (hI2.const_mul t) (fun x => ?_)
      simp only [mul_one, hexp]
      have := psi_key g hg hmono (u x + t * φ i x) (u x)
      simp only [Ψ] at this ⊢
      have e : g (u x + t * φ i x) * (u x + t * φ i x - u x) = t * (g (u x + t * φ i x) * φ i x) := by
        ring
      linarith
    have hJdef : J (cs + Pi.single i t) - J cs =
        ((∑ j, (lam j / 2 * c' j ^ 2 - b j * c' j)) -
          (∑ j, (lam j / 2 * cs j ^ 2 - b j * cs j))) +
        ((∫ x, Ψ (expansion φ (cs + Pi.single i t) x) * 1 ∂μ) -
          (∫ x, Ψ (expansion φ cs x) * 1 ∂μ)) := by
      simp only [J]; ring
    have : t * H t = t * (lam i * cs i + lam i * t / 2 - b i) +
        t * ∫ x, g (u x + t * φ i x) * φ i x ∂μ := by simp only [H]; ring
    rw [this]
    linarith
  have hpos : 0 ≤ H 0 := by
    refine ge_of_tendsto (hHc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have := hkey t
    exact (mul_nonneg_iff_of_pos_left ht).1 this
  have hneg : H 0 ≤ 0 := by
    refine le_of_tendsto (hHc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have := hkey t
    nlinarith
  have h0 : H 0 = 0 := le_antisymm hneg hpos
  simp only [H, zero_mul, add_zero, mul_zero, zero_div] at h0
  show lam i * cs i + ∫ x, ζ (u x) * u x * φ i x ∂μ = b i
  simp only [g] at h0
  linarith
