import OMAStatements.S_mo_59634
import Mathlib

namespace OMA.S_mo_59634.Proof

open MeasureTheory

/-!
Disproof of `OMA.S_mo_59634.main` at `n = 4`, `k = 2` using the alternating
partition `b = ![0, 1, 0, 1]` (the worked example `ρ = {{1, 3}, {2, 4}}` from the
source question), whose polytope `region b c` has exact volume `2 / 3 < √(3 / (2π))`.
-/

private def bEx : Fin 4 → Fin 2 := ![0, 1, 0, 1]

private def cEx : Fin (4 + 1 - 2) → Fin 4 := Fin.castLE (by decide)

private lemma bEx_surj : Function.Surjective bEx := by
  intro t
  fin_cases t
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private lemma balanced_bEx_iff (x : Fin 4 → ℝ) :
    balanced bEx x ↔ x 0 + x 2 = x 1 + x 3 := by
  simp only [balanced, Fin.forall_fin_two, Fin.sum_univ_four]
  have hb0 : bEx 0 = 0 := rfl
  have hb1 : bEx 1 = 1 := rfl
  have hb2 : bEx 2 = 0 := rfl
  have hb3 : bEx 3 = 1 := rfl
  simp only [hb0, hb1, hb2, hb3, Fin.reduceSub, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact ⟨fun h => by linarith [h.1, h.2], fun h => ⟨by linarith, by linarith⟩⟩

private lemma freeCoordinates_bEx_cEx : freeCoordinates bEx cEx := by
  refine ⟨Fin.castLE_injective (by decide), fun y => ?_⟩
  refine ⟨![y 0, y 1, y 2, y 0 + y 2 - y 1], ⟨?_, ?_⟩, ?_⟩
  · rw [balanced_bEx_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro i
    fin_cases i <;> rfl
  · intro x' ⟨hx'b, hx'c⟩
    rw [balanced_bEx_iff] at hx'b
    ext j
    fin_cases j
    · exact hx'c 0
    · exact hx'c 1
    · exact hx'c 2
    · have h0 : x' 0 = y 0 := hx'c 0
      have h1 : x' 1 = y 1 := hx'c 1
      have h2 : x' 2 = y 2 := hx'c 2
      change x' 3 = y 0 + y 2 - y 1
      linarith

private lemma mem_region_iff (y : Fin 3 → ℝ) :
    y ∈ region bEx cEx ↔
      y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      y 2 ∈ Set.Icc (0 : ℝ) 1 ∧ y 0 + y 2 - y 1 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨x, hx01, hxb, hxc⟩
    rw [balanced_bEx_iff] at hxb
    have hx_coord : ∀ j : Fin 4, x j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
      ⟨(Pi.le_def.mp hx01.1) j, (Pi.le_def.mp hx01.2) j⟩
    have h0 : x 0 = y 0 := hxc 0
    have h1 : x 1 = y 1 := hxc 1
    have h2 : x 2 = y 2 := hxc 2
    have h3 : x 3 = y 0 + y 2 - y 1 := by linarith
    refine ⟨h0 ▸ hx_coord 0, h1 ▸ hx_coord 1, h2 ▸ hx_coord 2, h3 ▸ hx_coord 3⟩
  · rintro ⟨hy0, hy1, hy2, hy3⟩
    refine ⟨![y 0, y 1, y 2, y 0 + y 2 - y 1], ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [hy0.1, hy1.1, hy2.1, hy3.1]
    · intro j
      fin_cases j <;> simp [hy0.2, hy1.2, hy2.2, hy3.2]
    · rw [balanced_bEx_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · intro i
      fin_cases i <;> rfl

private lemma lintegral_Icc_eq_ofReal_intervalIntegral (f : ℝ → ℝ)
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f x) :
    (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..1, f x) := by
  have hae : (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (f x)) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (f x)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := 0))
    by_contra h0
    apply hx
    have hiff : x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Ioc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff] at h0 ⊢
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_ne h1 (Ne.symm h0), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.le, h2⟩
    by_cases hx' : x ∈ Set.Ioc (0 : ℝ) 1
    · simp [hiff.mpr hx', hx']
    · have hx'' : x ∉ Set.Icc (0 : ℝ) 1 := fun hc => hx' (hiff.mp hc)
      simp [hx', hx'']
  rw [← lintegral_indicator measurableSet_Icc, lintegral_congr_ae hae,
    lintegral_indicator measurableSet_Ioc]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (ofReal_integral_eq_lintegral_ofReal (hf_cont.integrableOn_Ioc) ?_).symm
  exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hf_nn x hx

private lemma inner_interval_eval {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ x in (0 : ℝ)..1, (min 1 (1 + x - a) - max 0 (x - a))) = 1 / 2 + a - a ^ 2 := by
  let g : ℝ → ℝ := fun x => min 1 (1 + x - a) - max 0 (x - a)
  have hg_cont : Continuous g := by fun_prop
  have h1 : (∫ x in (0 : ℝ)..a, g x) = a - a ^ 2 / 2 := by
    have hcongr : Set.EqOn g (fun x => 1 + x - a) (Set.uIcc 0 a) := by
      intro x hx
      rw [Set.uIcc_of_le ha0] at hx
      have hxle : x - a ≤ 0 := by linarith [hx.2]
      dsimp only [g]
      rw [min_eq_right (by linarith), max_eq_left hxle]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hder : ∀ x ∈ Set.uIcc 0 a,
        HasDerivAt (fun t => (1 - a) * t + t ^ 2 / 2) (1 + x - a) x := by
      intro x _
      exact (((hasDerivAt_id' x).const_mul (1 - a)).add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 a)]
    ring
  have h2 : (∫ x in a..1, g x) = 1 / 2 - a ^ 2 / 2 := by
    have hcongr : Set.EqOn g (fun x => 1 + a - x) (Set.uIcc a 1) := by
      intro x hx
      rw [Set.uIcc_of_le ha1] at hx
      have hxge : 0 ≤ x - a := by linarith [hx.1]
      dsimp only [g]
      rw [min_eq_left (by linarith), max_eq_right hxge]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hder : ∀ x ∈ Set.uIcc a 1,
        HasDerivAt (fun t => (1 + a) * t - t ^ 2 / 2) (1 + a - x) x := by
      intro x _
      exact (((hasDerivAt_id' x).const_mul (1 + a)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    have hInt2 : IntervalIntegrable (fun x : ℝ => 1 + a - x) volume a 1 :=
      Continuous.intervalIntegrable (by fun_prop) a 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInt2]
    ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 a)
    (hg_cont.intervalIntegrable (μ := volume) a 1)
  change (∫ x in (0 : ℝ)..1, g x) = 1 / 2 + a - a ^ 2
  rw [← hadd, h1, h2]
  ring

private lemma volume_region_bEx_cEx : volume.real (region bEx cEx) = 2 / 3 := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := @MeasurableEquiv.finTwoArrow ℝ _
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := e1.trans ((MeasurableEquiv.refl ℝ).prodCongr e2)
  have he : MeasurePreserving e volume volume :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have he_symm : ∀ p : ℝ × (ℝ × ℝ), e.symm p = ![p.1, p.2.1, p.2.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  let T : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧
      p.2.2 ∈ Set.Icc 0 1 ∧ p.1 + p.2.2 - p.2.1 ∈ Set.Icc 0 1}
  have hpre : e.symm ⁻¹' region bEx cEx = T := by
    ext p
    rw [Set.mem_preimage, he_symm, mem_region_iff]
    rfl
  have hT_meas : MeasurableSet T := by
    change MeasurableSet ((fun p : ℝ × (ℝ × ℝ) => p.1) ⁻¹' Set.Icc (0 : ℝ) 1 ∩
      ((fun p : ℝ × (ℝ × ℝ) => p.2.1) ⁻¹' Set.Icc (0 : ℝ) 1 ∩
      ((fun p : ℝ × (ℝ × ℝ) => p.2.2) ⁻¹' Set.Icc (0 : ℝ) 1 ∩
        (fun p : ℝ × (ℝ × ℝ) => p.1 + p.2.2 - p.2.1) ⁻¹' Set.Icc (0 : ℝ) 1)))
    exact (measurableSet_Icc.preimage (by fun_prop)).inter
      ((measurableSet_Icc.preimage (by fun_prop)).inter
      ((measurableSet_Icc.preimage (by fun_prop)).inter
      (measurableSet_Icc.preimage (by fun_prop))))
  have hvol_eq : volume (region bEx cEx) = volume T := by
    rw [← hpre, he.symm.measure_preimage_equiv]
  have hprod1 : volume T = ∫⁻ a : ℝ, volume (Prod.mk a ⁻¹' T) :=
    Measure.prod_apply hT_meas
  have hslice_a : ∀ a : ℝ,
      volume (Prod.mk a ⁻¹' T) =
        (Set.Icc (0 : ℝ) 1).indicator (fun a => ENNReal.ofReal (1 / 2 + a - a ^ 2)) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ha]
      have hTa_meas : MeasurableSet (Prod.mk a ⁻¹' T) :=
        hT_meas.preimage (measurable_const.prodMk measurable_id)
      have hprod2 : volume (Prod.mk a ⁻¹' T) =
          ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' (Prod.mk a ⁻¹' T)) :=
        Measure.prod_apply hTa_meas
      rw [hprod2]
      have hslice_b : ∀ x : ℝ,
          volume (Prod.mk x ⁻¹' (Prod.mk a ⁻¹' T)) =
            (Set.Icc (0 : ℝ) 1).indicator
              (fun x => ENNReal.ofReal (min 1 (1 + x - a) - max 0 (x - a))) x := by
        intro x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
          have hset : Prod.mk x ⁻¹' (Prod.mk a ⁻¹' T) =
              Set.Icc (max 0 (x - a)) (min 1 (1 + x - a)) := by
            ext c'
            simp only [Set.mem_preimage, Set.mem_Icc, T, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨_, _, hc01, hsum⟩
              exact ⟨max_le hc01.1 (by linarith [hsum.2]),
                le_min hc01.2 (by linarith [hsum.1])⟩
            · rintro ⟨hlo, hhi⟩
              refine ⟨ha, hx, ⟨(le_max_left 0 _).trans hlo, hhi.trans (min_le_left 1 _)⟩,
                ⟨?_, ?_⟩⟩
              · have h1 := (le_max_right 0 (x - a)).trans hlo
                linarith
              · have h2 := hhi.trans (min_le_right 1 (1 + x - a))
                linarith
          rw [hset, Real.volume_Icc]
        · rw [Set.indicator_of_notMem hx]
          have hset : Prod.mk x ⁻¹' (Prod.mk a ⁻¹' T) = ∅ := by
            ext c'
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, T, Set.mem_ofPred_eq]
            intro h
            exact hx h.2.1
          rw [hset, measure_empty]
      simp_rw [hslice_b]
      rw [lintegral_indicator measurableSet_Icc]
      have hcont : Continuous (fun x => min 1 (1 + x - a) - max 0 (x - a)) := by fun_prop
      have hnn : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ min 1 (1 + x - a) - max 0 (x - a) := by
        intro x hx
        rw [sub_nonneg]
        exact le_min (max_le zero_le_one (by linarith [ha.1, hx.2]))
          (max_le (by linarith [ha.2, hx.1.le]) (by linarith))
      rw [lintegral_Icc_eq_ofReal_intervalIntegral _ hcont hnn,
        inner_interval_eval ha.1 ha.2]
    · rw [Set.indicator_of_notMem ha]
      have hset : Prod.mk a ⁻¹' T = ∅ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, T, Set.mem_ofPred_eq]
        intro h
        exact ha h.1
      rw [hset, measure_empty]
  simp_rw [hslice_a] at hprod1
  simp only [Measure.real]
  rw [hvol_eq, hprod1, lintegral_indicator measurableSet_Icc]
  have houter_eval : (∫ a in (0 : ℝ)..1, (1 / 2 + a - a ^ 2)) = 2 / 3 := by
    have hder : ∀ a ∈ Set.uIcc 0 1,
        HasDerivAt (fun t : ℝ => t / 2 + t ^ 2 / 2 - t ^ 3 / 3) (1 / 2 + a - a ^ 2) a := by
      intro a _
      exact ((((hasDerivAt_id' a).div_const 2).add ((hasDerivAt_pow 2 a).div_const 2)).sub
        ((hasDerivAt_pow 3 a).div_const 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  have houter_cont : Continuous (fun a : ℝ => 1 / 2 + a - a ^ 2) := by fun_prop
  have houter_nn : ∀ a ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ 1 / 2 + a - a ^ 2 := by
    intro a ha
    nlinarith [ha.1.le, ha.2]
  rw [lintegral_Icc_eq_ofReal_intervalIntegral _ houter_cont houter_nn, houter_eval,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]

private lemma main_disproof :
    ¬ (∀ (n k : ℕ) [NeZero n] [NeZero k] (b : Fin n → Fin k),
        Function.Surjective b → ∀ c : Fin (n + 1 - k) → Fin n, freeCoordinates b c →
          (6 * ((k : ℝ) - 1) / (Real.pi * n)) ^ (((k : ℝ) - 1) / 2) ≤
            volume.real (region b c)) := by
  intro hmain
  have h := hmain 4 2 bEx bEx_surj cEx freeCoordinates_bEx_cEx
  rw [volume_region_bEx_cEx] at h
  have hexp : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have hbase : (6 * (((2 : ℕ) : ℝ) - 1) / (Real.pi * ((4 : ℕ) : ℝ))) =
      6 / (4 * Real.pi) := by ring
  rw [hexp, hbase, ← Real.sqrt_eq_rpow] at h
  have hsq : (Real.sqrt (6 / (4 * Real.pi))) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at hsq
  norm_num at hsq
  linarith

end OMA.S_mo_59634.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) :=
  OMA.S_mo_59634.Proof.main_disproof
