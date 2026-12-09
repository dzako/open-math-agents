import OMAStatements.S_mo_270707
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma sum_fin_val_eq (D : ℕ) :
    ∑ k : Fin D, (k.val : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
  have h : ∑ k : Fin D, k.val = ∑ k ∈ Finset.range D, k := by
    rw [Finset.sum_range]
  have h2 : 2 * ∑ k ∈ Finset.range D, k = D * (D - 1) := by
    simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two D
  have hr : (2 : ℝ) * ∑ k : Fin D, (k.val : ℝ) = ((2 * ∑ k ∈ Finset.range D, k : ℕ) : ℝ) := by
    norm_cast
    rw [h]
  rw [h2] at hr
  rcases D with _ | d
  · simp
  · push_cast at hr ⊢
    linarith

private lemma uniformOn_fin_integral {D : ℕ} (hD : 0 < D) (f : Fin D → ℝ) :
    ∫ k : Fin D, f k ∂(uniformOn Set.univ) = (D : ℝ)⁻¹ * ∑ k : Fin D, f k := by
  haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [integral_fintype Integrable.of_finite]
  have hm : ∀ k : Fin D, (uniformOn (Set.univ : Set (Fin D))).real {k} = (D : ℝ)⁻¹ := by
    intro k
    rw [Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    simp [ENNReal.toReal_div]
  simp_rw [smul_eq_mul, hm, ← Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ n D hn hD X ε hε hX hInd
    by_cases h_eps : (n : ℝ) / 4 ≤ ε
    · have hP1 : P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤ 1 :=
        prob_le_one
      have h1_le : (1 : ℝ) ≤ 16 * (ε + (D : ℝ) ^ 2) / n := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hn_pos]
        nlinarith [sq_nonneg (D : ℝ)]
      exact hP1.trans (by simpa using ENNReal.ofReal_le_ofReal h1_le)
    · push_neg at h_eps
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      let μ : ℝ := ((D : ℝ) - 1) / 2
      let Y : Fin n → Ω → ℝ := fun i ω => ((X i ω).val : ℝ)
      let Z : Fin n → Ω → ℝ := fun i ω => Y i ω - μ
      have hZm : ∀ i, AEMeasurable (Z i) P := fun i =>
        ((measurable_of_finite (fun k : Fin D => (k.val : ℝ) - μ)).comp_aemeasurable
          (hX i).aemeasurable)
      have hZ_bound : ∀ i ω, |Z i ω| ≤ (D : ℝ) := by
        intro i ω
        have hk0 : (0 : ℝ) ≤ (X i ω).val := Nat.cast_nonneg _
        have hkD : ((X i ω).val : ℝ) ≤ (D : ℝ) - 1 := by
          have : (X i ω).val + 1 ≤ D := (X i ω).isLt
          have : ((X i ω).val : ℝ) + 1 ≤ D := by exact_mod_cast this
          linarith
        have hμ0 : 0 ≤ μ := by
          have : (1 : ℝ) ≤ D := by exact_mod_cast hD
          dsimp [μ]; linarith
        have hμD : μ ≤ (D : ℝ) - 1 := by
          have : (1 : ℝ) ≤ D := by exact_mod_cast hD
          dsimp [μ]; linarith
        rw [abs_le]
        constructor <;> linarith
      have hZ_int : ∀ i, Integrable (Z i) P := fun i =>
        Integrable.of_mem_Icc (-(D : ℝ)) (D : ℝ) (hZm i)
          (ae_of_all P fun ω => abs_le.mp (hZ_bound i ω))
      have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := by
        intro i
        have hY_int : Integrable (Y i) P :=
          Integrable.of_mem_Icc 0 (D : ℝ)
            ((measurable_of_finite (fun k : Fin D => (k.val : ℝ))).comp_aemeasurable
              (hX i).aemeasurable)
            (ae_of_all P fun ω => ⟨Nat.cast_nonneg _,
              (Nat.cast_le.mpr (X i ω).isLt.le)⟩)
        have h1 : ∫ ω, Z i ω ∂P = (∫ ω, Y i ω ∂P) - μ := by
          simpa [Z] using integral_sub hY_int (integrable_const μ)
        have h2 : ∫ ω, Y i ω ∂P = ∫ k : Fin D, (k.val : ℝ) ∂(uniformOn Set.univ) := by
          rw [← (hX i).map_eq]
          exact (integral_map (hX i).aemeasurable
            (measurable_of_finite (fun k : Fin D => (k.val : ℝ))).aestronglyMeasurable).symm
        rw [h1, h2, uniformOn_fin_integral hD, sum_fin_val_eq]
        have hD0 : (D : ℝ) ≠ 0 := hD_pos.ne'
        dsimp [μ]
        field_simp [hD0]
        ring
      have hZZ_int : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) P := fun i j =>
        Integrable.of_mem_Icc (-((D : ℝ) ^ 2)) ((D : ℝ) ^ 2)
          ((hZm i).mul (hZm j))
          (ae_of_all P fun ω => by
            rw [Set.mem_Icc, ← abs_le]
            calc |Z i ω * Z j ω| = |Z i ω| * |Z j ω| := abs_mul _ _
              _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul (hZ_bound i ω) (hZ_bound j ω)
                  (abs_nonneg _) hD_pos.le
              _ = (D : ℝ) ^ 2 := (sq _).symm)
      have hZZ_cov : ∀ i j, i ≠ j → ∫ ω, Z i ω * Z j ω ∂P = 0 := by
        intro i j hij
        have hind : IndepFun (Z i) (Z j) P :=
          (hInd i j hij).comp (measurable_of_finite (fun k : Fin D => (k.val : ℝ) - μ))
            (measurable_of_finite (fun k : Fin D => (k.val : ℝ) - μ))
        rw [hind.integral_fun_mul_eq_mul_integral (hZ_int i).aestronglyMeasurable
            (hZ_int j).aestronglyMeasurable, hZ_mean i, hZ_mean j, mul_zero]
      let S : Ω → ℝ := fun ω => ∑ i, Z i ω
      have hS_sq_eq : (fun ω => (S ω) ^ 2) = fun ω => ∑ i, ∑ j, Z i ω * Z j ω := by
        ext ω
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      have hS_sq_int : Integrable (fun ω => (S ω) ^ 2) P := by
        rw [hS_sq_eq]
        exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hZZ_int i j
      have hS_sq_bound : ∫ ω, (S ω) ^ 2 ∂P ≤ (n : ℝ) * (D : ℝ) ^ 2 := by
        rw [hS_sq_eq, integral_finset_sum _ fun i _ =>
          integrable_finset_sum _ fun j _ => hZZ_int i j]
        calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, Z i ω * Z j ω ∂P
            = ∑ i : Fin n, ∑ j : Fin n, ∫ ω, Z i ω * Z j ω ∂P := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact integral_finset_sum _ fun j _ => hZZ_int i j
          _ = ∑ i : Fin n, ∫ ω, Z i ω * Z i ω ∂P := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · intro j _ hji; exact hZZ_cov i j hji.symm
                · intro hi; simp at hi
          _ ≤ ∑ _i : Fin n, (D : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                calc ∫ ω, Z i ω * Z i ω ∂P ≤ ∫ _ω, (D : ℝ) ^ 2 ∂P := by
                      refine integral_mono (hZZ_int i i) (integrable_const _) fun ω => ?_
                      have h1 := mul_self_le_mul_self (abs_nonneg (Z i ω)) (hZ_bound i ω)
                      simpa [abs_mul_abs_self, sq] using h1
                  _ = (D : ℝ) ^ 2 := by simp
          _ = (n : ℝ) * (D : ℝ) ^ 2 := by simp
      let E : Set Ω := {ω | |(∑ i, Y i ω) - (n : ℝ) * D / 2| ≤ ε}
      let F : Set Ω := {ω | (n : ℝ) ^ 2 / 16 ≤ (S ω) ^ 2}
      have hEF : E ⊆ F := by
        intro ω hω
        dsimp [E] at hω
        rw [abs_le] at hω
        have hS_eq : S ω = (∑ i, Y i ω) - (n : ℝ) * D / 2 + (n : ℝ) / 2 := by
          dsimp [S, Z, μ]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
        have hS_ge : (n : ℝ) / 4 ≤ S ω := by linarith [hω.1]
        have hS_sq : ((n : ℝ) / 4) ^ 2 ≤ (S ω) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hS_ge 2
        dsimp [F]
        linarith
      have hMarkov : ((n : ℝ) ^ 2 / 16) * (P F).toReal ≤ ∫ ω, (S ω) ^ 2 ∂P := by
        simpa [F, Measure.real] using mul_meas_ge_le_integral_of_nonneg
          (ae_of_all P fun ω => sq_nonneg (S ω)) hS_sq_int ((n : ℝ) ^ 2 / 16)
      have hPF_real : (P F).toReal ≤ 16 * (D : ℝ) ^ 2 / n := by
        have h1 : ((n : ℝ) ^ 2 / 16) * (P F).toReal ≤ (n : ℝ) * (D : ℝ) ^ 2 :=
          hMarkov.trans hS_sq_bound
        rw [le_div_iff₀ hn_pos]
        exact le_of_mul_le_mul_left
          (by linarith : (n : ℝ) * ((P F).toReal * (n : ℝ)) ≤ (n : ℝ) * (16 * (D : ℝ) ^ 2))
          hn_pos
      have hPE_le : (P E).toReal ≤ 16 * (ε + (D : ℝ) ^ 2) / n := by
        have hPE_le_PF : (P E).toReal ≤ (P F).toReal :=
          ENNReal.toReal_mono (measure_ne_top P F) (measure_mono hEF)
        have h_rhs : 16 * (D : ℝ) ^ 2 / n ≤ 16 * (ε + (D : ℝ) ^ 2) / n := by
          gcongr
          linarith
        exact hPE_le_PF.trans (hPF_real.trans h_rhs)
      calc P E = ENNReal.ofReal (P E).toReal := (ENNReal.ofReal_toReal (measure_ne_top P E)).symm
        _ ≤ ENNReal.ofReal (16 * (ε + (D : ℝ) ^ 2) / n) := ENNReal.ofReal_le_ofReal hPE_le
  · intro n hn
    dsimp only
    refine ⟨fun _ ω => ω, fun _ => ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
    have hset : {ω : Fin 2 | (∑ _i : Fin n, (ω.val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
      ext ω
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      constructor
      · intro h
        have hval : (ω.val : ℝ) = 1 := by
          have : (n : ℝ) * (ω.val : ℝ) = (n : ℝ) * 1 := by linarith
          exact mul_left_cancel₀ hn0 this
        fin_cases ω
        · norm_num at hval
        · rfl
      · intro h
        subst h
        norm_num
    rw [hset, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    norm_num
