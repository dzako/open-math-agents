import OMAStatements.S_mo_112703
import Mathlib


theorem Y112703_inter {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {m : ℕ} (X : Fin m → Ω → ℝ) (t p : ℝ)
    (hX : ∀ j, Measurable (X j)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hp : ∀ j, μ.real (X j ⁻¹' Set.Ioi t) = p) :
    μ.real (⋂ j, X j ⁻¹' Set.Iic t) = (1 - p) ^ m := by
  have h := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Set.Iic t)
    (fun i _ => measurableSet_Iic)
  simp only [Finset.mem_univ, Set.iInter_true] at h
  rw [MeasureTheory.measureReal_def, h, ENNReal.toReal_prod]
  have hc : ∀ j, (μ (X j ⁻¹' Set.Iic t)).toReal = 1 - p := by
    intro j
    rw [← MeasureTheory.measureReal_def, ← Set.compl_Ioi, Set.preimage_compl,
      MeasureTheory.measureReal_compl ((hX j) measurableSet_Ioi), MeasureTheory.probReal_univ, hp j]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  intro N T w δ hN hT hw hw1 hδ hδ1 C t m
  have hC : C = (N : ℝ) * Real.log (1 / δ) + 1 := rfl
  have ht : t = Real.log (C / δ) / (T / w - T) := rfl
  have hm : m = ⌈(N : ℝ) * Real.log (1 / δ) * Real.exp (T * t)⌉₊ := rfl
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hC1 : 1 ≤ C := by rw [hC]; nlinarith
  have hD : 0 < T / w - T := by
    have : T < T / w := by rw [lt_div_iff₀ hw]; nlinarith
    linarith
  have hCd : 1 < C / δ := by rw [lt_div_iff₀ hδ]; linarith
  have hlog : 0 < Real.log (C / δ) := Real.log_pos hCd
  have ht0 : 0 < t := by rw [ht]; exact div_pos hlog hD
  have hDt : (T / w - T) * t = Real.log (C / δ) := by
    have hw' : (1 : ℝ) - w ≠ 0 := by linarith
    rw [ht]; field_simp
  have hexpD : Real.exp (-((T / w - T) * t)) = δ / C := by
    rw [hDt, Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
  refine ⟨ht0.le, ?_⟩
  intro rates hr Ω _ μ _ X hXm hind htail
  have htail0 : 0 ≤ OMA.S_mo_112703.mixtureTail N rates t := by
    unfold OMA.S_mo_112703.mixtureTail; positivity
  constructor
  · intro hne
    have hge : ∀ j, T / w ≤ rates j := fun j => (hr j).resolve_left (hne j)
    have hle : OMA.S_mo_112703.mixtureTail N rates t ≤ Real.exp (-(T / w) * t) := by
      unfold OMA.S_mo_112703.mixtureTail
      rw [div_le_iff₀ hNr]
      have : ∑ j, Real.exp (-(rates j) * t) ≤ ∑ _j : Fin N, Real.exp (-(T / w) * t) := by
        apply Finset.sum_le_sum
        intro j _
        apply Real.exp_le_exp.2
        nlinarith [hge j]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hU := MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) (fun j => X j ⁻¹' Set.Ioi t)
    simp only [htail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hU
    have hmle : (m : ℝ) ≤ (N : ℝ) * Real.log (1 / δ) * Real.exp (T * t) + 1 := by
      rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have he1 : Real.exp (-(T / w) * t) ≤ δ / C := by
      rw [← hexpD]; apply Real.exp_le_exp.2; nlinarith
    have he2 : Real.exp (T * t) * Real.exp (-(T / w) * t) = δ / C := by
      rw [← Real.exp_add, ← hexpD]; congr 1; ring
    have hδC : δ / C * C = δ := by field_simp
    calc μ.real (⋃ j, X j ⁻¹' Set.Ioi t) ≤ m * OMA.S_mo_112703.mixtureTail N rates t := hU
      _ ≤ ((N : ℝ) * Real.log (1 / δ) * Real.exp (T * t) + 1) * Real.exp (-(T / w) * t) :=
          mul_le_mul hmle hle htail0 (by positivity)
      _ = (N : ℝ) * Real.log (1 / δ) * (Real.exp (T * t) * Real.exp (-(T / w) * t)) +
          Real.exp (-(T / w) * t) := by ring
      _ ≤ (N : ℝ) * Real.log (1 / δ) * (δ / C) + δ / C := by rw [he2]; linarith
      _ = δ := by
          have hC0 : C ≠ 0 := by linarith
          field_simp; rw [hC]
  · rintro ⟨j0, hj0⟩
    rw [Y112703_inter μ X t _ hXm hind htail]
    set p := OMA.S_mo_112703.mixtureTail N rates t
    have hp1 : p ≤ 1 := by
      rw [← htail ⟨0, by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exfalso
          have : (0 : ℝ) < (N : ℝ) * Real.log (1 / δ) * Real.exp (T * t) := by positivity
          rw [hm, Nat.ceil_eq_zero] at h0
          linarith
        · exact h0⟩]
      exact MeasureTheory.measureReal_le_one
    have hpge : Real.exp (-T * t) / N ≤ p := by
      simp only [p]
      unfold OMA.S_mo_112703.mixtureTail
      apply div_le_div_of_nonneg_right _ hNr.le
      have := Finset.single_le_sum (f := fun j => Real.exp (-(rates j) * t))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
      simp only [hj0] at this
      exact this
    have hmge : (N : ℝ) * Real.log (1 / δ) * Real.exp (T * t) ≤ m := by
      rw [hm]; exact Nat.le_ceil _
    have hpm : Real.log (1 / δ) ≤ m * p := by
      have h1 : Real.log (1 / δ) = ((N : ℝ) * Real.log (1 / δ) * Real.exp (T * t)) *
          (Real.exp (-T * t) / N) := by
        have : Real.exp (T * t) * Real.exp (-T * t) = 1 := by
          rw [← Real.exp_add]; simp
        rw [show ((N : ℝ) * Real.log (1 / δ) * Real.exp (T * t)) * (Real.exp (-T * t) / N) =
          Real.log (1 / δ) * (Real.exp (T * t) * Real.exp (-T * t)) * ((N : ℝ) / N) by ring,
          this, div_self hNr.ne']
        ring
      rw [h1]
      exact mul_le_mul hmge hpge (by positivity) (by positivity)
    calc (1 - p) ^ m ≤ Real.exp (-p) ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-(m * p)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.2 (by linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
