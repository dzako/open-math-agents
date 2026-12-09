import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

theorem OMA.solution :
    OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / Real.log 2, fun n f => ?_⟩
  have hterm_zero : ∀ S : Finset (Fin n), S.card = 0 ∨ S.card = n →
      fourier f S ^ 2 *
        Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
    intro S hS
    have hfilt : Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hS with h0 | hn
      · rw [h0, Finset.card_eq_zero]
        have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
        rw [hS0]
      · rw [hn]
        have hSn : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hn)
        rw [hSn]
        exact ⟨fun hT => Finset.eq_univ_of_card T (by simpa using hT), fun hT => by simp [hT]⟩
    rw [hfilt, Finset.sum_singleton]
    by_cases h0 : fourier f S ^ 2 = 0
    · simp [h0]
    · rw [div_self h0, Real.logb_one, mul_zero]
  have hsum_eq :
      ∑ S : Finset (Fin n), fourier f S ^ 2 *
        Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          fourier f T ^ 2) / fourier f S ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        fourier f S ^ 2 *
          Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            fourier f T ^ 2) / fourier f S ^ 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rfl
    · have hcard_le : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      have hor : S.card = 0 ∨ S.card = n := by omega
      exact hterm_zero S hor
  rw [hsum_eq]
  by_cases hn2 : 2 ≤ n
  · have hpull :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
          fourier f S ^ 2 *
            Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
              fourier f T ^ 2) / fourier f S ^ 2) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
          fourier f S ^ 2 *
            Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
              fourier f T ^ 2) / fourier f S ^ 2)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Real.logb, mul_div_assoc]
    rw [hpull, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hK n hn2 f) hlog2_pos.le
  · have hemp : Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    have hinf_nn : 0 ≤ totalInfluence f := by
      unfold totalInfluence
      exact Finset.sum_nonneg fun S _ => by positivity
    positivity
