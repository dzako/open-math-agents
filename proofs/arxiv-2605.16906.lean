import OMAStatements.S_arxiv_2605_16906
import Mathlib

open MeasureTheory in
open scoped BigOperators ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbdd x y hxy s hs
  set Δ := sSup (OMA.S_arxiv_2605_16906.neighborDistances adj f) with hΔdef
  have h0 : 0 ≤ Δ := le_csSup hbdd (Set.mem_insert _ _)
  have hxyΔ : OMA.S_arxiv_2605_16906.l1Dist (f x) (f y) ≤ Δ :=
    le_csSup hbdd (Set.mem_insert_of_mem _ ⟨x, y, hxy, rfl⟩)
  unfold OMA.S_arxiv_2605_16906.laplaceRelease
  by_cases hb : Δ / ε = 0
  · rw [if_pos hb, if_pos hb]
    have hΔ : Δ = 0 := by
      rcases div_eq_zero_iff.1 hb with h | h
      · exact h
      · exact absurd h hε.ne'
    have hfe : f x = f y := by
      have hle : OMA.S_arxiv_2605_16906.l1Dist (f x) (f y) ≤ 0 := hΔ ▸ hxyΔ
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ |f x i - f y i| := fun i _ => abs_nonneg _
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        (le_antisymm hle (Finset.sum_nonneg hnn))
      funext i
      have := hz i (Finset.mem_univ _)
      rwa [abs_eq_zero, sub_eq_zero] at this
    rw [hfe]
    exact le_mul_of_one_le_left (zero_le') (ENNReal.one_le_ofReal.2 (Real.one_le_exp hε.le))
  · rw [if_neg hb, if_neg hb]
    have hbpos : 0 < Δ / ε := lt_of_le_of_ne (div_nonneg h0 hε.le) (Ne.symm hb)
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    unfold OMA.S_arxiv_2605_16906.laplaceDensity
    simp only []
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    apply ENNReal.ofReal_le_ofReal
    have htri : OMA.S_arxiv_2605_16906.l1Dist z (f y) ≤
        OMA.S_arxiv_2605_16906.l1Dist z (f x) + OMA.S_arxiv_2605_16906.l1Dist (f x) (f y) := by
      unfold OMA.S_arxiv_2605_16906.l1Dist
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact abs_sub_le _ _ _
    have hA : 0 ≤ (2 * (Δ / ε))⁻¹ ^ d := by positivity
    have key : Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f x) / (Δ / ε)) ≤
        Real.exp ε * Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : ε * (Δ / ε) = Δ := by field_simp
      have h1 : (-OMA.S_arxiv_2605_16906.l1Dist z (f x)) / (Δ / ε) ≤
          (ε * (Δ / ε) - OMA.S_arxiv_2605_16906.l1Dist z (f y)) / (Δ / ε) := by
        apply div_le_div_of_nonneg_right _ hbpos.le
        linarith
      have h2 : (ε * (Δ / ε) - OMA.S_arxiv_2605_16906.l1Dist z (f y)) / (Δ / ε) =
          ε + -OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε) := by
        rw [sub_eq_add_neg, add_div, mul_div_assoc, div_self hbpos.ne', mul_one]
      rw [h2] at h1
      exact h1
    calc (2 * (Δ / ε))⁻¹ ^ d * Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f x) / (Δ / ε))
        ≤ (2 * (Δ / ε))⁻¹ ^ d *
          (Real.exp ε * Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε))) :=
          mul_le_mul_of_nonneg_left key hA
      _ = Real.exp ε * ((2 * (Δ / ε))⁻¹ ^ d *
          Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε))) := by ring
