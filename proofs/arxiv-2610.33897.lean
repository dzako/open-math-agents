import OMAStatements.S_arxiv_2610_33897
import Mathlib

namespace OMA.P_arxiv_2610_33897

open Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_arxiv_2610_33897

theorem solution_main : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν h
  set opt := optimum position with hopt
  let e : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 1)⁻¹
  have epos : ∀ n, 0 < e n := fun n => ENNReal.inv_pos.2 (by simp)
  obtain ⟨δ, δpos, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (one_ne_zero) ℕ
  have hK : ∀ n, ∃ K : ℕ, (⨆ m, (ν m : Measure Ray)
      {ξ | ∃ k ≥ K, occupation position k ξ < opt - e n}) < δ n := by
    intro n
    exact ((h (e n) (epos n)).eventually (gt_mem_nhds (δpos n))).exists
  choose K hKlt using hK
  let B : ℕ → Set Ray := fun n => {ξ | ∃ k ≥ K n, occupation position k ξ < opt - e n}
  have hB : ∀ n, (ν 0 : Measure Ray) (B n) ≤ δ n := fun n =>
    le_trans (le_iSup (fun m => (ν m : Measure Ray) (B n)) 0) (hKlt n).le
  have hU : (ν 0 : Measure Ray) (⋃ n, B n) < 1 :=
    lt_of_le_of_lt ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hB)) hδ
  have hne : (⋃ n, B n) ≠ Set.univ := by
    intro heq
    rw [heq, measure_univ] at hU
    exact lt_irrefl _ hU
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ ∉ ⋃ n, B n := by
    by_contra hc
    exact hne (Set.eq_univ_of_forall (fun x => by
      by_contra hx
      exact hc ⟨x, hx⟩))
  refine ⟨ξ, le_antisymm ?_ ?_⟩
  · exact le_iSup (fun ξ => liminf (fun k => occupation position k ξ) atTop) ξ
  · have hL : ∀ n, opt - e n ≤ liminf (fun k => occupation position k ξ) atTop := by
      intro n
      apply Filter.le_liminf_of_le (by isBoundedDefault)
      rw [Filter.eventually_atTop]
      refine ⟨K n, fun k hk => ?_⟩
      by_contra hc
      have hc := not_le.mp hc
      exact hξ (Set.mem_iUnion.2 ⟨n, k, hk, hc⟩)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
    have h1 : e n ≤ (ε : ℝ≥0∞) := by
      have : e n = ((1 / ((n : ℝ) + 1) : ℝ) |> ENNReal.ofReal) := by
        simp only [e]
        rw [ENNReal.ofReal_div_of_pos (by positivity)]
        simp
        norm_cast
      rw [this, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hn.le
    calc opt ≤ liminf (fun k => occupation position k ξ) atTop + e n :=
          tsub_le_iff_right.1 (hL n)
      _ ≤ _ := add_le_add_right h1 _

end OMA.P_arxiv_2610_33897

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main :=
  OMA.P_arxiv_2610_33897.solution_main
