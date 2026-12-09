import OMAStatements.S_arxiv_2103_00102
import Mathlib

namespace OMA.P_arxiv_2103_00102

open Filter
open scoped Topology

theorem solution_main : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hU hpos hone hlim hcont
  have hbound : ∀ n, ∀ y ∈ V n,
      |Real.log (α y)| ≤ OMA.S_arxiv_2103_00102.logBound α (V n) := by
    intro n y hy
    unfold OMA.S_arxiv_2103_00102.logBound
    apply le_csSup
    · rw [bddAbove_insert]
      apply IsCompact.bddAbove_image (hV n).1.isClosed.isCompact
      exact ((hcont n).log (fun z _ => (hpos z).ne')).abs
    · exact Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩
  have hFV : ∀ n, ∀ y ∈ V n, y ∉ F := by
    intro n y hy hyF
    have h : y ∈ (⋃ n, V n) := Set.mem_iUnion.2 ⟨n, hy⟩
    rw [hU] at h
    exact h hyF
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · have hlog : Tendsto (fun y => Real.log (α y)) (𝓝 x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev := (Metric.tendsto_nhds.1 hlim) ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      have hclosed : IsClosed (⋃ n ∈ Finset.range N, V n) :=
        isClosed_biUnion_finset (fun n _ => (hV n).1.isClosed)
      have hxW : x ∈ (⋃ n ∈ Finset.range N, V n)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro n _ hxn
        exact hFV n x hxn hx
      filter_upwards [hclosed.isOpen_compl.mem_nhds hxW] with y hy
      rw [Real.dist_eq, sub_zero]
      by_cases hyF : y ∈ F
      · rw [hone y hyF, Real.log_one, abs_zero]
        exact hε
      · have hyU : y ∈ ⋃ n, V n := by
          rw [hU]
          exact hyF
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hyU
        have hnN : N ≤ n := by
          by_contra h
          apply hy
          exact Set.mem_biUnion (Finset.mem_range.2 (by omega)) hn
        have h1 := hN n hnN
        rw [Real.dist_eq, sub_zero] at h1
        exact lt_of_le_of_lt (hbound n y hn) (lt_of_le_of_lt (le_abs_self _) h1)
    have hexp : Tendsto (fun y => Real.exp (Real.log (α y))) (𝓝 x) (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hlog
    rw [Real.exp_zero] at hexp
    have heq : (fun y => Real.exp (Real.log (α y))) = α := by
      funext y
      exact Real.exp_log (hpos y)
    rw [heq] at hexp
    rw [ContinuousAt, hone x hx]
    exact hexp
  · have hxU : x ∈ ⋃ n, V n := by
      rw [hU]
      exact hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxU
    exact (hcont n).continuousAt ((hV n).1.isOpen.mem_nhds hn)

end OMA.P_arxiv_2103_00102

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main :=
  OMA.P_arxiv_2103_00102.solution_main
