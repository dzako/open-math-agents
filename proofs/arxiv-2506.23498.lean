import OMAStatements.S_arxiv_2506_23498
import Mathlib

namespace OMA.P_arxiv_2506_23498

theorem solution_main : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hpos hsum ε hε
  have hT := hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hT
  obtain ⟨N, hN⟩ := hT (ε / 4) (by positivity)
  have hNN := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hNN
  apply (Set.finite_le_nat ⌈2 * (N : ℝ) / ε⌉₊).subset
  rintro m ⟨hm, hle⟩
  show m ≤ ⌈2 * (N : ℝ) / ε⌉₊
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set S : Set ℕ := {j | 1 / (2 * (m : ℝ)) < b j} with hS
  by_cases hfin : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hfin] at hle
    set F := hfin.toFinset with hF
    set G := F.filter (fun j => N ≤ j) with hG
    have hsub : F ⊆ Finset.range N ∪ G := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_range, hG, Finset.mem_filter]
      by_cases hjN : j < N
      · exact Or.inl hjN
      · exact Or.inr ⟨hj, by omega⟩
    have hcard : (F.card : ℝ) ≤ N + G.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_range] at h1
      exact_mod_cast h1
    have hGmem : ∀ j ∈ G, 1 / (2 * (m : ℝ)) ≤ b j := by
      intro j hj
      rw [hG, Finset.mem_filter, hF, Set.Finite.mem_toFinset] at hj
      exact le_of_lt hj.1
    have hGsum : (G.card : ℝ) * (1 / (2 * (m : ℝ))) ≤ ∑ j ∈ G, b j := by
      have := Finset.card_nsmul_le_sum G b (1 / (2 * (m : ℝ))) hGmem
      simpa [nsmul_eq_mul] using this
    have hdisj : Disjoint G (Finset.range N) := by
      rw [Finset.disjoint_left]
      intro j hj hj2
      rw [hG, Finset.mem_filter] at hj
      rw [Finset.mem_range] at hj2
      omega
    have htot : ∑ j ∈ G, b j + ∑ j ∈ Finset.range N, b j ≤ ∑' j, b j := by
      rw [← Finset.sum_union hdisj]
      exact hsum.sum_le_tsum _ (fun j _ => le_of_lt (hpos j))
    have hGlt : (G.card : ℝ) * (1 / (2 * (m : ℝ))) < ε / 4 := by linarith
    have hGcard : (G.card : ℝ) < (m : ℝ) * ε / 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)] at hGlt
      nlinarith
    have hfinal : (m : ℝ) < 2 * (N : ℝ) / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith
    have := Nat.le_ceil (2 * (N : ℝ) / ε)
    have h2 : (m : ℝ) < (⌈2 * (N : ℝ) / ε⌉₊ : ℝ) := lt_of_lt_of_le hfinal this
    exact_mod_cast h2.le
  · rw [Set.Infinite.ncard hfin] at hle
    simp only [Nat.cast_zero] at hle
    nlinarith

end OMA.P_arxiv_2506_23498

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main :=
  OMA.P_arxiv_2506_23498.solution_main
