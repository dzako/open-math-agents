import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2

-- Step Erdos1029.erdos_1029.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H1.R1.H2.R2
-- Markov: swap the sums to get Σ w(ω)|B ω|; the weight of {|B ω| > m} is then below the total, so p = that weight / total.

open SimpleGraph Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2.H1 := by
  intro N k m M w B hw hW hcard hT
  set W := ∑ ω, w ω with hWdef
  set Xs := ∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω with hXdef
  have hswap : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) = ∑ ω, w ω * ((B ω).card : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have : ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun S => S ∈ B ω) = B ω := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨hcard ω S h, h⟩
    rw [this]
  have hmarkov : ((m + 1 : ℕ) : ℝ) * Xs ≤ ∑ ω, w ω * ((B ω).card : ℝ) := by
    rw [hXdef, Finset.mul_sum]
    calc ∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), ((m + 1 : ℕ) : ℝ) * w ω
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω * ((B ω).card : ℝ) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have h1 : m < (B ω).card := (Finset.mem_filter.mp hω).2
          have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((B ω).card : ℝ) := by exact_mod_cast h1
          nlinarith [hw ω]
      _ ≤ ∑ ω, w ω * ((B ω).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => mul_nonneg (hw ω) (Nat.cast_nonneg _))
  have hXW : Xs < W := by
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have : ((m + 1 : ℕ) : ℝ) * Xs < ((m + 1 : ℕ) : ℝ) * W := by
      rw [hswap] at hT; linarith
    exact lt_of_mul_lt_mul_left this hpos.le
  have hX0 : 0 ≤ Xs := Finset.sum_nonneg fun ω _ => hw ω
  refine ⟨Xs / W, div_nonneg hX0 hW.le, (div_lt_one hW).mpr hXW, ?_⟩
  rw [div_mul_cancel₀ _ hW.ne']
