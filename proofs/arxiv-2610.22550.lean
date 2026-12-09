import OMAStatements.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hmean :
      OMA.S_arxiv_2610_22550.mean w
          (fun i => OMA.S_arxiv_2610_22550.mean w x + t * (x i - OMA.S_arxiv_2610_22550.mean w x)) =
        OMA.S_arxiv_2610_22550.mean w x := by
    simp only [OMA.S_arxiv_2610_22550.mean]
    have hexp :
        (∑ i, w i * ((∑ j, w j * x j) + t * (x i - ∑ j, w j * x j))) =
          (∑ i, w i) * (∑ j, w j * x j) +
            t * ((∑ i, w i * x i) - (∑ i, w i) * (∑ j, w j * x j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      calc (∑ i, w i * (t * (x i - ∑ j, w j * x j)))
          = ∑ i, t * (w i * x i - w i * ∑ j, w j * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = t * ∑ i, (w i * x i - w i * ∑ j, w j * x j) := by rw [← Finset.mul_sum]
        _ = t * ((∑ i, w i * x i) - (∑ i, w i) * ∑ j, w j * x j) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hexp, hw]
    ring
  simp only [OMA.S_arxiv_2610_22550.variance, hmean]
  have hvar :
      (∑ i, w i * (OMA.S_arxiv_2610_22550.mean w x + t * (x i - OMA.S_arxiv_2610_22550.mean w x) -
          OMA.S_arxiv_2610_22550.mean w x) ^ 2) =
        t ^ 2 * ∑ i, w i * (x i - OMA.S_arxiv_2610_22550.mean w x) ^ 2 := by
    simp_rw [add_sub_cancel_left, mul_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact hvar
