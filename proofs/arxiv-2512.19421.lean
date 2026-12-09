import OMAStatements.S_arxiv_2512_19421
import Mathlib
open Set
theorem OMA.key (c₁ c₂ α β q L U : ℝ) (h0 : 0 < c₁) (h1 : c₁ ≤ β) (h2 : β ≤ α) (h3 : α ≤ c₂)
    (hL : ∀ x, c₁ ≤ x → x ≤ c₂ → L ≤ q * x ^ (q - 1))
    (hU : ∀ x, c₁ ≤ x → x ≤ c₂ → q * x ^ (q - 1) ≤ U) :
    L * (α - β) ≤ α ^ q - β ^ q ∧ α ^ q - β ^ q ≤ U * (α - β) := by
  have hpos : ∀ x ∈ Icc β α, x ≠ 0 := fun x hx => (lt_of_lt_of_le h0 (h1.trans hx.1)).ne'
  have hc : ContinuousOn (fun x : ℝ => x ^ q) (Icc β α) := fun x hx =>
    (Real.continuousAt_rpow_const x q (Or.inl (hpos x hx))).continuousWithinAt
  have hint : interior (Icc β α) = Ioo β α := interior_Icc
  have hd : DifferentiableOn ℝ (fun x : ℝ => x ^ q) (interior (Icc β α)) := by
    rw [hint]; intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (hpos x (Ioo_subset_Icc_self hx)))).differentiableAt.differentiableWithinAt
  have hder : ∀ x ∈ interior (Icc β α), deriv (fun x : ℝ => x ^ q) x = q * x ^ (q - 1) := by
    rw [hint]; intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (hpos x (Ioo_subset_Icc_self hx)))).deriv
  have hrange : ∀ x ∈ interior (Icc β α), c₁ ≤ x ∧ x ≤ c₂ := by
    rw [hint]; intro x hx; exact ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩
  constructor
  · exact (convex_Icc β α).mul_sub_le_image_sub_of_le_deriv hc hd
      (fun x hx => by rw [hder x hx]; exact hL x (hrange x hx).1 (hrange x hx).2)
      β (left_mem_Icc.2 h2) α (right_mem_Icc.2 h2) h2
  · exact (convex_Icc β α).image_sub_le_mul_sub_of_deriv_le hc hd
      (fun x hx => by rw [hder x hx]; exact hU x (hrange x hx).1 (hrange x hx).2)
      β (left_mem_Icc.2 h2) α (right_mem_Icc.2 h2) h2


theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q h0 h1 h2 h3
  have hc2 : 0 < c₂ := by linarith
  have h12 : c₁ ≤ c₂ := by linarith
  refine ⟨fun hq => ?_, fun hq0 hq1 => ?_⟩
  · apply OMA.key c₁ c₂ α β q _ _ h0 h1 h2 h3
    · intro x hx1 hx2
      have hx : 0 < x := by linarith
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      calc c₁ ^ q / c₂ ≤ c₁ ^ q / c₁ := div_le_div_of_nonneg_left (by positivity) h0 h12
        _ = c₁ ^ (q - 1) := (Real.rpow_sub_one h0.ne' q).symm
        _ ≤ x ^ (q - 1) := Real.rpow_le_rpow h0.le hx1 (by linarith)
    · intro x hx1 hx2
      have hx : 0 < x := by linarith
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      calc x ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow hx.le hx2 (by linarith)
        _ = c₂ ^ q / c₂ := Real.rpow_sub_one hc2.ne' q
        _ ≤ c₂ ^ q / c₁ := div_le_div_of_nonneg_left (by positivity) h0 h12
  · have e : ∀ c : ℝ, 0 < c → c ^ (q - 1) = c / c ^ (2 - q) := by
      intro c hc
      rw [show q - 1 = 1 - (2 - q) by ring, Real.rpow_sub hc, Real.rpow_one]
    apply OMA.key c₁ c₂ α β q _ _ h0 h1 h2 h3
    · intro x hx1 hx2
      have hx : 0 < x := by linarith
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      calc c₁ / c₂ ^ (2 - q) ≤ c₂ / c₂ ^ (2 - q) := div_le_div_of_nonneg_right h12 (by positivity)
        _ = c₂ ^ (q - 1) := (e c₂ hc2).symm
        _ ≤ x ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hx hx2 (by linarith)
    · intro x hx1 hx2
      have hx : 0 < x := by linarith
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      calc x ^ (q - 1) ≤ c₁ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos h0 hx1 (by linarith)
        _ = c₁ / c₁ ^ (2 - q) := e c₁ h0
        _ ≤ c₂ / c₁ ^ (2 - q) := div_le_div_of_nonneg_right h12 (by positivity)
