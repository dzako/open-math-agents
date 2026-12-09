import OMAStatements.S_arxiv_2610_25780
import Mathlib

open scoped InnerProductSpace

/-- A function with zero right derivative within `Icc 0 T` is constant there. -/
theorem OMA.arxiv_2610_25780_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → E} {f' : ℝ → E}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (h0 : ∀ t ∈ Set.Icc 0 T, f' t = 0) : ∀ t ∈ Set.Icc 0 T, f t = f 0 := by
  apply constant_of_has_deriv_right_zero
  · intro t ht
    exact (hd t ht).continuousWithinAt
  · intro t ht
    have h := hd t (Set.Ico_subset_Icc_self ht)
    rw [h0 t (Set.Ico_subset_Icc_self ht)] at h
    apply h.mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Set.Icc_subset_Icc ht.1 le_rfl)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _ T _ A _ _ even symm radial s _ _ z ode
  -- antisymmetry of the pair term
  have hF : ∀ (σ : OMA.S_arxiv_2610_25780.Velocity d → OMA.S_arxiv_2610_25780.Velocity d)
      (w : Fin N → OMA.S_arxiv_2610_25780.Velocity d) (i j : Fin N),
      A (w j - w i) (σ (w j) - σ (w i)) = -(A (w i - w j) (σ (w i) - σ (w j))) := by
    intro σ w i j
    rw [← neg_sub (w i) (w j), even, ← neg_sub (σ (w i)) (σ (w j)), map_neg]
  have hsum : ∀ (σ : OMA.S_arxiv_2610_25780.Velocity d → OMA.S_arxiv_2610_25780.Velocity d)
      (w : Fin N → OMA.S_arxiv_2610_25780.Velocity d), ∑ i, OMA.S_arxiv_2610_25780.force A σ w i = 0 := by
    intro σ w
    unfold OMA.S_arxiv_2610_25780.force
    rw [← Finset.smul_sum]
    have hS : ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) = 0 := by
      have h1 : ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) =
          -∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => hF σ w i j
      have h2 : (2 : ℝ) • ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h1]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hS, smul_zero]
  have hinner : ∀ (σ : OMA.S_arxiv_2610_25780.Velocity d → OMA.S_arxiv_2610_25780.Velocity d)
      (w : Fin N → OMA.S_arxiv_2610_25780.Velocity d), ∑ i, ⟪w i, OMA.S_arxiv_2610_25780.force A σ w i⟫_ℝ = 0 := by
    intro σ w
    unfold OMA.S_arxiv_2610_25780.force
    simp only [inner_smul_right, inner_sum]
    rw [← Finset.mul_sum]
    have hS : ∑ i, ∑ j, ⟪w i, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ = 0 := by
      have h1 : ∑ i, ∑ j, ⟪w i, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ =
          -∑ i, ∑ j, ⟪w j, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hF σ w i j, inner_neg_right]
      have h3 : ∑ i, ∑ j, ⟪w i - w j, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        rw [symm, radial, inner_zero_left]
      have h4 : ∑ i, ∑ j, ⟪w i - w j, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ =
          ∑ i, ∑ j, ⟪w i, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ -
            ∑ i, ∑ j, ⟪w j, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_sub_left]
      linarith
    rw [hS, mul_zero]
  have hmean := OMA.arxiv_2610_25780_const (f := fun u => ∑ i, z u i)
    (f' := fun t => ∑ i, OMA.S_arxiv_2610_25780.force A (s t) (z t) i)
    (fun t ht => HasDerivWithinAt.fun_sum fun i _ => ode t ht i)
    (fun t _ => hsum _ _)
  have hen := OMA.arxiv_2610_25780_const (f := fun u => ∑ i, ‖z u i‖ ^ 2)
    (f' := fun t => ∑ i, 2 * ⟪z t i, OMA.S_arxiv_2610_25780.force A (s t) (z t) i⟫_ℝ)
    (fun t ht => HasDerivWithinAt.fun_sum fun i _ => (ode t ht i).norm_sq)
    (fun t _ => by rw [← Finset.mul_sum, hinner, mul_zero])
  intro t ht
  exact ⟨by rw [hmean t ht], by rw [hen t ht]⟩
