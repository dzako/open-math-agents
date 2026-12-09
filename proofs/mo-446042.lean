import OMAStatements.S_mo_446042
import Mathlib
open OMA.S_mo_446042 in
theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  intro G _ _ α hcoc
  constructor
  · have hn : 0 < Fintype.card G := Fintype.card_pos
    refine Set.Finite.subset
      (Set.Finite.pi (t := fun g => {z : ℂˣ | z ^ Fintype.card G = ∏ h, α g h}) ?_) ?_
    · intro g
      have hfin : {w : ℂ | w ^ Fintype.card G = ((∏ h, α g h : ℂˣ) : ℂ)}.Finite := by
        apply (Polynomial.nthRoots (Fintype.card G)
          ((∏ h, α g h : ℂˣ) : ℂ)).toFinset.finite_toSet.subset
        intro w hw
        simp only [Multiset.mem_toFinset, Finset.mem_coe]
        exact (Polynomial.mem_nthRoots hn).2 hw
      apply (hfin.preimage Units.val_injective.injOn).subset
      intro z hz
      simp only [Set.mem_setOf_eq, Set.mem_preimage] at hz ⊢
      rw [← hz, Units.val_pow_eq_pow_val]
    · intro b hb
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
      exact hb
  · constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, fun g => ?_, hb⟩
      rw [Finset.prod_congr rfl (fun h _ => hb g h), Finset.prod_div_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.prod_equiv (Equiv.mulLeft g) (fun h => b (g * h)) b (fun _ => rfl)]
      simp
    · rintro ⟨b, -, hb⟩
      exact ⟨b, hb⟩
