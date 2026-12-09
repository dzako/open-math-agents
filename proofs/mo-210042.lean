import OMAStatements.S_mo_210042
import Mathlib

open Polynomial Set

theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _
  let t : k[X] := X
  let locus : Set (PrimeSpectrum k[X]) :=
    {p | Function.Surjective
      (fun f : p.asIdeal.ResidueField[X] =>
        (C (algebraMap k[X] p.asIdeal.ResidueField t) * X - 1) * f)}
  have hlocus : locus = {p | t ∈ p.asIdeal} := by
    ext p
    simp only [locus, mem_ofPred_eq]
    set c : p.asIdeal.ResidueField := algebraMap k[X] p.asIdeal.ResidueField t
    have hc0 : c = 0 ↔ t ∈ p.asIdeal := Ideal.algebraMap_residueField_eq_zero
    constructor
    · intro hsurj
      rw [← hc0]
      by_contra hcne
      obtain ⟨f, hf⟩ := hsurj 1
      dsimp only at hf
      have hg_deg : (C c * X - 1 : p.asIdeal.ResidueField[X]).natDegree = 1 := by
        have h1 : (C c * X : p.asIdeal.ResidueField[X]).natDegree = 1 := by
          rw [natDegree_C_mul hcne, natDegree_X]
        have h2 : (1 : p.asIdeal.ResidueField[X]).natDegree = 0 := natDegree_one
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
        · exact h1
        · rw [natDegree_neg, h2, h1]; omega
      have hg_ne : (C c * X - 1 : p.asIdeal.ResidueField[X]) ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hg_deg
        omega
      have hf_ne : f ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hf
        exact zero_ne_one hf
      have hdeg := congrArg Polynomial.natDegree hf
      rw [natDegree_mul hg_ne hf_ne, hg_deg, natDegree_one] at hdeg
      omega
    · intro ht
      have hc : c = 0 := hc0.mpr ht
      intro y
      refine ⟨-y, ?_⟩
      simp [hc]
  refine ⟨hlocus, ?_, ?_⟩
  · have hprime : (Ideal.span ({t} : Set k[X])).IsPrime := by
      have hirr : Prime t := Polynomial.prime_X
      exact (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr
    refine ⟨⟨Ideal.span {t}, hprime⟩, ?_⟩
    change (⟨Ideal.span {t}, hprime⟩ : PrimeSpectrum k[X]) ∈ locus
    rw [hlocus]
    exact Ideal.subset_span rfl
  · change ¬ IsOpen locus
    intro hopen
    have hprime : (Ideal.span ({t} : Set k[X])).IsPrime := by
      have hirr : Prime t := Polynomial.prime_X
      exact (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr
    let p₁ : PrimeSpectrum k[X] := ⟨Ideal.span {t}, hprime⟩
    have hp₁ : p₁ ∈ locus := by rw [hlocus]; exact Ideal.subset_span rfl
    obtain ⟨_, ⟨f, rfl⟩, hp₁f, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp₁ hopen
    have hf_ne : f ≠ 0 := by
      intro h0
      exact hp₁f (by simp [h0])
    let p₀ : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
    have hp₀_mem : p₀ ∈ PrimeSpectrum.basicOpen f := by
      change f ∉ (⊥ : Ideal k[X])
      exact hf_ne
    have hp₀_locus : p₀ ∈ locus := hsub hp₀_mem
    rw [hlocus] at hp₀_locus
    exact Polynomial.X_ne_zero hp₀_locus
