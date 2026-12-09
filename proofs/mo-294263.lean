import OMAStatements.S_mo_294263
import Mathlib

namespace OMA.P294263
open LieAlgebra LieModule Polynomial Module
open scoped Classical

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

lemma isInternal :
    DirectSum.IsInternal (fun χ : Weight ℂ H L => (rootSpace H χ : Submodule ℂ L)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ H L))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ H L))

lemma charpoly_eq_prod (h : H) :
    (LieAlgebra.ad ℂ L (h : L)).charpoly =
      ∏ χ : Weight ℂ H L, (X - C (χ h)) ^ finrank ℂ (rootSpace H χ : Submodule ℂ L) := by
  classical
  let v := (isInternal H).collectedBasis
    (fun χ => Module.finBasis ℂ (rootSpace H χ : Submodule ℂ L))
  have hv : ∀ a, LieAlgebra.ad ℂ L (h : L) (v a) = (a.1 h) • v a := by
    intro a
    have hmem : v a ∈ (rootSpace H a.1 : Submodule ℂ L) := (isInternal H).collectedBasis_mem _ a
    have := IsKilling.lie_eq_smul_of_mem_rootSpace (H := H) hmem h
    rw [LieAlgebra.ad_apply]
    simpa using this
  have hmat : LinearMap.toMatrix v v (LieAlgebra.ad ℂ L (h : L)) =
      Matrix.diagonal (fun a => a.1 h) := by
    ext a b
    rw [LinearMap.toMatrix_apply, hv, map_smul, v.repr_self, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [← LinearMap.charpoly_toMatrix _ v, hmat, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun χ _ => ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma sum_zero_part :
    ∑ χ ∈ Finset.univ.filter (fun χ : Weight ℂ H L => χ.IsZero),
      finrank ℂ (rootSpace H χ : Submodule ℂ L) = finrank ℂ H := by
  classical
  have hH : finrank ℂ (rootSpace H 0 : Submodule ℂ L) = finrank ℂ H := by
    rw [rootSpace_zero_eq]; rfl
  rw [← hH]
  set Z := Finset.univ.filter (fun χ : Weight ℂ H L => χ.IsZero) with hZ
  have hcard : Z.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    ext x
    rw [congrFun ha.eq x, congrFun hb.eq x]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    by_contra hne
    have hbot : genWeightSpace L (0 : H → ℂ) ≠ ⊥ := by
      intro hb
      apply hne
      change 0 = finrank ℂ (genWeightSpace L (0 : H → ℂ) : Submodule ℂ L)
      rw [hb, LieSubmodule.bot_toSubmodule, finrank_bot]
    let χ0 : Weight ℂ H L := ⟨0, hbot⟩
    have : χ0 ∈ Z := by
      simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [Finset.card_eq_zero.mp h0] at this
    simp at this
  · obtain ⟨χ0, hχ0⟩ := Finset.card_eq_one.mp h1
    have hz : χ0.IsZero := by
      have : χ0 ∈ Z := by rw [hχ0]; simp
      simpa [hZ] using this
    rw [hχ0, Finset.sum_singleton]
    have : (χ0 : H → ℂ) = 0 := hz.eq
    rw [this]

end OMA.P294263

open scoped Classical in
open LieAlgebra LieModule Polynomial Module OMA.P294263 OMA.S_mo_294263 in
theorem OMA.solution : type_of% @OMA.S_mo_294263.main := by
  intro L _ _ _ _ H _ h
  rw [charpoly_eq_prod, rootPolynomial,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun χ : Weight ℂ H L => χ.IsZero)]
  congr 1
  · rw [← sum_zero_part H, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun χ hχ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    rw [congrFun hχ.eq h]
    simp
  · have e : ∀ i : H.root, (IsKilling.rootSystem H).toLinearMap ((IsKilling.rootSystem H).root i) h =
        (i : Weight ℂ H L) h := fun i => rfl
    simp_rw [e]
    rw [Finset.prod_coe_sort H.root (fun χ : Weight ℂ H L => X - C (χ h))]
    refine Finset.prod_congr ?_ fun χ hχ => ?_
    · ext χ; simp [LieSubalgebra.root, Weight.IsNonZero]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
      rw [show finrank ℂ ↥(rootSpace H χ : Submodule ℂ L) = 1 from
        IsKilling.finrank_rootSpace_eq_one χ hχ, pow_one]
