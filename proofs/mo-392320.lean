import OMAStatements.S_mo_392320
import Mathlib

open Polynomial in
theorem key392320 {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f.natDegree = 3) :
    ¬ Irreducible (f.map (algebraMap ℚ K)) ↔ ∃ β : K, aeval β f = 0 := by
  have hdeg : (f.map (algebraMap ℚ K)).natDegree = 3 := by rw [natDegree_map]; exact hf
  have hf0 : f.map (algebraMap ℚ K) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  push Not
  constructor <;> rintro ⟨β, hβ⟩ <;> refine ⟨β, ?_⟩
  · rw [mem_roots hf0, IsRoot, eval_map_algebraMap] at hβ; exact hβ
  · rw [mem_roots hf0, IsRoot, eval_map_algebraMap]; exact hβ

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  haveI : Fact (Irreducible g) := ⟨hgi⟩
  have hQ : ¬ Irreducible f ↔ ∃ r : ℚ, aeval r f = 0 := by
    simpa using key392320 (K := ℚ) f hf
  refine (key392320 (K := AdjoinRoot g) f hf).trans ?_
  rw [hQ]
  constructor
  · rintro ⟨β, hβ⟩
    by_cases hfi : Irreducible f
    · right
      haveI : Fact (Irreducible f) := ⟨hfi⟩
      have hf0 : f ≠ 0 := hfi.ne_zero
      have hg0 : g ≠ 0 := hgi.ne_zero
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) β (by simpa [Polynomial.aeval_def] using hβ)
      have hinj : Function.Injective φ := φ.toRingHom.injective
      have hdim : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        rw [(AdjoinRoot.powerBasis hf0).finrank, (AdjoinRoot.powerBasis hg0).finrank]
        simp [hf, hg]
      haveI : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
      haveI : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
          (f := φ.toLinearMap)).mp hinj
      exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · left
      exact hQ.mp hfi
  · rintro (⟨r, hr⟩ | ⟨⟨e⟩⟩)
    · refine ⟨algebraMap ℚ _ r, ?_⟩
      rw [aeval_algebraMap_apply, hr, map_zero]
    · refine ⟨e (AdjoinRoot.root f), ?_⟩
      rw [show e (AdjoinRoot.root f) = e.toAlgHom (AdjoinRoot.root f) from rfl,
        aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
