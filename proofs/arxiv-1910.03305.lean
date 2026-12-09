import OMAStatements.S_arxiv_1910_03305
import Mathlib
open MvPolynomial Matrix
open OMA.S_arxiv_1910_03305
private lemma crit {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    (∃ b, b ≠ 0 ∧ A.mulVec b = 0) ↔ ∀ e : Fin k ↪ Fin m, (A.submatrix e id).det = 0 := by
  classical
  constructor
  · rintro ⟨b,hb,h⟩ e
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨b,hb,funext fun i => congrFun h (e i)⟩
  · intro h
    by_contra! hn
    have inj : Function.Injective A.mulVec := by
      intro x y hxy
      by_contra hne
      exact hn (x-y) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub,hxy,sub_self])
    have hr : A.rank = k := by
      rw [A.rank_eq_finrank_span_cols, finrank_span_eq_card (Matrix.mulVec_injective_iff.mp inj)]; simp
    obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℂ (Set.range A.row)
    letI := ((Set.finite_range A.row).subset hs).fintype
    have hc : Fintype.card s = k := by
      calc
        Fintype.card s = Module.finrank ℂ (Submodule.span ℂ s) := by
          have hset : Set.range (fun x : s => (x : Fin k → ℂ)) = s := by
            ext z
            constructor
            · rintro ⟨x,rfl⟩; exact x.property
            · intro hz; exact ⟨⟨z,hz⟩,rfl⟩
          conv_rhs => rw [← hset]
          exact (finrank_span_eq_card hi).symm
        _ = Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) := by rw [hspan]
        _ = A.rank := (A.rank_eq_finrank_span_row).symm
        _ = k := hr
    let f := Fintype.equivFinOfCardEq hc
    choose g hg using fun x : s => hs x.property
    let e : Fin k ↪ Fin m := ⟨g ∘ f.symm, fun x y eq => f.symm.injective (Subtype.ext ((hg _).symm.trans ((congrArg A.row eq).trans (hg _))))⟩
    have hl : LinearIndependent ℂ (A.submatrix e id).row := by
      have heq : (A.submatrix e id).row = (fun i => ((f.symm i : s) : Fin k → ℂ)) := funext fun i => hg _
      rw [heq]
      exact hi.comp f.symm f.symm.injective
    obtain ⟨v,hv,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (h e)
    exact hv (Matrix.vecMul_injective_iff.mpr hl (by simpa using hz))

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have eq : fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal a) := by
    ext x
    rw [minorIdeal,zeroLocus_span]
    simp only [fittingConfigurations,Set.mem_setOf_eq,Set.forall_mem_range,crit]
    congr! 2
    rename_i e
    exact (RingHom.map_det (MvPolynomial.eval x) ((monomialMatrix a).submatrix e id)).symm
  rw [eq]
  exact le_antisymm (fun x hx p hp => hx p (le_vanishingIdeal_zeroLocus _ hp)) (zeroLocus_vanishingIdeal_le _)
