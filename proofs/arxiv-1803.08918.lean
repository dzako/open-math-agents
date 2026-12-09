import OMAStatements.S_arxiv_1803_08918
import Mathlib

namespace A1803

open MvPolynomial OMA.S_arxiv_1803_08918

variable {n : ℕ} (l : Bool → MvPolynomial (Fin n) ℂ)

theorem small_le : smallIdeal l ≤ RingHom.ker
    ((Ideal.Quotient.mkₐ ℂ (largeIdeal l)).comp (rename Sum.inl : _ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ)).toRingHom := by
  unfold smallIdeal
  rw [Ideal.span_le]
  rintro p (⟨i, rfl⟩ | ⟨b, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_pow, rename_X]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl ⟨Sum.inl i, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have h1 : rename Sum.inl (l b) - X (Sum.inr b) ∈ largeIdeal l :=
      Ideal.subset_span (Or.inr ⟨b, rfl⟩)
    have h2 : (X (Sum.inr b) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ largeIdeal l :=
      Ideal.subset_span (Or.inl ⟨Sum.inr b, rfl⟩)
    have : (rename Sum.inl (l b)) ^ 2 = (rename Sum.inl (l b) - X (Sum.inr b)) *
        (rename Sum.inl (l b) + X (Sum.inr b)) + X (Sum.inr b) ^ 2 := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) h2

theorem large_le : largeIdeal l ≤ RingHom.ker
    ((Ideal.Quotient.mkₐ ℂ (smallIdeal l)).comp
      (aeval (Sum.elim X l) : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)).toRingHom := by
  unfold largeIdeal
  rw [Ideal.span_le]
  rintro p (⟨i, rfl⟩ | ⟨b, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem, map_pow, aeval_X]
    rcases i with i | b
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inr ⟨b, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem, map_sub, aeval_X, aeval_rename]
    have : (aeval (Sum.elim X l ∘ Sum.inl) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (l b) = l b := by
      have he : (Sum.elim X l ∘ Sum.inl : Fin n → MvPolynomial (Fin n) ℂ) = X := by
        funext i; rfl
      rw [he, aeval_X_left_apply]
    rw [this]
    simp

noncomputable def fwd : (MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) →ₐ[ℂ]
    (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l) :=
  Ideal.Quotient.liftₐ (smallIdeal l) _ (fun a ha => RingHom.mem_ker.mp (small_le l ha))

noncomputable def bwd : (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l) →ₐ[ℂ]
    (MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) :=
  Ideal.Quotient.liftₐ (largeIdeal l) _ (fun a ha => RingHom.mem_ker.mp (large_le l ha))

theorem fwd_mk (p : MvPolynomial (Fin n) ℂ) :
    fwd l (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (rename Sum.inl p) := rfl

theorem bwd_mk (p : MvPolynomial (Fin n ⊕ Bool) ℂ) :
    bwd l (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (aeval (Sum.elim X l) p) := rfl

theorem bwd_fwd : (bwd l).comp (fwd l) = AlgHom.id ℂ _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  show bwd l (fwd l (Ideal.Quotient.mk _ (X i))) = Ideal.Quotient.mk _ (X i)
  rw [fwd_mk, rename_X, bwd_mk, aeval_X]
  rfl

theorem fwd_bwd : (fwd l).comp (bwd l) = AlgHom.id ℂ _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  show fwd l (bwd l (Ideal.Quotient.mk _ (X i))) = Ideal.Quotient.mk _ (X i)
  rw [bwd_mk, aeval_X]
  rcases i with i | b
  · show fwd l (Ideal.Quotient.mk _ (X i)) = _
    rw [fwd_mk, rename_X]
  · show fwd l (Ideal.Quotient.mk _ (l b)) = _
    rw [fwd_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr ⟨b, rfl⟩)

end A1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l forms
  exact ⟨AlgEquiv.ofAlgHom (A1803.fwd forms) (A1803.bwd forms) (A1803.fwd_bwd forms) (A1803.bwd_fwd forms)⟩
