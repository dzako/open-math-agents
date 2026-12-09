import OMAStatements.S_mo_230947
import Mathlib
open Polynomial

noncomputable def OMA.fmap : TensorAlgebra ℤ ℤ →ₐ[ℤ] Polynomial ℤ :=
  TensorAlgebra.lift ℤ (LinearMap.toSpanSingleton ℤ (Polynomial ℤ) Polynomial.X)

noncomputable def OMA.gmap : Polynomial ℤ →ₐ[ℤ] TensorAlgebra ℤ ℤ :=
  Polynomial.aeval (TensorAlgebra.ι ℤ (1:ℤ))

theorem OMA.gf : OMA.gmap.comp OMA.fmap = AlgHom.id ℤ _ := by
  apply TensorAlgebra.hom_ext
  apply LinearMap.ext_ring
  simp [OMA.gmap, OMA.fmap]

theorem OMA.gf_apply (x : TensorAlgebra ℤ ℤ) : OMA.gmap (OMA.fmap x) = x := by
  rw [← AlgHom.comp_apply, OMA.gf]; rfl

theorem OMA.unit_sq (u : TensorAlgebra ℤ ℤ) (hu : IsUnit u) : u ^ 2 = 1 := by
  have h1 : IsUnit (OMA.fmap u) := hu.map _
  rw [Polynomial.isUnit_iff] at h1
  obtain ⟨c, hc, hcu⟩ := h1
  have h2 : OMA.fmap (u^2) = OMA.fmap 1 := by
    rw [map_pow, ← hcu, map_one, ← C_pow]
    rcases Int.isUnit_iff.mp hc with rfl | rfl <;> simp
  have := congrArg OMA.gmap h2
  rwa [OMA.gf_apply, OMA.gf_apply] at this

theorem OMA.solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  have hT : IsUnit (e.symm (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)) :=
    (LaurentPolynomial.isUnit_T 1).map e.symm
  have h := OMA.unit_sq _ hT
  have h2 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2 = 1 := by
    have := congrArg e h
    rw [map_pow, map_one, RingEquiv.apply_symm_apply] at this
    exact this
  rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_zero] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h3
  norm_num at h3
