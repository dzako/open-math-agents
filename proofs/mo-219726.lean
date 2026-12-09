import OMAStatements.S_mo_219726
import Mathlib

open OMA.S_mo_219726

universe u

theorem OMA.mo219726_hI {k : Type u} [Field k] {n : ℕ} (es : Set (MvPolynomial (Fin n) k))
    {R : Type u} [CommRing R] [Algebra k R] (x : Solutions es R) :
    ∀ a ∈ Ideal.span es, MvPolynomial.aeval (R := k) x.1 a = 0 := by
  intro a ha
  have : Ideal.span es ≤ RingHom.ker (MvPolynomial.aeval (R := k) x.1) := by
    rw [Ideal.span_le]
    intro p hp
    exact x.property p hp
  exact this ha

theorem OMA.mo219726_rep (k : Type u) [Field k] (n : ℕ) (es : Set (MvPolynomial (Fin n) k)) :
    ∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R],
        ((MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) ≃ Solutions es R,
      ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
        (f : R →ₐ[k] T) (g : (MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R),
        e T (f.comp g) = mapSolutions es f (e R g) := by
  let mk := Ideal.Quotient.mkₐ k (Ideal.span es)
  have hmk : ∀ p ∈ es, mk p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  refine ⟨fun R _ _ =>
    { toFun := fun g => ⟨fun i => g (mk (MvPolynomial.X i)), fun p hp => by
        have hcomp : MvPolynomial.aeval (fun i => g (mk (MvPolynomial.X i))) = g.comp mk := by
          apply MvPolynomial.algHom_ext
          intro i
          simp
        rw [hcomp, AlgHom.comp_apply, hmk p hp, map_zero]⟩
      invFun := fun x => Ideal.Quotient.liftₐ (Ideal.span es) (MvPolynomial.aeval (R := k) x.1)
        (OMA.mo219726_hI es x)
      left_inv := fun g => by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, mk, Ideal.Quotient.mkₐ_eq_mk]
        erw [Ideal.Quotient.lift_mk]
        simp [mk]
      right_inv := fun x => by
        apply Subtype.ext
        funext i
        exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span es)
          (MvPolynomial.aeval (R := k) x.1) (OMA.mo219726_hI es x)) (MvPolynomial.X i)).trans
          (MvPolynomial.aeval_X x.1 i) }, ?_⟩
  intro R T _ _ _ _ f g
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F es fs A B
  obtain ⟨Φ, hΦ⟩ := OMA.mo219726_rep k n es
  obtain ⟨Ψ, hΨ⟩ := OMA.mo219726_rep k m fs
  refine ⟨⟨Φ, hΦ⟩, ?_⟩
  rintro ⟨ε, hε⟩
  -- θ_R : (A →ₐ R) ≃ (B →ₐ R)
  let θ : ∀ (R : Type _) [CommRing R] [Algebra k R], (A →ₐ[k] R) ≃ (B →ₐ[k] R) :=
    fun R _ _ => ((Φ R).trans (ε R)).trans (Ψ R).symm
  have hΨs : ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (y : Solutions fs R),
      (Ψ T).symm (mapSolutions fs f y) = f.comp ((Ψ R).symm y) := by
    intro R T _ _ _ _ f y
    apply (Ψ T).injective
    rw [Equiv.apply_symm_apply, hΨ, Equiv.apply_symm_apply]
  have hθ : ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (g : A →ₐ[k] R), θ T (f.comp g) = f.comp (θ R g) := by
    intro R T _ _ _ _ f g
    simp only [θ, Equiv.trans_apply]
    rw [hΦ, hε, hΨs]
  have hθs : ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (h : B →ₐ[k] R), (θ T).symm (f.comp h) = f.comp ((θ R).symm h) := by
    intro R T _ _ _ _ f h
    apply (θ T).injective
    rw [Equiv.apply_symm_apply, hθ, Equiv.apply_symm_apply]
  let u : B →ₐ[k] A := θ A (AlgHom.id k A)
  let v : A →ₐ[k] B := (θ B).symm (AlgHom.id k B)
  have h1 : ∀ (R : Type _) [CommRing R] [Algebra k R] (g : A →ₐ[k] R), θ R g = g.comp u := by
    intro R _ _ g
    have := hθ A R g (AlgHom.id k A)
    rw [AlgHom.comp_id] at this
    exact this
  have h2 : ∀ (R : Type _) [CommRing R] [Algebra k R] (h : B →ₐ[k] R), (θ R).symm h = h.comp v := by
    intro R _ _ h
    have := hθs B R h (AlgHom.id k B)
    rw [AlgHom.comp_id] at this
    exact this
  have hvu : v.comp u = AlgHom.id k B := by
    rw [← h1 B v]
    exact Equiv.apply_symm_apply _ _
  have huv : u.comp v = AlgHom.id k A := by
    rw [← h2 A u]
    exact Equiv.symm_apply_apply _ _
  exact ⟨AlgEquiv.ofAlgHom v u hvu huv⟩
