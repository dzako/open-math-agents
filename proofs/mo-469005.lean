import OMAStatements.S_mo_469005
import Mathlib

-- Proof of mo-469005: an element of the product of the field factors is integral over the
-- tensor product of the rings of integers iff each component is integral over Z_p.
-- The tensor product of the rings of integers is integral over Z_p and contains its image.

open scoped TensorProduct

namespace OMA.P_mo_469005

open OMA.S_mo_469005

theorem phi_tmul (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (a : integralClosure ℤ_[p] K) (b : integralClosure ℤ_[p] L) :
    integerTensorMap p K L (a ⊗ₜ b) = (a : K) ⊗ₜ[ℚ_[p]] (b : L) := by
  simp [integerTensorMap, Algebra.TensorProduct.lift_tmul]

theorem key (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (ι : Type) (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p] (E i)] [∀ i, Algebra ℤ_[p] (E i)]
    [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (E i)]
    (e : K ⊗[ℚ_[p]] L ≃ₐ[ℚ_[p]] (∀ i, E i))
    (r : integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (i : ι) :
    IsIntegral ℤ_[p] (e (integerTensorMap p K L r) i) := by
  let fK : K →ₐ[ℚ_[p]] E i := (Pi.evalAlgHom ℚ_[p] E i).comp
    (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  let fL : L →ₐ[ℚ_[p]] E i := (Pi.evalAlgHom ℚ_[p] E i).comp
    (e.toAlgHom.comp Algebra.TensorProduct.includeRight)
  induction r using TensorProduct.induction_on with
  | zero => simpa using (isIntegral_zero : IsIntegral ℤ_[p] (0 : E i))
  | tmul a b =>
    rw [phi_tmul]
    have hab : (a : K) ⊗ₜ[ℚ_[p]] (b : L) = ((a : K) ⊗ₜ[ℚ_[p]] (1 : L)) * ((1 : K) ⊗ₜ (b : L)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hab, map_mul, Pi.mul_apply]
    have ha : IsIntegral ℤ_[p] (a : K) := a.2
    have hb : IsIntegral ℤ_[p] (b : L) := b.2
    have h1 : e ((a : K) ⊗ₜ[ℚ_[p]] (1 : L)) i = (fK.restrictScalars ℤ_[p]) (a : K) := rfl
    have h2 : e ((1 : K) ⊗ₜ[ℚ_[p]] (b : L)) i = (fL.restrictScalars ℤ_[p]) (b : L) := rfl
    rw [h1, h2]
    exact (ha.map _).mul (hb.map _)
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply]
    exact hx.add hy

end OMA.P_mo_469005

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e z
  classical
  let R := integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L
  let φ := OMA.S_mo_469005.integerTensorMap p K L
  let _ : Algebra R (K ⊗[ℚ_[p]] L) := φ.toRingHom.toAlgebra
  have halg : algebraMap R (K ⊗[ℚ_[p]] L) = φ.toRingHom := rfl
  constructor
  · rintro ⟨P, hPm, hP⟩ i
    let A := integralClosure ℤ_[p] (E i)
    let f : R →+* E i := (Pi.evalRingHom E i).comp ((e.toRingEquiv.toRingHom).comp φ.toRingHom)
    have hf : ∀ r, f r ∈ A := fun r => OMA.P_mo_469005.key p K L ι E e r i
    let ψ : R →+* A := f.codRestrict A hf
    have hA : IsIntegral A (e z i) := by
      refine ⟨P.map ψ, hPm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap A (E i)).comp ψ = f := RingHom.ext fun r => rfl
      rw [hcomp]
      let g : K ⊗[ℚ_[p]] L →+* E i := (Pi.evalRingHom E i).comp (e.toRingEquiv.toRingHom)
      have hfg : f = g.comp φ.toRingHom := rfl
      rw [hfg]
      show Polynomial.eval₂ (g.comp φ.toRingHom) (g z) P = 0
      rw [← Polynomial.hom_eval₂, ← halg, hP, map_zero]
    exact isIntegral_trans _ hA
  · intro h
    have : Fintype ι := Fintype.ofFinite ι
    choose P hPm hP using h
    let Q := ∏ i, P i
    have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hPm i)
    refine ⟨Q.map (algebraMap ℤ_[p] R), hQm.map _, ?_⟩
    rw [Polynomial.eval₂_map, halg]
    apply e.injective
    funext i
    rw [map_zero, Pi.zero_apply]
    let g : K ⊗[ℚ_[p]] L →+* E i := (Pi.evalRingHom E i).comp (e.toRingEquiv.toRingHom)
    have hgi : ∀ w, e w i = g w := fun w => rfl
    rw [hgi, Polynomial.hom_eval₂]
    have hc : g.comp (φ.toRingHom.comp (algebraMap ℤ_[p] R)) = algebraMap ℤ_[p] (E i) := by
      ext c
      have hR : algebraMap ℤ_[p] R c =
          (algebraMap ℤ_[p] (integralClosure ℤ_[p] K) c) ⊗ₜ (1 : integralClosure ℤ_[p] L) :=
        Algebra.TensorProduct.algebraMap_apply c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hR, OMA.P_mo_469005.phi_tmul]
      let fK : K →ₐ[ℚ_[p]] E i := (Pi.evalAlgHom ℚ_[p] E i).comp
        (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
      show (fK.restrictScalars ℤ_[p]) (algebraMap ℤ_[p] K c) = _
      exact AlgHom.commutes _ c
    rw [hc, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hP i)
