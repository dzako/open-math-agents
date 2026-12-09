import OMAStatements.S_mo_392102
import Mathlib

/-!
# Image criterion for simultaneous embedding evaluation (MathOverflow 392102)

For a `ℤ`-basis `b` of `S` and ring maps `σ : Fin d → S →+* R`, `evaluateAll b σ`
acts on `R ⊗[ℤ] S` in the base-changed basis `b.baseChange R` via multiplication by
`A = embeddingMatrix b σ`. Hence `evaluateAll b σ (r ⊗ₜ s) i = σ i s * r`, and when
`z ↦ A.det * z` is injective on `R`, Cramer's identities `adj(A) * A = A * adj(A) = det(A) I`
characterize the image of `evaluateAll b σ` as `{y | ∀ i, det(A) ∣ (adj(A) *ᵥ y) i}`.
-/

namespace OMA.P392102

open Module OMA.S_mo_392102
open scoped TensorProduct Matrix

private lemma evaluateAll_sum_smul {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (c : Fin d → R) :
    evaluateAll b σ (∑ j, c j • b.baseChange R j) = embeddingMatrix b σ *ᵥ c := by
  ext i
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    evaluateAll, Basis.constr_basis, Matrix.mulVec, dotProduct, embeddingMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end OMA.P392102

open scoped TensorProduct Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ
  let A := OMA.S_mo_392102.embeddingMatrix b σ
  refine ⟨?_, ?_⟩
  · intro r s i
    have ht : r ⊗ₜ[ℤ] s = r • (1 ⊗ₜ[ℤ] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hs : (1 : R) ⊗ₜ[ℤ] s = ∑ j : Fin d, (b.repr s j) • (b.baseChange R j) := by
      conv_lhs => rw [← b.sum_repr s]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, Module.Basis.baseChange_apply]
    rw [ht, map_smul, hs, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_zsmul]
    have hsum : ∑ j : Fin d, b.repr s j • OMA.S_mo_392102.evaluateAll b σ (b.baseChange R j) i =
        σ i s := by
      have hterm : ∀ j : Fin d,
          b.repr s j • OMA.S_mo_392102.evaluateAll b σ (b.baseChange R j) i =
            σ i (b.repr s j • b j) := by
        intro j
        rw [OMA.S_mo_392102.evaluateAll, Module.Basis.constr_basis, map_zsmul]
      simp_rw [hterm, ← map_sum, b.sum_repr s]
    rw [hsum, mul_comm]
  · intro hinj y
    constructor
    · rintro ⟨x, rfl⟩ i
      let c := (b.baseChange R).repr x
      have hx : OMA.S_mo_392102.evaluateAll b σ x = A *ᵥ c := by
        conv_lhs => rw [← (b.baseChange R).sum_repr x]
        exact OMA.P392102.evaluateAll_sum_smul b σ c
      rw [hx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨c i, rfl⟩
    · intro hdvd
      choose c hc using hdvd
      have hvec : A.adjugate *ᵥ y = A.det • c := funext hc
      have hmul := congrArg (fun v : Fin d → R => A *ᵥ v) hvec
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hmul
      refine ⟨∑ j, c j • b.baseChange R j, ?_⟩
      rw [OMA.P392102.evaluateAll_sum_smul b σ c]
      ext i
      have hi : A.det * y i = A.det * (A *ᵥ c) i := congrFun hmul i
      exact (hinj hi).symm
