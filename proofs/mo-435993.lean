import OMAStatements.S_mo_435993
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _hp h a b c B M x
  have h2 : (2 : AdjoinRoot p) = 0 := by
    have e := congrArg (algebraMap (ZMod 2) (AdjoinRoot p)) (show (2 : ZMod 2) = 0 from rfl)
    rw [map_ofNat, map_zero] at e
    exact e
  let L : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun y => a * y ^ 2 + b * y
      map_add' := by
        intro u v
        show a * (u + v) ^ 2 + b * (u + v) = (a * u ^ 2 + b * u) + (a * v ^ 2 + b * v)
        rw [add_sq, mul_assoc 2, h2, zero_mul]
        ring
      map_smul' := by
        intro r y
        show a * (r • y) ^ 2 + b * (r • y) = r • (a * y ^ 2 + b * y)
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
        have : r ^ 2 = r := by fin_cases r <;> rfl
        rw [this]
        ring }
  have hL : ∀ y, L y = a * y ^ 2 + b * y := fun y => rfl
  have hM : LinearMap.toMatrix B B L =
      (M : Matrix (Fin (AdjoinRoot.powerBasis' h).dim) (Fin (AdjoinRoot.powerBasis' h).dim) (ZMod 2)) := by
    funext i j
    rw [LinearMap.toMatrix_apply]
    have hB : B j = AdjoinRoot.root p ^ (j : ℕ) := by
      show (AdjoinRoot.powerBasis' h).basis j = _
      rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
    rw [hB, hL, ← pow_mul, mul_comm (j : ℕ) 2]
    rfl
  have key : ∀ y, M.mulVec (B.repr y) = B.repr (L y) := by
    intro y
    have := LinearMap.toMatrix_mulVec_repr B B L y
    rw [hM] at this
    exact this
  rw [key, hL]
  constructor
  · intro e
    rw [e]
  · intro e
    exact B.repr.injective (Finsupp.ext (congrFun e))
