import OMAStatements.S_mo_76525
import Mathlib

lemma X1 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : MonoidAlgebra (ZMod p) G) :
    (Matrix.of fun g h : G => a.coeff (g * h⁻¹)) =
      LinearMap.toMatrix (MonoidAlgebra.basis G (ZMod p)) (MonoidAlgebra.basis G (ZMod p))
        (Algebra.lmul (ZMod p) _ a) := by
  ext g h
  rw [LinearMap.toMatrix_apply]
  simp [MonoidAlgebra.basis]

lemma X2 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : MonoidAlgebra (ZMod p) G) :
    (Matrix.of fun g h : G => a.coeff (g * h⁻¹)).det ≠ 0 ↔ IsUnit a := by
  rw [X1, LinearMap.det_toMatrix, ← Algebra.lmul_isUnit_iff (R := ZMod p), ← isUnit_iff_ne_zero]
  exact Iff.symm (LinearMap.isUnit_iff_isUnit_det ((Algebra.lmul (ZMod p) (MonoidAlgebra (ZMod p) G)) a))

lemma X3 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : MonoidAlgebra (ZMod p) G) : (∃ z, z * a = 1) ↔ IsUnit a := by
  constructor
  · rintro ⟨z, hz⟩
    have hinj : Function.Injective (Algebra.lmul (ZMod p) (MonoidAlgebra (ZMod p) G) a) := by
      intro u v huv
      have := congrArg (z * ·) huv
      simpa [← mul_assoc, hz] using this
    rw [← Algebra.lmul_isUnit_iff (R := ZMod p), Module.End.isUnit_iff]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · rintro ⟨u, rfl⟩
    exact ⟨↑u⁻¹, u.inv_mul⟩

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p _ G _ _ _ x
  simp_rw [X2, ← X3, ← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, Submodule.mem_bot, sub_eq_zero, mul_add, mul_one, mul_assoc]
