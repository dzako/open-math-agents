import OMAStatements.S_mo_430298
import Mathlib

namespace X430298
open OMA.S_mo_430298

variable {V : Type} [AddCommMonoid V] [Module ℂ V] [TopologicalSpace V]
  {K : ∀ n : ℕ+, Set (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) V)} {hK : MatrixConvexFamily K} {r : ℕ+}

noncomputable def toE (F : Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) (MatrixAffineMaps K hK ℂ)) :
    MatrixAffineMaps K hK (Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) ℂ) :=
  ⟨fun n x i j p q => (F p q).val n x i j, by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun p =>
      continuous_pi fun q => ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp (F p q).2.1), by
    intro k m n a ha x
    funext s t p q
    simp only
    rw [(F p q).2.2 k m n a ha x]
    simp only [BlockCombine, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => rfl⟩

noncomputable def fromE (G : MatrixAffineMaps K hK (Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) ℂ)) :
    Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) (MatrixAffineMaps K hK ℂ) := fun p q =>
  ⟨fun n x i j => G.val n x i j p q, by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply q).comp ((continuous_apply p).comp ((continuous_apply j).comp
      ((continuous_apply i).comp G.2.1))), by
    intro k m n a ha x
    funext s t
    simp only
    rw [G.2.2 k m n a ha x]
    simp [BlockCombine, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]⟩

end X430298

theorem OMA.solution : type_of% @OMA.S_mo_430298.main := by
  intro V _ _ _ K hK r _
  exact ⟨{ toFun := X430298.toE, invFun := X430298.fromE,
            left_inv := fun F => rfl, right_inv := fun G => rfl }, fun F n x i j a b => rfl⟩
