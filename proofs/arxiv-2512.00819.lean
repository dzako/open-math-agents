import OMAStatements.S_arxiv_2512_00819
import Mathlib

namespace OMA.P2512

open OMA.S_arxiv_2512_00819

theorem omega_zpow {F : Type*} [Field F] (qHalf : Fˣ) (n : ℕ) (k : ℤ) :
    ((omega qHalf n ^ k : (Matrix (Fin (n + 1)) (Fin (n + 1)) F)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      Matrix.diagonal (fun j => ((qHalf ^ (twiceWeight n j * k) : Fˣ) : F)) := by
  unfold omega
  rw [← map_zpow, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Matrix.diagonalRingHom_apply]
  congr 1
  rw [Units.val_zpow_eq_zpow_val]
  funext j
  show ((qHalf ^ twiceWeight n j : Fˣ) : F) ^ k = _
  rw [← Units.val_zpow_eq_zpow_val, ← zpow_mul]

theorem main' {F : Type*} [Field F] (qHalf : Fˣ) (m n : ℕ) :
    rHat qHalf m n =
      Matrix.blockDiagonal fun i => ↑(omega qHalf n ^ twiceWeight m i) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.blockDiagonal_apply, omega_zpow]
  unfold rHat
  rw [Matrix.diagonal_apply]
  by_cases hbd : b = d
  · subst hbd
    rw [if_pos rfl, Matrix.diagonal_apply]
    by_cases hac : a = c
    · subst hac
      simp [mul_comm]
    · rw [if_neg hac, if_neg]
      intro h
      exact hac (Prod.ext_iff.1 h).1
  · rw [if_neg hbd, if_neg]
    intro h
    exact hbd (Prod.ext_iff.1 h).2

end OMA.P2512

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819.main := by
  intro F _ _ _ _ qHalf _ _ m n _ _
  exact OMA.P2512.main' qHalf m n
