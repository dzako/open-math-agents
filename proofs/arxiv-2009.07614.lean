import OMAStatements.S_arxiv_2009_07614
import Mathlib

open OMA.S_arxiv_2009_07614

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have half : ∀ A : ExteriorAlgebra ℚ V, A = -A → A = 0 := by
    intro A hA
    have h2 : (2 : ℚ) • A = 0 := by rw [two_smul]; nth_rewrite 2 [hA]; exact add_neg_cancel A
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have swap : ∀ (f₁ f₂ : G → V) (a : G), (∀ x, f₁ (a - x) = f₂ x) → (∀ x, f₂ (a - x) = f₁ x) →
      ∑ x, ExteriorAlgebra.ι ℚ (f₁ x) * ExteriorAlgebra.ι ℚ (f₂ x) = 0 := by
    intro f₁ f₂ a h1 h2
    apply half
    calc ∑ x, ExteriorAlgebra.ι ℚ (f₁ x) * ExteriorAlgebra.ι ℚ (f₂ x)
        = ∑ x, ExteriorAlgebra.ι ℚ (f₁ (Equiv.subLeft a x)) * ExteriorAlgebra.ι ℚ (f₂ (Equiv.subLeft a x)) :=
          (Equiv.sum_comp (Equiv.subLeft a) _).symm
      _ = ∑ x, ExteriorAlgebra.ι ℚ (f₂ x) * ExteriorAlgebra.ι ℚ (f₁ x) := by
          apply Finset.sum_congr rfl; intro x _; simp only [Equiv.subLeft_apply, h1, h2]
      _ = -∑ x, ExteriorAlgebra.ι ℚ (f₁ x) * ExteriorAlgebra.ι ℚ (f₂ x) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _
          exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hsum : ∀ c : G, ∑ x, pair g c x = (2 : ℚ) • ∑ x, g x := by
    intro c
    simp only [pair, Finset.sum_add_distrib, two_smul]
    congr 1
    · exact Equiv.sum_comp (Equiv.addLeft c) g
    · exact Equiv.sum_comp (Equiv.subLeft c) g
  have A1 : ∑ x, ExteriorAlgebra.ι ℚ (g (z + x)) * ExteriorAlgebra.ι ℚ (g (y + x)) = 0 :=
    swap (fun x => g (z + x)) (fun x => g (y + x)) (-y - z)
      (fun x => by rw [show z + (-y - z - x) = -(y + x) by abel, hg])
      (fun x => by rw [show y + (-y - z - x) = -(z + x) by abel, hg])
  have A2 : ∑ x, ExteriorAlgebra.ι ℚ (g (z + x)) * ExteriorAlgebra.ι ℚ (g (y - x)) = 0 :=
    swap (fun x => g (z + x)) (fun x => g (y - x)) (y - z)
      (fun x => by rw [show z + (y - z - x) = y - x by abel])
      (fun x => by rw [show y - (y - z - x) = z + x by abel])
  have A3 : ∑ x, ExteriorAlgebra.ι ℚ (g (z - x)) * ExteriorAlgebra.ι ℚ (g (y + x)) = 0 :=
    swap (fun x => g (z - x)) (fun x => g (y + x)) (z - y)
      (fun x => by rw [show z - (z - y - x) = y + x by abel])
      (fun x => by rw [show y + (z - y - x) = z - x by abel])
  have A4 : ∑ x, ExteriorAlgebra.ι ℚ (g (z - x)) * ExteriorAlgebra.ι ℚ (g (y - x)) = 0 :=
    swap (fun x => g (z - x)) (fun x => g (y - x)) (y + z)
      (fun x => by rw [show z - (y + z - x) = -(y - x) by abel, hg])
      (fun x => by rw [show y - (y + z - x) = -(z - x) by abel, hg])
  simp only [phi, wedge, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, ← map_sum, hsum, hsum, add_assoc,
    ExteriorAlgebra.ι_add_mul_swap, add_zero]
  simp only [pair, map_add, add_mul, mul_add, Finset.sum_add_distrib, A1, A2, A3, A4, add_zero]
