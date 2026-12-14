import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace Rank8
open Equiv

/-- A collision for each assignment makes every corresponding Vandermonde
determinant vanish. Transpose before expansion to put the permutation in
the exponent. -/
theorem annihilate {q : ℕ} [Fact q.Prime] (a b : Fin 8 → ZMod q)
    (bad : ∀ π : Perm (Fin 8), ¬Function.Injective (fun i => a i * b (π i)))
    (π : Perm (Fin 8)) :
    ∑ σ : Perm (Fin 8), (∏ i : Fin 8, b (π i) ^ (σ i).val) *
      (((Perm.sign σ : ℤ) : ZMod q) * (∏ i : Fin 8, a i ^ (σ i).val)) = 0 := by
  let v : Fin 8 → ZMod q := fun i => a i * b (π i)
  have hz : (Matrix.vandermonde v).transpose.det = 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_eq_zero_iff]
    by_contra h
    apply bad π
    intro i j hij
    by_contra ne
    exact h ⟨i,j,hij,ne⟩
  rw [Matrix.det_apply'] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, v, mul_pow, Finset.prod_mul_distrib]
  ac_rfl

end Rank8

open Equiv

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro q hq a b ha bad
  let : Fact q.Prime := ⟨hq⟩
  refine ⟨fun σ => ((Perm.sign σ : ℤ) : ZMod q) * ∏ i : Fin 8, a i ^ (σ i).val,
    ?_, Rank8.annihilate a b bad⟩
  simp only [map_one, Units.val_one, Int.cast_one, one_mul]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ha i).ne_zero)
