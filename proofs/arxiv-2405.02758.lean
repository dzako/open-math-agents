import OMAStatements.S_arxiv_2405_02758
import Mathlib

namespace OMA.P_arxiv_2405_02758

open Finset

open OMA.S_arxiv_2405_02758

lemma sum_card_Ioi (m : ℕ) : ∑ i : Fin m, (Ioi i).card = m * (m - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m]
  rw [Finset.sum_range_reflect (fun j => j) m, Finset.sum_range_id]

lemma angular_pow (θ : ℝ) (n : ℕ) : angularPart θ ^ n = angularPart (n * θ) := by
  unfold angularPart
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.cos_add_sin_mul_I_pow]
  push_cast
  rfl

theorem solution_main : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ hθ
  dsimp only
  constructor
  · rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e, hgen]
    refine prod_congr rfl (fun i _ => prod_congr rfl (fun j _ => ?_))
    rw [map_pow, map_pow]
    ring
  · have key : ∀ i, e i α ^ n = (Real.sqrt q : ℂ) ^ n * angularPart (n * θ i) := by
      intro i
      rw [hθ, mul_pow, angular_pow]
    have hs : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp
    have term : ∀ A B : ℂ, ((Real.sqrt q : ℂ) ^ n * A - (Real.sqrt q : ℂ) ^ n * B) ^ 2
        = (q : ℂ) ^ n * (A - B) ^ 2 := by
      intro A B
      rw [← hs]
      ring
    have hc : ∑ i : Fin pb.dim, (Ioi i).card = g * (2 * g - 1) := by
      rw [sum_card_Ioi, hdim, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    simp_rw [key, term]
    rw [prod_congr rfl (fun i _ => prod_mul_distrib)]
    simp only [prod_const]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, hc, ← pow_mul, mul_assoc]

end OMA.P_arxiv_2405_02758

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main :=
  OMA.P_arxiv_2405_02758.solution_main
