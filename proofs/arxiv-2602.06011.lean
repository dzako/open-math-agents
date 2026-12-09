import OMAStatements.S_arxiv_2602_06011
import Mathlib

namespace OMA.P_arxiv_2602_06011

open OMA.S_arxiv_2602_06011

lemma sum_sign_pow (n : ℕ) :
    (∑ b : Bool, sign b ^ n) = if Even n then (2 : ℤ) else 0 := by
  rw [Fintype.sum_bool]
  simp only [sign, if_true, Bool.false_eq_true, if_false, one_pow]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos h]; norm_num
  · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.mpr h)]; norm_num

lemma prod_fiber {V C : Type*} [Fintype C] [DecidableEq C]
    (cluster : V → C) (A : Finset V) (spins : C → Bool) :
    (∏ v ∈ A, sign (spins (cluster v))) =
      ∏ c, sign (spins c) ^ (A.filter fun v => cluster v = c).card := by
  rw [← Finset.prod_fiberwise' A cluster (fun c => sign (spins c))]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  rw [Finset.prod_const]

theorem solution_main : type_of% @OMA.S_arxiv_2602_06011.main := by
  intro V C _ _ _ _ cluster A
  simp_rw [prod_fiber cluster A]
  rw [← Fintype.prod_sum (fun c b => sign b ^ (A.filter fun v => cluster v = c).card)]
  simp_rw [sum_sign_pow]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]

end OMA.P_arxiv_2602_06011

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011.main :=
  OMA.P_arxiv_2602_06011.solution_main
