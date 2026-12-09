import OMAStatements.S_mo_498843
import Mathlib

namespace OMA.P_mo_498843
open OMA.S_mo_498843

theorem eval_overlap (n : ℕ) : (overlapPolynomial n).eval 1 = 0 := by
  classical
  unfold overlapPolynomial
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_eq_zero
  intro F hF
  have hne : F ≠ ∅ := (Finset.mem_erase.mp hF).1
  have hpos : F.card ≠ 0 := by
    intro h0
    exact hne (Finset.card_eq_zero.mp h0)
  simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hpos]

theorem two_le_card : 1 < (connectedGraphs 2).card := by
  classical
  rw [Finset.one_lt_card]
  refine ⟨⊤, ?_, SimpleGraph.pathGraph 3, ?_, ?_⟩
  · unfold connectedGraphs
    convert (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.connected_top (V := Fin (2 + 1))⟩)
  · unfold connectedGraphs
    convert (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.pathGraph_connected 2⟩)
  · intro h
    have h1 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by simp
    rw [h, SimpleGraph.pathGraph_adj] at h1
    simp at h1

end OMA.P_mo_498843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  intro h
  have h2 := congrArg (Polynomial.eval 1) (h 2).2
  rw [OMA.P_mo_498843.eval_overlap] at h2
  unfold OMA.S_mo_498843.distributionPolynomial at h2
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, Polynomial.eval_one, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h2
  have := OMA.P_mo_498843.two_le_card
  have h3 : ((OMA.S_mo_498843.connectedGraphs 2).card : ℤ) = 1 := by
    convert (sub_eq_zero.mp h2) using 2
  omega
