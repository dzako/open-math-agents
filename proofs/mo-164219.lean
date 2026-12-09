import OMAStatements.S_mo_164219

open Polynomial IntermediateField
open scoped IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_164219.main := by
  intro K _
  constructor
  · intro h L _ _ hL
    letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
    refine (show Module.finrank K L ≠ 1 by omega)
      (bot_eq_top_iff_finrank_eq_one.mp (bot_eq_top_of_finrank_adjoin_eq_one fun x => ?_))
    have hd := hL ▸ Module.finrank_dvd_finrank_right K K⟮x⟯ L
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h₁ | h₃
    · exact h₁
    · have hi := Algebra.IsIntegral.isIntegral (R := K) x
      rw [adjoin.finrank hi] at h₃
      obtain ⟨r, hr⟩ := h _ h₃
      exact ((minpoly.irreducible hi).not_isRoot_of_natDegree_ne_one (by omega) hr).elim
  · intro h p hp
    by_contra! hn
    have irr := irreducible_of_degree_le_three_of_not_isRoot
      (show p.natDegree ∈ Finset.Icc 1 3 by simp [hp]) hn
    letI : Fact (Irreducible p) := ⟨irr⟩
    exact h (AdjoinRoot p) ((AdjoinRoot.powerBasis irr.ne_zero).finrank.trans hp)
