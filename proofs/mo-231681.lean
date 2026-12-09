import OMAStatements.S_mo_231681
import Mathlib

/-!
`restrictSupport k S` has the basis of monomials indexed by `S`, so its dimension is `Nat.card S`.
An exponent matrix of total degree `d` has every entry at most `d`, so `S` is in bijection with the
balanced matrices with entries in `Fin (d + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231681.main := by
  intro k _ n d
  have hb : ∀ a : Fin n × Fin n →₀ ℕ, OMA.S_mo_231681.BalancedDegree n d (fun i => a i) →
      ∀ i, a i < d + 1 := by
    intro a ha i
    have h1 := ha.1
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j => a j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h1)
  refine (Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport k
    {a : Fin n × Fin n →₀ ℕ | OMA.S_mo_231681.BalancedDegree n d (fun i => a i)})).trans
    (Nat.card_congr ?_)
  exact
    { toFun := fun a => ⟨fun i => ⟨a.1 i, hb a.1 a.2 i⟩, a.2⟩
      invFun := fun a => ⟨Finsupp.equivFunOnFinite.symm (fun i => (a.1 i).val), a.2⟩
      left_inv := fun a => Subtype.ext (Finsupp.ext fun _ => rfl)
      right_inv := fun a => Subtype.ext (funext fun _ => Fin.ext rfl) }
