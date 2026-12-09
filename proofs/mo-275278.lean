import OMAStatements.S_mo_275278

private theorem finite_enumeration :
    ∀ n : Fin 562,
      (Nat.Coprime n.val (Nat.totient n.val) ∧ n.val.primeFactors.card = 3 ↔
        n.val = 255 ∨ n.val = 345 ∨ n.val = 435 ∨ n.val = 455 ∨ n.val = 561) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_275278.main := by
  intro n hn
  exact finite_enumeration ⟨n, Nat.lt_succ_of_le hn⟩
