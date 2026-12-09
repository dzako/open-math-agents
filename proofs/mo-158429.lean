import OMAStatements.S_mo_158429

/- Crux: For every universe u, every group G : Type u with a Fintype instance,
and every point x of the target presentation, the coefficient of
pushforward (st G) (fundamentalClass G) at x is 1 / (Fintype.card G : ℚ). -/

open OMA.S_mo_158429

universe u

private theorem pushforward_coefficient (G : Type u) [Group G] [Fintype G]
    (x : Point) :
    pushforward (st G) (fundamentalClass G) x = 1 / (Fintype.card G : ℚ) := by
  change ((Fintype.card Unit : ℚ) / (Fintype.card G : ℚ)) * 1 =
    1 / (Fintype.card G : ℚ)
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158429.main) := by
  intro h
  let G := ULift (Multiplicative (ZMod 2))
  have hcard : Fintype.card G = 2 := by
    calc
      Fintype.card G = Fintype.card (Multiplicative (ZMod 2)) :=
        Fintype.card_congr Equiv.ulift
      _ = 2 := ZMod.card 2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsCyclic G := isCyclic_of_prime_card (p := 2) (by
    rw [Nat.card_eq_fintype_card, hcard])
  have hpoint := congrFun (h G) (CategoryTheory.SingleObj.star Unit)
  rw [pushforward_coefficient, hcard] at hpoint
  norm_num [fundamentalClass] at hpoint
