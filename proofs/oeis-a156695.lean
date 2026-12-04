import OMAStatements.S_oeis_a156695

private def wit (v : ℕ) : Bool :=
  decide (v < 2) || ([3, 5, 7, 11, 241, 257, 13, 19, 31, 17, 47, 29, 23, 43, 53, 37, 233, 229, 173, 193, 59, 71, 103, 67, 149, 83, 223, 41, 107, 421, 61, 26161, 33359, 489449, 529327, 389, 10781, 79, 5351, 109, 683, 333997, 6263, 1013729, 81727, 13757, 1185281, 62983, 1753, 9339397, 113, 379, 197, 467, 2273911, 97, 7937, 20899, 569, 367, 1447, 251, 25579, 263, 73, 8849, 161323, 157, 1289, 89, 167, 1497317, 4901879, 92381, 1777, 283, 10333, 1499] : List ℕ).any fun d => decide (1 < d ∧ d < v ∧ v % d = 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma act : ∀ a b : Fin 48, 0 < a.1 → 0 < b.1 → b.1 ≤ a.1 → wit (275984581255575 - 2 ^ a.1 - 2 ^ b.1) = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a156695.main) := fun h => absurd (h 275984581255575 (by decide) (by decide) fun ⟨p, a, b, hp, ha, hb, e⟩ => by
  have lim (k : ℕ) (hk : 2 ^ k ≤ 275984581255575) : k < 48 := by
    by_contra! ge; exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 2) ge).trans hk) (by decide)
  have chk (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (ho : y ≤ x) (eq : 275984581255575 = p + 2 ^ x + 2 ^ y) : False := by
    have v := act ⟨x, lim x (by rw [eq]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩ ⟨y, lim y (by rw [eq]; exact Nat.le_add_left _ _)⟩ hx hy ho
    simp only [eq, Nat.add_right_comm p (2 ^ x) (2 ^ y), Nat.add_sub_cancel, wit, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at v
    rcases v with h | ⟨d, _, h1, h2, h3⟩
    · exact hp.two_le.not_gt h
    · have := (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3); omega
  rcases le_total a b with l | l
  · exact chk b a hb ha l (by omega)
  · exact chk a b ha hb l e) (by decide)
