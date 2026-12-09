import OMAStatements.S_arxiv_2209_13571

open OMA.S_arxiv_2209_13571

private lemma pow_add_lt_pow_of_lt {q x y z : ℕ} (hq : 5 ≤ q) (hx : x < z) (hy : y < z) :
    q ^ x + q ^ y < q ^ z := by
  have h1 : q ^ x ≤ q ^ (z - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q ^ y ≤ q ^ (z - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hz1 : 1 ≤ z := by omega
  have hpos : 0 < q ^ (z - 1) := Nat.pow_pos (by omega)
  calc
    q ^ x + q ^ y ≤ q ^ (z - 1) + q ^ (z - 1) := add_le_add h1 h2
    _ = 2 * q ^ (z - 1) := by ring
    _ < 5 * q ^ (z - 1) := by nlinarith
    _ ≤ q * q ^ (z - 1) := Nat.mul_le_mul_right _ hq
    _ = q ^ ((z - 1) + 1) := by rw [Nat.pow_succ, mul_comm]
    _ = q ^ z := by rw [Nat.sub_add_cancel hz1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  constructor
  · constructor
    · intro h
      have swap_ab : ∀ {x y u v : ℕ}, x ≤ y → u ≤ v →
          q ^ x + q ^ y = q ^ u + q ^ v → x = u ∧ y = v := by
        intro x y u v hxy huv heq
        have hyu : y = v := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : q ^ x + q ^ y < q ^ v :=
              pow_add_lt_pow_of_lt hq (lt_of_le_of_lt hxy hlt) hlt
            have h2 : 0 < q ^ u := Nat.pow_pos (by omega)
            omega
          · have h1 : q ^ u + q ^ v < q ^ y :=
              pow_add_lt_pow_of_lt hq (lt_of_le_of_lt huv hgt) hgt
            have h2 : 0 < q ^ x := Nat.pow_pos (by omega)
            omega
        subst hyu
        have hqxy : q ^ x = q ^ u := by omega
        exact ⟨Nat.pow_right_injective (by omega : 1 < q) hqxy, rfl⟩
      rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
      · left; exact swap_ab hab hcd h
      · right; exact swap_ab hab hdc (by rw [h, add_comm])
      · right
        obtain ⟨h1, h2⟩ := swap_ab hba hcd (by rw [add_comm, h])
        exact ⟨h2, h1⟩
      · left
        obtain ⟨h1, h2⟩ := swap_ab hba hdc (by rw [add_comm, h, add_comm])
        exact ⟨h2, h1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  · intro heq
    set m := max b (max c d)
    have hmb : b ≤ m := le_max_left _ _
    have hmc : c ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmd : d ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have hposb : 0 < q ^ b := Nat.pow_pos (by omega)
    have hposc : 0 < q ^ c := Nat.pow_pos (by omega)
    have hposd : 0 < q ^ d := Nat.pow_pos (by omega)
    rcases le_or_gt a m with ham | hma
    · have hqm : q ^ a ≤ q ^ m := Nat.pow_le_pow_right (by omega) ham
      have hm_eq : m = b ∨ m = c ∨ m = d := by
        simp only [m]
        omega
      rcases hm_eq with hm | hm | hm
      · rw [hm] at hqm; omega
      · rw [hm] at hqm; omega
      · rw [hm] at hqm; omega
    · have ha1 : 1 ≤ a := by omega
      have hb' : q ^ b ≤ q ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc' : q ^ c ≤ q ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hd' : q ^ d ≤ q ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 0 < q ^ (a - 1) := Nat.pow_pos (by omega)
      have hlt : q ^ b + q ^ c + q ^ d < q ^ a := by
        calc
          q ^ b + q ^ c + q ^ d ≤ q ^ (a - 1) + q ^ (a - 1) + q ^ (a - 1) := by omega
          _ = 3 * q ^ (a - 1) := by ring
          _ < 5 * q ^ (a - 1) := by nlinarith
          _ ≤ q * q ^ (a - 1) := Nat.mul_le_mul_right _ hq
          _ = q ^ ((a - 1) + 1) := by rw [Nat.pow_succ, mul_comm]
          _ = q ^ a := by rw [Nat.sub_add_cancel ha1]
      omega
