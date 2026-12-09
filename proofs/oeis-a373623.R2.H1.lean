import OMAReductions.R_oeis_a373623_R2

open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

theorem OMA.solution : OMA.R_oeis_a373623_R2.H1 := by
  have active : ∀ K, ∃ k ≥ K, 2 ∣ target (terms k) := by
    intro K
    by_contra! h
    have oddTarget (k : ℕ) (hk : K ≤ k) : target (terms k) % 2 = 1 := by
      have hm : target (terms k) % 2 ≠ 0 := fun he => h k hk (Nat.dvd_of_mod_eq_zero he)
      omega
    have evenHead (k : ℕ) (hk : K ≤ k) : ((terms k).headD 0) % 2 = 0 := by
      have hd := (invariant k).2.2
      have ho := oddTarget k hk
      omega
    have constant (k : ℕ) (hk : K ≤ k) : target (terms k) = target (terms K) := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [tstep, if_pos ((evenHead (k+1) (by omega)).trans (evenHead k hk).symm), ih]
    let t := target (terms K)
    let m := t * (2 * (terms K).sum + 3)
    have ht : 1 < t := (invariant K).2.1
    have hm : (terms K).sum < m := by
      have he := Nat.mul_le_mul_right (2 * (terms K).sum + 3) (show 1 ≤ t by omega)
      simp only [one_mul] at he
      dsimp [m]
      omega
    have hm2 : 2 < m := by
      have he := Nat.mul_le_mul_right (2 * (terms K).sum + 3) (show 1 ≤ t by omega)
      simp only [one_mul] at he
      dsimp [m]
      omega
    have hit := force_multiple ht (dvd_mul_right t _) (show 0 < m by omega)
      (fun N => ⟨max N K, le_max_left _ _, (constant _ (le_max_right _ _)).symm ▸ dvd_refl t⟩)
    obtain ⟨k, hk, hv⟩ := later_index hm hm2 hit
    have he := evenHead (k+1) (by omega)
    rw [hv, show m % 2 = 1 by rw [show m = t * (2 * (terms K).sum + 3) from rfl, Nat.mul_mod, show t % 2 = 1 from oddTarget K le_rfl]; omega] at he
    omega
  intro m hm he
  exact force_multiple (by decide : 1 < 2) (even_iff_two_dvd.mp he) hm active
