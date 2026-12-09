import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2

-- Credit: @Anthial

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro x y z ⟨a, b, hab⟩ heq hs hz h3
  have hc : IsCoprime (x + y) (x ^ 2 - x * y + y ^ 2) := by
    have h1 : IsCoprime (x + y) x := ⟨b, a - b, by linear_combination hab⟩
    rw [show x ^ 2 - x * y + y ^ 2 = -(3 * (x * y)) + (x + y) * (x + y) by ring]
    exact ((Int.prime_three.coprime_iff_not_dvd.2 h3).symm.mul_right
      (h1.mul_right (show IsCoprime _ y from ⟨a, b - a, by linear_combination hab⟩))).neg_right.add_mul_left_right (x + y)
  have hm : (x + y) * (x ^ 2 - x * y + y ^ 2) = z ^ 5 := by linear_combination heq
  obtain ⟨⟨u, hu⟩, v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide) hm
  have hA := pos_of_mul_pos_right (hm ▸ pow_pos hz 5) hs.le
  rw [hu] at hs
  rw [hv] at hA
  have hu0 := (Odd.pow_pos_iff (by decide)).1 hs
  have hv0 := (Odd.pow_pos_iff (by decide)).1 hA
  lift u to ℕ using hu0.le
  lift v to ℕ using hv0.le
  refine ⟨u, v, x - y, by exact_mod_cast hu0, by exact_mod_cast hv0, hu,
    by linear_combination (-4) * hv + (x + y + u ^ 5) * hu,
    (pow_left_inj₀ (n := 5) hz.le (by positivity) (by norm_num)).1 (by linear_combination -heq + (x ^ 2 - x * y + y ^ 2) * hu + u ^ 5 * hv)⟩
