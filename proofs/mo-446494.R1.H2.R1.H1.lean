import OMAReductions.R_mo_446494_R1_H2_R1

/-!
Each cube is congruent modulo nine to a unique signed digit in {-1,0,1}.
A sum congruent to 4 or 5 forces four equal signs. A sum congruent to
7 is -2 in signed digits, so at most one sign can be positive.
This uses the special fiber observation of MathOverflow 446494.
-/

private lemma digit (x : ℤ) :
    ∃ r : ℤ, -1 ≤ r ∧ r ≤ 1 ∧ r % 3 = x % 3 ∧ x^3 % 9 = r % 9 := by
  obtain ⟨k, r, hr, h⟩ : ∃ k r : ℤ, -1 ≤ r ∧ r ≤ 1 ∧ x = 3*k+r := by
    refine ⟨(x+1)/3, (x+1)%3-1, ?_⟩
    omega
  obtain ⟨hr', h⟩ := h
  have hr3 : r ^ 3 = r := by interval_cases r <;> norm_num
  have eq : x^3 = r + 9 * (3*k^3 + 3*k^2*r + k*r^2) := by
    rw [h]; linear_combination hr3
  exact ⟨r, by omega⟩

private lemma four (a b c d : ℤ) :
    ((a^3+b^3+c^3+d^3) % 9 = 4 → a % 3 = 1) ∧
    ((a^3+b^3+c^3+d^3) % 9 = 5 → a % 3 = 2) ∧
    ((a^3+b^3+c^3+d^3) % 9 = 7 → a % 3 ≠ 1 ∨ b % 3 ≠ 1) := by
  obtain ⟨u, hu⟩ := digit a
  obtain ⟨v, hv⟩ := digit b
  obtain ⟨r, hr⟩ := digit c
  obtain ⟨s, hs⟩ := digit d
  omega

theorem OMA.solution : OMA.R_mo_446494_R1_H2_R1.H1 := by
  intro w h0 h1 h3
  have reorder (σ : Equiv.Perm (Fin 4)) (z : ℤ) :
      w (σ 0) z ^ 3 + w (σ 1) z ^ 3 + w (σ 2) z ^ 3 + w (σ 3) z ^ 3 =
        ∑ i, w i z ^ 3 := by
    simpa only [Fin.sum_univ_four] using Equiv.sum_comp σ (fun i => w i z ^ 3)
  constructor
  · intro i
    let σ := Equiv.swap (0 : Fin 4) i
    have e : σ 0 = i := Equiv.swap_apply_left _ _
    rw [← reorder σ 0, e] at h0
    rw [← reorder σ 1, e] at h1
    exact ⟨(four _ _ _ _).1 h0, (four _ _ _ _).2.1 h1⟩
  · intro σ
    rw [← reorder σ 3] at h3
    exact (four _ _ _ _).2.2 h3
