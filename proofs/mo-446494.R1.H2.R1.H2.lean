import OMAReductions.R_mo_446494_R1_H2_R1

/-!
For a pair of rational polynomials the quadratic factor of the sum of
cubes has degree twice the larger degree. Its top coefficient is the
positive definite binary form x² - xy + y², even if the cubic terms cancel.
-/

open Polynomial

private lemma pair_degree (A B : ℚ[X]) (h : A+B ≠ 0) :
    (A^3+B^3).natDegree = (A+B).natDegree + 2 * max A.natDegree B.natDegree := by
  let m := max A.natDegree B.natDegree
  have ha : A.natDegree ≤ m := le_max_left _ _
  have hb : B.natDegree ≤ m := le_max_right _ _
  have top : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 := by
    rcases eq_or_ne A 0 with e|e
    · have b : B ≠ 0 := by simpa [e] using h
      right
      simpa [m, e] using leadingCoeff_ne_zero.mpr b
    rcases le_total B.natDegree A.natDegree with le|le
    · left
      simpa [m, max_eq_left le] using leadingCoeff_ne_zero.mpr e
    · by_cases b : B = 0
      · left
        simpa [m, b] using leadingCoeff_ne_zero.mpr e
      · right
        simpa [m, max_eq_right le] using leadingCoeff_ne_zero.mpr b
  let Q := A*A - A*B + B*B
  have lead : Q.coeff (m+m) ≠ 0 := by
    dsimp [Q]
    rw [coeff_add, coeff_sub, coeff_mul_add_eq_of_natDegree_le ha ha,
      coeff_mul_add_eq_of_natDegree_le ha hb, coeff_mul_add_eq_of_natDegree_le hb hb]
    apply ne_of_gt
    rcases top with nz|nz <;>
      nlinarith [sq_pos_of_ne_zero nz, sq_nonneg (A.coeff m - B.coeff m),
        sq_nonneg (A.coeff m), sq_nonneg (B.coeff m)]
  have qdeg : Q.natDegree = m + m := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero lead)
    exact natDegree_add_le_of_degree_le
      ((natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add ha ha))
        (natDegree_mul_le.trans (Nat.add_le_add ha hb))))
      (natDegree_mul_le.trans (Nat.add_le_add hb hb))
  have nq : Q ≠ 0 := fun e => lead (by rw [e, coeff_zero])
  rw [show A^3+B^3 = (A+B)*Q by dsimp [Q]; ring, natDegree_mul h nq, qdeg, two_mul]

private lemma small_cubic_pair (A B : ℚ[X]) (h : A+B ≠ 0)
    (small : (A^3+B^3).natDegree ≤ 1) : (A^3+B^3).natDegree = 0 := by
  rw [pair_degree A B h] at small ⊢
  have := natDegree_add_le A B
  omega

theorem OMA.solution : OMA.R_mo_446494_R1_H2_R1.H2 := by
  intro A B D E ab de h
  rw [← pair_degree A B ab, ← pair_degree D E de]
  rcases lt_trichotomy (A^3+B^3).natDegree (D^3+E^3).natDegree with l|e|l
  · rw [natDegree_add_eq_right_of_natDegree_lt l] at h
    have := small_cubic_pair D E de h
    omega
  · exact e
  · rw [natDegree_add_eq_left_of_natDegree_lt l] at h
    have := small_cubic_pair A B ab h
    omega
