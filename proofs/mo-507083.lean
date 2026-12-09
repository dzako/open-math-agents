import OMAStatements.S_mo_507083

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨72 * x * y * (x ^ 2 - y ^ 2) + (32 * x ^ 2 + 42 * x * y - 8 * y ^ 2) * t ^ 2 + 2 * t ^ 4,
    ?_, ?_, ?_⟩
  · intro a b
    simp [L, x, y, t, Fin.prod_univ_four]
    ring
  · intro z i
    fin_cases i <;> constructor <;> intro hz <;>
      simp [L, x, y, t, Fin.prod_univ_four] at hz ⊢
    · have ht : z 2 = -(3 * z 0) := by linarith
      rw [ht]; ring
    · have ht : z 2 = 3 * z 0 := by linarith
      rw [ht]; ring
    · have ht : z 2 = -(3 * z 1) := by linarith
      rw [ht]; ring
    · have ht : z 2 = 3 * z 1 := by linarith
      rw [ht]; ring
    · have ht : z 2 = -(2 * (z 0 + z 1)) := by linarith
      rw [ht]; ring
    · have ht : z 2 = 2 * (z 0 + z 1) := by linarith
      rw [ht]; ring
    · have ht : z 2 = -(2 * (z 0 - z 1)) := by linarith
      rw [ht]; ring
    · have ht : z 2 = 2 * (z 0 - z 1) := by linarith
      rw [ht]; ring
  · rintro ⟨c, a, b, d, hF⟩
    have h001 := congr_arg (eval ![0, 0, 1]) hF
    simp [x, y, t, Fin.prod_univ_four] at h001
    have hd : ∀ i : Fin 4, d i ≠ 0 := by
      intro i hi
      fin_cases i <;> simp_all
    have ha : ∀ i : Fin 4, a i = 0 := by
      intro i
      have hi := congr_arg (eval ![1, 0, -(a i / d i)]) hF
      simp [x, y, t] at hi
      have hzero : ∏ j : Fin 4, (a j + -(d j * (a i / d i))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        field_simp [hd i]
        ring
      rw [hzero, mul_zero] at hi
      have hpos : 0 < 16 + (-(a i / d i)) ^ 2 := by positivity
      have hsq : (-(a i / d i)) ^ 2 = 0 := by nlinarith
      have hdiv : a i / d i = 0 := by nlinarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right (hd i)
    have h210 := congr_arg (eval ![2, 1, 0]) hF
    have h010 := congr_arg (eval ![0, 1, 0]) hF
    simp [x, y, t, ha, Fin.prod_univ_four] at h210 h010
    rcases h010 with h | ((h | h) | h) | h <;> rw [h] at h210 <;> norm_num at h210
