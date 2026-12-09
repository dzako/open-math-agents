import OMAStatements.S_arxiv_2106_04818
import Mathlib

namespace OMA.P_arxiv_2106_04818
open OMA.S_arxiv_2106_04818

theorem xy_eq {F : Type*} [Field F] (ζ : F) :
    xm ζ * ym ζ = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two]

theorem xz_sq {F : Type*} [Field F] (ζ : F) :
    (xm ζ * zm) ^ 2 = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]

theorem xz_pow_even {F : Type*} [Field F] (ζ : F) (k : ℕ) :
    (xm ζ * zm) ^ (2 * k) = ζ ^ k • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [pow_mul, xz_sq, smul_pow, one_pow]

theorem xm_pow {F : Type*} [Field F] (ζ : F) (k : ℕ) :
    xm ζ ^ k = !![ζ ^ k, 0; 0, 1] := by
  have h : xm ζ = Matrix.diagonal ![ζ, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [xm]
  rw [h, Matrix.diagonal_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem solution_main : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq hdvd hndvd hord
  have hn : 2 ≤ n := by
    by_contra h
    have h : n < 2 := by omega
    apply hndvd
    have h4 : 4 ∣ Fintype.card F - 1 := by
      have := Fintype.card_pos (α := F)
      omega
    exact dvd_trans (pow_dvd_pow 2 (by omega : n + 1 ≤ 2)) h4
  have h2 : (2 : F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro hc
    have := (FiniteField.even_card_iff_char_two (F := F)).1 hc
    omega
  have hm1 : (-1 : F) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  have hpow : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hsq : ζ ^ (2 ^ (n - 1)) * ζ ^ (2 ^ (n - 1)) = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega), ← hord,
        pow_orderOf_eq_one]
    have hne : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
      intro h
      have h1 := orderOf_dvd_of_pow_eq_one h
      rw [hord] at h1
      have h3 := Nat.le_of_dvd (by positivity) h1
      have h5 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : n - 1 < n)
      omega
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact absurd h hne
    · exact h
  have hpowM : (xm ζ * zm) ^ (2 ^ n) = -1 := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this, xz_pow_even, hpow, neg_one_smul]
  have hneM : (-1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this
    exact hm1 (by simpa using this)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [xy_eq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · refine ⟨⟨!![(2 : F)⁻¹, -(2 : F)⁻¹; (2 : F)⁻¹, (2 : F)⁻¹], !![1, 1; -1, 1], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp) <;> (try ring_nf)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp) <;> (try ring_nf)
    · show !![(2 : F)⁻¹, -(2 : F)⁻¹; (2 : F)⁻¹, (2 : F)⁻¹] * zm * !![1, 1; -1, 1] = xm ζ ^ (2 ^ (n - 1))
      rw [xm_pow, hpow]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [zm, Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp) <;> (try ring_nf)
  · have h' : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    apply orderOf_eq_prime_pow (p := 2)
    · rw [hpowM]; exact hneM
    · rw [pow_succ, pow_mul, hpowM]; simp
  · rw [pow_succ, hpowM, neg_one_mul]
  · refine ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · show !![1, 0; 0, -1] * (xm ζ * zm) * !![1, 0; 0, -1] = -(xm ζ * zm)
      ext i j; fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]

end OMA.P_arxiv_2106_04818

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main :=
  OMA.P_arxiv_2106_04818.solution_main
