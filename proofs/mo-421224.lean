import OMAStatements.S_mo_421224
import Mathlib

namespace OMA.P421224

open OMA.S_mo_421224 MvPolynomial

def n0 : Freq := fun i => if i = 0 then 1 else 0

theorem neg_n0_ne : -n0 ≠ n0 := by
  intro h
  have := congrFun h 0
  simp [n0] at this

/-- A single transverse-traceless mode at frequencies `±e₁`. -/
noncomputable def t : Field := fun n =>
  if n = n0 then X 1 ^ 3 else if n = -n0 then X 2 ^ 3 else 0

theorem conjP_X1 : conjP (X 1 ^ 3) = X 2 ^ 3 := by
  simp [conjP, Equiv.swap_apply_left]

theorem conjP_X2 : conjP (X 2 ^ 3) = X 1 ^ 3 := by
  simp [conjP, Equiv.swap_apply_right]

theorem conjP_zero : conjP 0 = 0 := by
  simp [conjP]

theorem sum_n0 : (∑ j, |((n0 j : ℤ) : ℝ)|) = 1 := by
  simp [n0, Fin.sum_univ_three]

theorem sum_neg_n0 : (∑ j, |(((-n0) j : ℤ) : ℝ)|) = 1 := by
  simp [n0, Fin.sum_univ_three]

theorem norm_coeff_X_pow (d : Fin 3 →₀ ℕ) (i : Fin 3) : ‖coeff d ((X i : P) ^ 3)‖ ≤ 1 := by
  classical
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem tensor_t : Tensor 3 t := by
  refine ⟨fun n => ?_, fun n => ?_, fun d r => ⟨2 ^ r, fun n => ?_⟩⟩
  · unfold t
    split_ifs
    · exact isHomogeneous_X_pow _ _
    · exact isHomogeneous_X_pow _ _
    · exact isHomogeneous_zero _ _ _
  · unfold t
    by_cases h1 : n = n0
    · subst h1
      rw [if_neg neg_n0_ne, if_pos rfl, if_pos rfl, conjP_X1]
    · by_cases h2 : n = -n0
      · subst h2
        rw [neg_neg, if_pos rfl, if_neg neg_n0_ne, if_pos rfl, conjP_X2]
      · have h3 : -n ≠ n0 := fun h => h2 (by rw [← h, neg_neg])
        have h4 : -n ≠ -n0 := fun h => h1 (neg_injective h)
        rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, conjP_zero]
  · unfold t
    by_cases h1 : n = n0
    · subst h1
      rw [if_pos rfl, sum_n0]
      have := norm_coeff_X_pow d 1
      have h2 : (0:ℝ) ≤ (1 + 1) ^ r := by positivity
      calc (1 + 1 : ℝ) ^ r * ‖coeff d ((X 1 : P) ^ 3)‖ ≤ (1 + 1) ^ r * 1 :=
            mul_le_mul_of_nonneg_left this h2
        _ = 2 ^ r := by norm_num
    · by_cases h2 : n = -n0
      · subst h2
        rw [if_neg neg_n0_ne, if_pos rfl, sum_neg_n0]
        have := norm_coeff_X_pow d 2
        have h2 : (0:ℝ) ≤ (1 + 1) ^ r := by positivity
        calc (1 + 1 : ℝ) ^ r * ‖coeff d ((X 2 : P) ^ 3)‖ ≤ (1 + 1) ^ r * 1 :=
              mul_le_mul_of_nonneg_left this h2
          _ = 2 ^ r := by norm_num
      · rw [if_neg h1, if_neg h2]
        simp

theorem lap_t (n : Freq) : lap (t n) = 0 := by
  unfold t lap
  have h3 : pderiv (1 : Fin 3) (3 : P) = 0 := by
    have := (pderiv (1 : Fin 3) : Derivation ℂ P P).map_natCast 3
    simpa using this
  have h3' : pderiv (2 : Fin 3) (3 : P) = 0 := by
    have := (pderiv (2 : Fin 3) : Derivation ℂ P P).map_natCast 3
    simpa using this
  split_ifs <;> simp [pderiv_X, h3, h3']

theorem symbol_n0 : symbol n0 = X 0 := by
  simp [symbol, n0]

end OMA.P421224

open OMA.P421224 OMA.S_mo_421224 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421224.main) := by
  intro h
  obtain ⟨a, c, _, ⟨hch, _, _⟩, _, hcod, hdec⟩ := h 3 (by norm_num) t tensor_t lap_t
  obtain ⟨q, hq⟩ := hdec n0
  have h01 := hcod n0 0 1
  have h02 := hcod n0 0 2
  rw [symbol_n0] at h01 h02
  simp [pderiv_X, Pi.single_apply] at h01 h02
  have he := (hch n0).sum_X_mul_pderiv
  rw [Fin.sum_univ_three, h01, h02] at he
  simp only [mul_zero, add_zero] at he
  -- evaluate at the point (0,1,0)
  let v : Fin 3 → ℂ := fun i => if i = 1 then 1 else 0
  have hc : eval v (c n0) = 0 := by
    have := congrArg (eval v) he
    simp [v] at this
    exact this
  rw [symbol_n0] at hq
  have := congrArg (eval v) hq
  simp [t, metric, v, hc] at this
