import OMAStatements.S_mo_69806
import Mathlib

-- Problem: mo-69806
-- Upstream: https://mathoverflow.net/questions/69806
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux69806
open OMA.S_mo_69806 MvPolynomial

theorem mono_inj (a b c a' b' c' : ℕ) : mono a b c = mono a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp [mono] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem mono_add (a b c a' b' c' : ℕ) : mono a b c + mono a' b' c' = mono (a + a') (b + b') (c + c') := by
  simp only [mono, Finsupp.single_add]; abel

theorem mono_monomial (R : Type*) [CommRing R] (a b c : ℕ) :
    monomial (mono a b c) (1 : R) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  simp only [mono, monomial_add_single, X_pow_eq_monomial]

theorem F_eq (R : Type*) [CommRing R] : F R = monomial (mono 3 1 0) (1 : R) + monomial (mono 0 3 1) 1
    + monomial (mono 1 0 3) 1 := by
  simp only [mono_monomial, F]; ring

theorem part1 (K : Type*) [Field K] [CharP K 3] (v : Fin 3 → K) (hv : v ≠ 0) :
      ¬ (eval v (F K) = 0 ∧ ∀ i, eval v (pderiv i (F K)) = 0) := by
  rintro ⟨-, h⟩
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  simp [F, pderiv_X] at e0 e1 e2
  apply hv
  have z2 : v 2 = 0 := by
    apply pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
    linear_combination e0 - v 0 ^ 2 * v 1 * h3
  have z0 : v 0 = 0 := by
    apply pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
    linear_combination e1 - v 1 ^ 2 * v 2 * h3
  have z1 : v 1 = 0 := by
    apply pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
    linear_combination e2 - v 2 ^ 2 * v 0 * h3
  funext i
  fin_cases i <;> simp [z0, z1, z2]

end OMA.Aux69806

theorem OMA.solution : type_of% @OMA.S_mo_69806.main := by
  refine ⟨fun K _ _ v hv => OMA.Aux69806.part1 K v hv, ?_⟩
  intro u hu w hw
  rw [OMA.Aux69806.F_eq]
  simp only [OMA.S_mo_69806.interior, List.mem_cons, List.not_mem_nil, or_false] at hu hw
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp [sq, add_mul, mul_add, MvPolynomial.monomial_mul, OMA.Aux69806.mono_add,
      MvPolynomial.coeff_monomial, OMA.Aux69806.mono_inj]
