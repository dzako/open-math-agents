import OMAStatements.S_mo_459632
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- Credit: @nithinlw
-- Original evaluation-based proof of OMA.S_mo_459632.main:
-- Any symmetric factor of degree 1 has the form b + a*(x + y + z) with a ≠ 0;
-- evaluating at (-b/a, 0, 0) forces b = 0, and evaluating at (1, 1, -2) gives 0 = -6.

namespace OMA.Proof_mo_459632

open MvPolynomial
open OMA.S_mo_459632

private lemma target_eq : s3 - s21 + s111 = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
  dsimp only [s3, s21, s111]; ring

private lemma target_totalDegree :
    (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree = 3 := by
  apply le_antisymm
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X_pow]
    · rw [totalDegree_X_pow]
    · rw [totalDegree_X_pow]
  · have hmem : Finsupp.single (0 : Fin 3) 3 ∈
        (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).support := by
      rw [mem_support_iff]
      have h01 : (Finsupp.single (1 : Fin 3) 3) ≠ Finsupp.single 0 3 := by
        intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
      have h02 : (Finsupp.single (2 : Fin 3) 3) ≠ Finsupp.single 0 3 := by
        intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp at this
      simp only [coeff_add, X_pow_eq_monomial, coeff_monomial, ↓reduceIte, if_neg h01, if_neg h02]
      norm_num
    have hle := le_totalDegree hmem
    simpa using hle

private lemma finsupp_sum_fin3 (m : Fin 3 →₀ ℕ) :
    m.sum (fun _ k => k) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

private lemma symm_deg_one_form {f : MvPolynomial (Fin 3) ℚ} (hsym : f.IsSymmetric)
    (hdeg : f.totalDegree = 1) :
    ∃ a b : ℚ, a ≠ 0 ∧ f = C b + C a * (X 0 + X 1 + X 2) := by
  let a : ℚ := coeff (Finsupp.single 0 1) f
  let b : ℚ := coeff 0 f
  have hcoeff_eq : ∀ i : Fin 3, coeff (Finsupp.single i 1) f = a := by
    intro i
    have h1 := coeff_rename_mapDomain (Equiv.swap (0 : Fin 3) i) (Equiv.swap 0 i).injective
      f (Finsupp.single 0 1)
    rw [hsym (Equiv.swap 0 i), Finsupp.mapDomain_single, Equiv.swap_apply_left] at h1
    exact h1
  have hfeq : f = C b + C a * (X 0 + X 1 + X 2) := by
    ext m
    have hrhs : coeff m (C b + C a * (X 0 + X 1 + X 2)) =
        (if 0 = m then b else 0) +
        a * ((if Finsupp.single 0 1 = m then 1 else 0) +
             (if Finsupp.single 1 1 = m then 1 else 0) +
             (if Finsupp.single 2 1 = m then 1 else 0)) := by
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rw [hrhs]
    by_cases hgt : 1 < m 0 + m 1 + m 2
    · have hl : coeff m f = 0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        rw [hdeg]
        change 1 < m.sum (fun _ k => k)
        rw [finsupp_sum_fin3]; exact hgt
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ m := by
        intro h; rw [← h] at hgt; simp at hgt
      have hne_s : ∀ i : Fin 3, Finsupp.single i 1 ≠ m := by
        intro i h; rw [← h] at hgt; fin_cases i <;> simp at hgt
      rw [hl, if_neg hne0, if_neg (hne_s 0), if_neg (hne_s 1), if_neg (hne_s 2)]
      ring
    · have hm_le : m 0 + m 1 + m 2 ≤ 1 := by omega
      have hcase : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 := by
        by_cases h0 : m 0 = 1
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · by_cases h1 : m 1 = 1
          · right; right; left; ext i; fin_cases i <;> simp <;> omega
          · by_cases h2 : m 2 = 1
            · right; right; right; ext i; fin_cases i <;> simp <;> omega
            · left; ext i; fin_cases i <;> simp <;> omega
      rcases hcase with rfl | rfl | rfl | rfl
      · have hs : ∀ i : Fin 3, Finsupp.single i 1 ≠ (0 : Fin 3 →₀ ℕ) := fun i h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g i) h; simp at this
        rw [if_pos rfl, if_neg (hs 0), if_neg (hs 1), if_neg (hs 2)]
        simp [b]
      · have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 0) h; simp at this
        have h1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 0) h; simp at this
        have h2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 0 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 0) h; simp at this
        rw [if_neg h0, if_pos rfl, if_neg h1, if_neg h2, hcoeff_eq 0]; ring
      · have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 1) h; simp at this
        have h1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 1) h; simp at this
        have h2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 1) h; simp at this
        rw [if_neg h0, if_neg h1, if_pos rfl, if_neg h2, hcoeff_eq 1]; ring
      · have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h; simp at this
        have h1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h; simp at this
        have h2 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h => by
          have := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h; simp at this
        rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl, hcoeff_eq 2]; ring
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero, zero_mul, add_zero] at hfeq
    rw [hfeq, totalDegree_C] at hdeg
    omega
  exact ⟨a, b, ha, hfeq⟩

private lemma no_deg_one_symm_factor {f g : MvPolynomial (Fin 3) ℚ}
    (hsym : f.IsSymmetric) (hdeg : f.totalDegree = 1)
    (hprod : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) : False := by
  rcases symm_deg_one_form hsym hdeg with ⟨a, b, ha, rfl⟩
  have hev1 := congrArg (eval ![-b / a, (0 : ℚ), 0]) hprod
  simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev1
  have hzero1 : b + a * (-b / a + 0 + 0) = 0 := by
    rw [add_zero, add_zero, mul_div_cancel₀ (-b) ha]; ring
  rw [hzero1, zero_mul] at hev1
  have hb : b = 0 := by
    have hcube : (-b / a) ^ 3 = 0 := by linarith
    have hdiv : -b / a = 0 := by
      have h1 : (-b / a) * ((-b / a) * (-b / a)) = 0 := by
        calc (-b / a) * ((-b / a) * (-b / a)) = (-b / a) ^ 3 := by ring
          _ = 0 := hcube
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · rcases mul_eq_zero.mp h with h | h <;> exact h
    have : -b = 0 := (div_eq_zero_iff.mp hdiv).resolve_right ha
    linarith
  subst hb
  have hev2 := congrArg (eval ![(1 : ℚ), 1, -2]) hprod
  simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev2
  norm_num at hev2

end OMA.Proof_mo_459632

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf hg hfg
  rw [OMA.Proof_mo_459632.target_eq] at hfg
  have hne : f * g ≠ 0 := by
    intro h0
    rw [h0] at hfg
    have := congrArg MvPolynomial.totalDegree hfg
    rw [MvPolynomial.totalDegree_zero, OMA.Proof_mo_459632.target_totalDegree] at this
    omega
  have hsum : f.totalDegree + g.totalDegree = 3 := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    rw [← h1, hfg, OMA.Proof_mo_459632.target_totalDegree]
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hf0, hg0⟩
  have hcase : f.totalDegree = 1 ∨ g.totalDegree = 1 := by omega
  rcases hcase with hf1 | hg1
  · exact OMA.Proof_mo_459632.no_deg_one_symm_factor hf hf1 hfg
  · exact OMA.Proof_mo_459632.no_deg_one_symm_factor hg hg1 (mul_comm g f ▸ hfg)
