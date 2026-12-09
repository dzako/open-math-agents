import OMAStatements.S_mo_333323
import Mathlib

open MvPolynomial

namespace OMA.S_mo_333323.Pf

/-- Exponents allowed in the monomial semigroup: total degree divisible by 4, not (2,2). -/
def P (m : Fin 2 →₀ ℕ) : Prop := 4 ∣ m 0 + m 1 ∧ ¬ (m 0 = 2 ∧ m 1 = 2)

theorem P_add {m n : Fin 2 →₀ ℕ} (hm : P m) (hn : P n) : P (m + n) := by
  unfold P at *
  simp only [Finsupp.add_apply]
  omega

theorem P_zero : P 0 := by unfold P; simp

noncomputable def S : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ) where
  carrier := {p | ∀ m ∈ p.support, P m}
  mul_mem' := by
    intro a b ha hb m hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hm)
    exact P_add (ha x hx) (hb y hy)
  add_mem' := by
    intro a b ha hb m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact ha m h
    · exact hb m h
  algebraMap_mem' := by
    intro c m hm
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply] at hm
    have := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    subst this
    exact P_zero

theorem mono_mem (m : Fin 2 →₀ ℕ) (hm : P m) : monomial m (1 : ℂ) ∈ S := by
  intro n hn
  have := MvPolynomial.support_monomial_subset hn
  rw [Finset.mem_singleton] at this
  subst this
  exact hm

theorem R_le_S : OMA.S_mo_333323.R ≤ S := by
  unfold OMA.S_mo_333323.R
  rw [Algebra.adjoin_le_iff]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [X_pow_eq_monomial]
    exact mono_mem _ (by unfold P; simp)
  · rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    exact mono_mem (Finsupp.single 0 3 + Finsupp.single 1 1) (by unfold P; simp)
  · rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    exact mono_mem (Finsupp.single 0 1 + Finsupp.single 1 3) (by unfold P; simp)
  · rw [X_pow_eq_monomial]
    exact mono_mem _ (by unfold P; simp)

theorem not_mem : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∉ S := by
  intro h
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul] at h
  have hm : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2) ∈
      (monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2) (1 : ℂ)).support := by
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero]
    exact Finset.mem_singleton_self _
  have := h _ hm
  unfold P at this
  simp at this

end OMA.S_mo_333323.Pf

open OMA.S_mo_333323 OMA.S_mo_333323.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have g1 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R := by
    unfold OMA.S_mo_333323.R
    apply Algebra.subset_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  have g2 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R := by
    unfold OMA.S_mo_333323.R
    apply Algebra.subset_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, pow_mem g1 2, ?_, (X 0 * X 1 ^ 3) ^ 2, pow_mem g2 2, by ring⟩
  rintro ⟨h, hR, hEq⟩
  have hx : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero 0)
  have : h = X 0 ^ 2 * X 1 ^ 2 := by
    apply mul_left_cancel₀ hx
    rw [← hEq]; ring
  subst this
  exact not_mem (R_le_S hR)
