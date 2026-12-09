import OMAStatements.S_arxiv_1910_11723
import Mathlib

open MvPolynomial OMA.S_arxiv_1910_11723 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  have hsingle : ∀ (i j l : Fin (n - 1)),
      pderiv l (Pi.single (M := fun _ => MvPolynomial (Fin (n - 1)) ℝ) i 1 j) = 0 := by
    intro i j l
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hcomm : ∀ (i j : Fin (n - 1)) (g : MvPolynomial (Fin (n - 1)) ℝ),
      pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
    intro i j g
    have h : ⁅(pderiv i : Derivation ℝ (MvPolynomial (Fin (n - 1)) ℝ) (MvPolynomial (Fin (n - 1)) ℝ)),
        (pderiv j : Derivation ℝ (MvPolynomial (Fin (n - 1)) ℝ) (MvPolynomial (Fin (n - 1)) ℝ))⁆ = 0 := by
      apply MvPolynomial.derivation_ext
      intro l
      rw [Derivation.commutator_apply, pderiv_X, pderiv_X, hsingle, hsingle, sub_self]
      rfl
    have := congrArg (fun D : Derivation ℝ (MvPolynomial (Fin (n - 1)) ℝ) (MvPolynomial (Fin (n - 1)) ℝ) => D g) h
    simp only [Derivation.commutator_apply] at this
    exact sub_eq_zero.1 this
  have hu : ∀ S : Finset (Fin (n - 1)), pderiv α (uSum S) = C (delta α S) := by
    intro S
    unfold uSum delta
    rw [map_sum]
    simp only [pderiv_X, Pi.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  have hE : ∀ g : MvPolynomial (Fin (n - 1)) ℝ,
      pderiv α (Eop k g) = pderiv α g + Eop k (pderiv α g) := by
    intro g
    unfold Eop
    rw [map_sub, map_sum, pderiv_C_mul]
    have : ∀ i : Fin (n - 1), pderiv α (X i * pderiv i g) =
        Pi.single (M := fun _ => MvPolynomial (Fin (n - 1)) ℝ) α 1 i * pderiv i g +
          X i * pderiv i (pderiv α g) := by
      intro i
      rw [pderiv_mul, pderiv_X, hcomm]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
    have h2 : ∑ i : Fin (n - 1), Pi.single (M := fun _ => MvPolynomial (Fin (n - 1)) ℝ) α 1 i *
        pderiv i g = pderiv α g := by
      simp only [Pi.single_apply]
      rw [Finset.sum_eq_single α]
      · simp
      · intro b _ hb
        rw [if_neg hb, zero_mul]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [h2]
    ring
  constructor
  · rw [pderiv_mul, hu, hE]
    ring
  · rw [pderiv_mul, hu]
    ring
