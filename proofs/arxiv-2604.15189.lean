import OMAStatements.S_arxiv_2604_15189
import Mathlib

namespace OMA.P_arxiv_2604_15189

open OMA.S_arxiv_2604_15189

theorem coord_le {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (m : Fin n →₀ ℕ)
    (h : m ∈ Q.support) (i : Fin n) : m i ≤ Q.totalDegree := by
  have h1 : m i ≤ m.degree := Finsupp.le_degree i m
  have h2 : m.degree = m.sum (fun _ e => e) := by
    rw [Finsupp.degree_apply]
    rfl
  have h3 := MvPolynomial.le_totalDegree h
  omega

theorem card_support_le {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ n := by
  have hcard : (Fintype.piFinset (fun _ : Fin n => Finset.range (Q.totalDegree + 1))).card
      = (Q.totalDegree + 1) ^ n := by
    rw [Fintype.card_piFinset]
    simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun m : Fin n →₀ ℕ => (⇑m : Fin n → ℕ))
  · intro m hm
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := coord_le Q m hm i
    omega
  · intro a _ b _ hab
    exact DFunLike.coe_injective hab

theorem term_le {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (τ : ℝ)
    (hc : ∀ m ∈ Q.support, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp τ)
    (m : Fin n →₀ ℕ) (hm : m ∈ Q.support) :
    ((Q.coeff m : ℤ) : ℝ) ^ 2 /
      (Nat.multinomial Finset.univ
        (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i)) : ℝ)
      ≤ Real.exp τ ^ 2 := by
  have hM : (1 : ℝ) ≤ (Nat.multinomial Finset.univ
        (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i)) : ℝ) := by
    exact_mod_cast Nat.multinomial_pos _ _
  have hsq : ((Q.coeff m : ℤ) : ℝ) ^ 2 ≤ Real.exp τ ^ 2 := by
    have := hc m hm
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc _ ≤ ((Q.coeff m : ℤ) : ℝ) ^ 2 := div_le_self (sq_nonneg _) hM
    _ ≤ _ := hsq

theorem normSq_le {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (δ τ : ℝ)
    (hδ : 2 ≤ δ) (hd : (Q.totalDegree : ℝ) ≤ δ)
    (hc : ∀ m ∈ Q.support, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp τ) :
    projectiveNormSq Q ≤ (Real.exp τ * δ ^ n) ^ 2 := by
  unfold projectiveNormSq
  have h1 := Finset.sum_le_card_nsmul Q.support _ (Real.exp τ ^ 2)
    (fun m hm => term_le Q τ hc m hm)
  refine h1.trans ?_
  rw [nsmul_eq_mul]
  have hc2 : (Q.support.card : ℝ) ≤ ((Q.totalDegree : ℝ) + 1) ^ n := by
    exact_mod_cast card_support_le Q
  have hb : ((Q.totalDegree : ℝ) + 1) ≤ δ ^ 2 := by nlinarith
  have hb2 : ((Q.totalDegree : ℝ) + 1) ^ n ≤ (δ ^ 2) ^ n :=
    pow_le_pow_left₀ (by positivity) hb n
  have he : 0 ≤ Real.exp τ ^ 2 := by positivity
  calc (Q.support.card : ℝ) * Real.exp τ ^ 2 ≤ (δ ^ 2) ^ n * Real.exp τ ^ 2 :=
        mul_le_mul_of_nonneg_right (hc2.trans hb2) he
    _ = (Real.exp τ * δ ^ n) ^ 2 := by ring

theorem solution_main : type_of% @OMA.S_arxiv_2604_15189.main := by
  intro n Q δ τ _ hδ hτ hd hc
  have hδpos : 0 < δ := by linarith
  have hB : 0 < Real.exp τ * δ ^ n := by positivity
  have hs : Real.sqrt (projectiveNormSq Q) ≤ Real.exp τ * δ ^ n := by
    calc Real.sqrt (projectiveNormSq Q) ≤ Real.sqrt ((Real.exp τ * δ ^ n) ^ 2) :=
          Real.sqrt_le_sqrt (normSq_le Q δ τ hδ hd hc)
      _ = Real.exp τ * δ ^ n := Real.sqrt_sq hB.le
  have hlogB : Real.log (Real.exp τ * δ ^ n) = τ + n * Real.log δ := by
    rw [Real.log_mul (Real.exp_pos τ).ne' (pow_pos hδpos n).ne', Real.log_exp,
      Real.log_pow]
  rw [← hlogB]
  rcases (Real.sqrt_nonneg (projectiveNormSq Q)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg (by linarith)
    rw [hlogB]
    have : (0 : ℝ) ≤ n * Real.log δ := by positivity
    linarith
  · exact Real.log_le_log hpos hs

end OMA.P_arxiv_2604_15189

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main :=
  OMA.P_arxiv_2604_15189.solution_main
