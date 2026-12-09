import OMAStatements.S_arxiv_2504_20515
import Mathlib

open Matrix

private lemma skew_dot_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (x : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h1 : ∀ i j, A i j = -A j i := by
    intro i j
    have := congr_fun (congr_fun hA j) i
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have h2 : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    calc
      x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * (A i j * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ j, ∑ i, x i * (A i j * x j) := Finset.sum_comm
      _ = ∑ j, ∑ i, -(x j * (A j i * x i)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [h1 i j]
        ring
      _ = -(∑ j, ∑ i, x j * (A j i * x i)) := by
        simp only [Finset.sum_neg_distrib]
      _ = -(x ⬝ᵥ (A *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515.main := by
  intro n m _hm A hA q p I hI hq hp qdot pdot t u ht hu
  let f : ℝ → ℝ := fun s => OMA.S_arxiv_2504_20515.firstIntegral m A (q s) (p s)
  have hderiv : ∀ s ∈ I, HasDerivWithinAt f 0 I s := by
    intro s hs
    let μ := OMA.S_arxiv_2504_20515.multiplier m A (q s) (p s)
    let dq : Fin n → ℝ := fun i => m⁻¹ * p s i
    let dp : Fin n → ℝ := fun i => (A *ᵥ p s) i + μ * q s i
    have hq_s : ∀ i, HasDerivWithinAt (fun r => q r i) (dq i) I s := qdot s hs
    have hp_s : ∀ i, HasDerivWithinAt (fun r => p r i) (dp i) I s := pdot s hs
    have h_pp_raw : HasDerivWithinAt (fun r => p r ⬝ᵥ p r)
        (∑ i, (dp i * p s i + p s i * dp i)) I s :=
      HasDerivWithinAt.fun_sum fun i _ => (hp_s i).fun_mul (hp_s i)
    have h_pp_val : ∑ i, (dp i * p s i + p s i * dp i) = 0 := by
      have hskew := skew_dot_mulVec A hA (p s)
      have hp_pq : p s ⬝ᵥ q s = 0 := hp s hs
      have hsum : ∑ i, (dp i * p s i + p s i * dp i) =
          2 * (p s ⬝ᵥ (A *ᵥ p s) + μ * (p s ⬝ᵥ q s)) := by
        simp only [dp, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum, hskew, hp_pq]
      ring
    have h_pp : HasDerivWithinAt (fun r => p r ⬝ᵥ p r) 0 I s := by
      rwa [h_pp_val] at h_pp_raw
    have h_Aq : ∀ i, HasDerivWithinAt (fun r => (A *ᵥ q r) i)
        (∑ j, A i j * dq j) I s := fun i => by
      change HasDerivWithinAt (fun r => ∑ j, A i j * q r j) (∑ j, A i j * dq j) I s
      exact HasDerivWithinAt.fun_sum fun j _ => (hq_s j).const_mul (A i j)
    have h_pAq_raw : HasDerivWithinAt (fun r => p r ⬝ᵥ (A *ᵥ q r))
        (∑ i, (dp i * (A *ᵥ q s) i + p s i * ∑ j, A i j * dq j)) I s :=
      HasDerivWithinAt.fun_sum fun i _ => (hp_s i).fun_mul (h_Aq i)
    have h_pAq_val : ∑ i, (dp i * (A *ᵥ q s) i + p s i * ∑ j, A i j * dq j) =
        (A *ᵥ p s) ⬝ᵥ (A *ᵥ q s) := by
      have hskew_q := skew_dot_mulVec A hA (q s)
      have hskew_p := skew_dot_mulVec A hA (p s)
      have h1 : ∑ i, dp i * (A *ᵥ q s) i =
          (A *ᵥ p s) ⬝ᵥ (A *ᵥ q s) + μ * (q s ⬝ᵥ (A *ᵥ q s)) := by
        simp only [dp, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h2 : ∑ i, p s i * ∑ j, A i j * dq j = m⁻¹ * (p s ⬝ᵥ (A *ᵥ p s)) := by
        simp only [dq, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [Finset.sum_add_distrib, h1, h2, hskew_q, hskew_p]
      ring
    have h_pAq : HasDerivWithinAt (fun r => p r ⬝ᵥ (A *ᵥ q r))
        ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) I s := by
      rwa [h_pAq_val] at h_pAq_raw
    have h_mu : HasDerivWithinAt (fun r => OMA.S_arxiv_2504_20515.multiplier m A (q r) (p r))
        ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) I s := by
      have hsub := h_pAq.fun_sub (h_pp.const_mul m⁻¹)
      have hzero : (A *ᵥ p s) ⬝ᵥ (A *ᵥ q s) - m⁻¹ * 0 = (A *ᵥ p s) ⬝ᵥ (A *ᵥ q s) := by ring
      rwa [hzero] at hsub
    have h_Ap : ∀ i, HasDerivWithinAt (fun r => (A *ᵥ p r) i)
        (∑ j, A i j * dp j) I s := fun i => by
      change HasDerivWithinAt (fun r => ∑ j, A i j * p r j) (∑ j, A i j * dp j) I s
      exact HasDerivWithinAt.fun_sum fun j _ => (hp_s j).const_mul (A i j)
    have h_ApAp_raw : HasDerivWithinAt (fun r => (A *ᵥ p r) ⬝ᵥ (A *ᵥ p r))
        (∑ i, ((∑ j, A i j * dp j) * (A *ᵥ p s) i +
          (A *ᵥ p s) i * (∑ j, A i j * dp j))) I s :=
      HasDerivWithinAt.fun_sum fun i _ => (h_Ap i).fun_mul (h_Ap i)
    have h_ApAp_val : ∑ i, ((∑ j, A i j * dp j) * (A *ᵥ p s) i +
          (A *ᵥ p s) i * (∑ j, A i j * dp j)) =
        2 * μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) := by
      have hskew_Ap := skew_dot_mulVec A hA (A *ᵥ p s)
      have hdp : ∀ i, ∑ j, A i j * dp j =
          (A *ᵥ (A *ᵥ p s)) i + μ * (A *ᵥ q s) i := by
        intro i
        change ∑ j, A i j * ((A *ᵥ p s) j + μ * q s j) =
          (∑ j, A i j * (A *ᵥ p s) j) + μ * ∑ j, A i j * q s j
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hsplit : ∑ i, (∑ j, A i j * dp j) * (A *ᵥ p s) i =
          (A *ᵥ p s) ⬝ᵥ (A *ᵥ (A *ᵥ p s)) + μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) := by
        simp only [hdp, add_mul, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      have hdouble : ∑ i, ((∑ j, A i j * dp j) * (A *ᵥ p s) i +
            (A *ᵥ p s) i * (∑ j, A i j * dp j)) =
          2 * ∑ i, (∑ j, A i j * dp j) * (A *ᵥ p s) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hdouble, hsplit, hskew_Ap]
      ring
    have h_ApAp : HasDerivWithinAt (fun r => (A *ᵥ p r) ⬝ᵥ (A *ᵥ p r))
        (2 * μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s))) I s := by
      rwa [h_ApAp_val] at h_ApAp_raw
    have h_mu2 : HasDerivWithinAt
        (fun r => (OMA.S_arxiv_2504_20515.multiplier m A (q r) (p r)) ^ 2)
        (2 * μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s))) I s := by
      have hpow := h_mu.fun_pow 2
      have hring : ((2 : ℕ) : ℝ) * μ ^ (2 - 1) * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) =
          2 * μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) := by norm_num
      rwa [hring] at hpow
    have h_f := h_ApAp.fun_sub h_mu2
    have hzero : 2 * μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) -
        2 * μ * ((A *ᵥ p s) ⬝ᵥ (A *ᵥ q s)) = 0 := by ring
    rwa [hzero] at h_f
  have hle := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := (0 : ℝ))
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    (fun s hs => by simpa using (hderiv s hs).hasFDerivWithinAt)
    (fun _ _ => by simp) ht hu
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  first | exact hle | exact hle.symm
