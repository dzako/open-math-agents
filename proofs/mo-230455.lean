import OMAStatements.S_mo_230455
import Mathlib

open Matrix Finset
open scoped BigOperators ComplexConjugate

namespace OMA.Mo230455

private lemma frobeniusSq_eq_sum_normSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    OMA.S_mo_230455.frobeniusSq A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [OMA.S_mo_230455.frobeniusSq, Complex.normSq_eq_norm_sq]

private lemma ofReal_frobeniusSq_eq_trace_conjTranspose_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (OMA.S_mo_230455.frobeniusSq A : ℂ) = Matrix.trace (Aᴴ * A) := by
  rw [frobeniusSq_eq_sum_normSq]
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, Matrix.trace, Matrix.diag, mul_apply,
    conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm, starRingEnd_apply]

private lemma ofReal_frobeniusSq_eq_trace_mul_conjTranspose {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (OMA.S_mo_230455.frobeniusSq A : ℂ) = Matrix.trace (A * Aᴴ) := by
  rw [frobeniusSq_eq_sum_normSq]
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, Matrix.trace, Matrix.diag, mul_apply,
    conjTranspose_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [starRingEnd_apply]

private lemma frobeniusSq_mul_unitary_left {n : ℕ}
    (U A : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    OMA.S_mo_230455.frobeniusSq (U * A) = OMA.S_mo_230455.frobeniusSq A := by
  apply Complex.ofReal_injective
  rw [ofReal_frobeniusSq_eq_trace_conjTranspose_mul, ofReal_frobeniusSq_eq_trace_conjTranspose_mul]
  have h : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc (U * A)ᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
  rw [h]

private lemma frobeniusSq_mul_unitary_right {n : ℕ}
    (A V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) :
    OMA.S_mo_230455.frobeniusSq (A * Vᴴ) = OMA.S_mo_230455.frobeniusSq A := by
  apply Complex.ofReal_injective
  rw [ofReal_frobeniusSq_eq_trace_mul_conjTranspose, ofReal_frobeniusSq_eq_trace_mul_conjTranspose]
  have h : (A * Vᴴ) * (A * Vᴴ)ᴴ = A * Aᴴ := by
    calc (A * Vᴴ) * (A * Vᴴ)ᴴ = A * (Vᴴ * V) * Aᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hV, Matrix.mul_one]
  rw [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7f562a39709bab0df3141a8f0a91ac3f126eed0/proofs/mo-42902.R1.H1.lean#L80-L103 (via LTS Wiki)
private lemma unitary_normSq_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) :
    (of fun i j => Complex.normSq (W i j)) ∈ doublyStochastic ℝ n := by
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => Complex.normSq_nonneg (W i j), ?_, ?_⟩
  · intro i
    apply Complex.ofReal_injective
    simp only [of_apply, Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
    have h := congrArg (fun C : Matrix n n ℂ => C i i) hW1
    simpa only [mul_apply, conjTranspose_apply, starRingEnd_apply, one_apply_eq] using h
  · intro j
    apply Complex.ofReal_injective
    simp only [of_apply, Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
    have h := congrArg (fun C : Matrix n n ℂ => C j j) hW2
    calc ∑ i, W i j * conj (W i j)
        = ∑ i, (Wᴴ) j i * W i j := by
          refine sum_congr rfl fun i _ => ?_
          rw [conjTranspose_apply, starRingEnd_apply, mul_comm]
      _ = (Wᴴ * W) j j := rfl
      _ = 1 := by rw [h, one_apply_eq]

end OMA.Mo230455

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  let W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V
  have hW1 : W * Wᴴ = 1 := by
    calc W * Wᴴ = Uᴴ * (V * Vᴴ) * U := by
          simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hV.2, Matrix.mul_one]
      _ = 1 := hU.1
  have hW2 : Wᴴ * W = 1 := by
    calc Wᴴ * W = Vᴴ * (U * Uᴴ) * V := by
          simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hU.2, Matrix.mul_one]
      _ = 1 := hV.1
  have hFrob :
      OMA.S_mo_230455.frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) =
        ∑ i, ∑ j, Complex.normSq (W i j) * ‖lams i - ν j‖^2 := by
    have hmat : U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ =
        U * (diagonal lams * W - W * diagonal ν) * Vᴴ := by
      calc U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ
          = U * diagonal lams * (Uᴴ * V) * Vᴴ - U * (Uᴴ * V) * diagonal ν * Vᴴ := by
            simp only [Matrix.mul_assoc, hV.2, Matrix.mul_one]
            congr 1
            rw [← Matrix.mul_assoc U Uᴴ, hU.2, Matrix.one_mul]
        _ = U * (diagonal lams * W - W * diagonal ν) * Vᴴ := by
            simp only [W, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmat, OMA.Mo230455.frobeniusSq_mul_unitary_right _ V hV.1,
      OMA.Mo230455.frobeniusSq_mul_unitary_left _ _ hU.1]
    simp only [OMA.S_mo_230455.frobeniusSq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hij : (diagonal lams * W - W * diagonal ν) i j = (lams i - ν j) * W i j := by
      simp [Matrix.sub_apply, mul_apply, diagonal_apply, sub_mul, mul_comm]
    rw [hij, norm_mul, mul_pow, Complex.normSq_eq_norm_sq, mul_comm]
  have hDS : (of fun i j => Complex.normSq (W i j)) ∈ doublyStochastic ℝ (Fin n) :=
    OMA.Mo230455.unitary_normSq_doublyStochastic W hW1 hW2
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hDS
  obtain ⟨π, _, hπ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i, ‖lams i - ν (σ i)‖^2) Finset.univ_nonempty
  refine ⟨π, ?_⟩
  rw [hFrob]
  have hW_entry : ∀ i j, Complex.normSq (W i j) =
      ∑ σ : Equiv.Perm (Fin n), w σ * (σ.permMatrix ℝ i j) := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hw_eq
    simpa [of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h.symm
  calc ∑ i, ‖lams i - ν (π i)‖^2
      = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ‖lams i - ν (π i)‖^2 := by
        rw [← sum_mul, hw_sum, one_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ‖lams i - ν (σ i)‖^2 := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hπ σ (mem_univ σ)) (hw_nonneg σ)
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ i, w σ * ∑ j, σ.permMatrix ℝ i j * ‖lams i - ν j‖^2 := by
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        congr 1
        have hmv : (σ.permMatrix ℝ *ᵥ (fun j => ‖lams i - ν j‖^2)) i = ‖lams i - ν (σ i)‖^2 := by
          rw [permMatrix_mulVec]
          rfl
        simpa [mulVec, dotProduct] using hmv.symm
    _ = ∑ i, ∑ j, Complex.normSq (W i j) * ‖lams i - ν j‖^2 := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp only [hW_entry, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
