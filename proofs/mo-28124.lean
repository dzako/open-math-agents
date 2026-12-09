import OMAStatements.S_mo_28124
import Mathlib

namespace OMA.P_mo_28124
open Finset Complex

theorem key2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℂ) :
    ∑ A ∈ s.powerset, (A.card : ℂ) * ((∏ i ∈ A, f i) * ∏ i ∈ s \ A, g i) =
      ∑ k ∈ s, f k * ∏ j ∈ s.erase k, (f j + g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 : ∀ A ∈ s.powerset, (A.card : ℂ) * ((∏ i ∈ A, f i) * ∏ i ∈ insert a s \ A, g i) =
        g a * ((A.card : ℂ) * ((∏ i ∈ A, f i) * ∏ i ∈ s \ A, g i)) := by
      intro A hA
      have haA : a ∉ A := fun h => ha (mem_powerset.mp hA h)
      rw [Finset.insert_sdiff_of_notMem _ haA, prod_insert (fun h => ha (mem_sdiff.mp h).1)]
      ring
    have h2 : ∀ A ∈ s.powerset, ((insert a A).card : ℂ) *
        ((∏ i ∈ insert a A, f i) * ∏ i ∈ insert a s \ insert a A, g i) =
        f a * ((A.card : ℂ) * ((∏ i ∈ A, f i) * ∏ i ∈ s \ A, g i)) +
          f a * ((∏ i ∈ A, f i) * ∏ i ∈ s \ A, g i) := by
      intro A hA
      have haA : a ∉ A := fun h => ha (mem_powerset.mp hA h)
      rw [card_insert_of_notMem haA, prod_insert haA, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem ha]
      push_cast; ring
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ih,
      ← prod_add]
    rw [sum_insert ha, erase_insert ha]
    have h3 : ∀ k ∈ s, f k * ∏ j ∈ (insert a s).erase k, (f j + g j) =
        (f a + g a) * (f k * ∏ j ∈ s.erase k, (f j + g j)) := by
      intro k hk
      have hka : a ≠ k := fun h => ha (h ▸ hk)
      rw [erase_insert_of_ne hka, prod_insert (fun h => ha (mem_erase.mp h).2)]
      ring
    rw [sum_congr rfl h3, ← mul_sum]
    ring

theorem reI (j : ℕ) : (I ^ j).re = if Even j then (-1 : ℝ) ^ (j / 2) else 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [if_pos (even_two_mul k), pow_mul, I_sq, show 2 * k / 2 = k by omega]
    have : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]
  · rw [if_neg (by simp [Nat.even_add_one]), pow_succ, pow_mul, I_sq]
    have : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [this, re_ofReal_mul]
    simp

theorem imI (j : ℕ) : (I ^ j).im = if Odd j then (-1 : ℝ) ^ ((j - 1) / 2) else 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [if_neg (by simp), pow_mul, I_sq]
    have : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_im]
  · rw [if_pos (odd_two_mul_add_one k), pow_succ, pow_mul, I_sq,
      show (2 * k + 1 - 1) / 2 = k by omega]
    have : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [this, im_ofReal_mul]
    simp

variable {m : ℕ} (θ : Fin m → ℝ)

noncomputable def W (A : Finset (Fin m)) : ℝ :=
  (∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ univ \ A, Real.cos (θ i)

theorem regroup (h : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), h j * OMA.S_mo_28124.e θ j = ∑ A ∈ (univ : Finset (Fin m)).powerset, h A.card * W θ A := by
  rw [Finset.sum_powerset, card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  unfold OMA.S_mo_28124.e
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [(mem_powersetCard.mp hA).2]
  rfl

theorem termZ (A : Finset (Fin m)) :
    (∏ i ∈ A, (I * (Real.sin (θ i) : ℂ))) * ∏ i ∈ univ \ A, (Real.cos (θ i) : ℂ) =
      I ^ A.card * (W θ A : ℂ) := by
  rw [prod_mul_distrib, prod_const, W]
  push_cast
  ring

theorem Zeq : ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card * (W θ A : ℂ) =
    Complex.exp ((∑ i, θ i : ℝ) * I) := by
  have hp := Finset.prod_add (fun i => I * (Real.sin (θ i) : ℂ)) (fun i => (Real.cos (θ i) : ℂ)) univ
  simp only [termZ] at hp
  rw [← hp]
  push_cast
  rw [sum_mul, Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  ring

theorem Z2eq : ∑ A ∈ (univ : Finset (Fin m)).powerset, (A.card : ℂ) * (I ^ A.card * (W θ A : ℂ)) =
    ∑ k, I * (Real.sin (θ k) : ℂ) *
      ∏ j ∈ univ.erase k, (I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) := by
  rw [← key2]
  apply sum_congr rfl
  intro A _
  rw [termZ]

end OMA.P_mo_28124

open Finset Complex OMA.S_mo_28124 OMA.P_mo_28124 in
theorem OMA.solution : type_of% @OMA.S_mo_28124.main := by
  intro m θ
  set Z := ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card * (W θ A : ℂ) with hZ
  set Z2 := ∑ A ∈ (univ : Finset (Fin m)).powerset, (A.card : ℂ) * (I ^ A.card * (W θ A : ℂ)) with hZ2
  have reZ : Z.re = ∑ A ∈ (univ : Finset (Fin m)).powerset, (I ^ A.card).re * W θ A := by
    rw [hZ, re_sum]; apply sum_congr rfl; intro A _; rw [re_mul_ofReal]
  have imZ : Z.im = ∑ A ∈ (univ : Finset (Fin m)).powerset, (I ^ A.card).im * W θ A := by
    rw [hZ, im_sum]; apply sum_congr rfl; intro A _; rw [im_mul_ofReal]
  have reZ2 : Z2.re = ∑ A ∈ (univ : Finset (Fin m)).powerset, ((A.card : ℝ) * (I ^ A.card).re) * W θ A := by
    rw [hZ2, re_sum]; apply sum_congr rfl; intro A _
    rw [← mul_assoc, show ((A.card : ℂ) * I ^ A.card) = ((A.card : ℝ) : ℂ) * I ^ A.card by push_cast; rfl,
      re_mul_ofReal, re_ofReal_mul]
  have imZ2 : Z2.im = ∑ A ∈ (univ : Finset (Fin m)).powerset, ((A.card : ℝ) * (I ^ A.card).im) * W θ A := by
    rw [hZ2, im_sum]; apply sum_congr rfl; intro A _
    rw [← mul_assoc, show ((A.card : ℂ) * I ^ A.card) = ((A.card : ℝ) : ℂ) * I ^ A.card by push_cast; rfl,
      im_mul_ofReal, im_ofReal_mul]
  have hf0 : f0 θ = Z.re := by
    rw [reZ, ← regroup θ (fun j => (I ^ j).re)]
    unfold f0
    apply sum_congr rfl; intro j _
    rw [reI]; split_ifs <;> ring
  have hf1 : f1 θ = Z.im := by
    rw [imZ, ← regroup θ (fun j => (I ^ j).im)]
    unfold f1
    apply sum_congr rfl; intro j _
    rw [imI]; split_ifs <;> ring
  have hf2 : f2 θ = -Z2.re := by
    rw [reZ2, ← regroup θ (fun j => (j : ℝ) * (I ^ j).re), ← sum_neg_distrib]
    unfold f2
    apply sum_congr rfl; intro j _
    rw [reI]
    by_cases hj : Even j
    · by_cases h2 : 2 ≤ j
      · rw [if_pos ⟨hj, h2⟩, if_pos hj]
        obtain ⟨k, hk⟩ := hj
        have e1 : (j - 2) / 2 = k - 1 := by omega
        have e2 : j / 2 = (k - 1) + 1 := by omega
        rw [e1, e2, pow_succ]; ring
      · have : j = 0 := by obtain ⟨k, hk⟩ := hj; omega
        subst this; simp
    · rw [if_neg (fun h => hj h.1), if_neg hj]; ring
  have hf3 : f3 θ = Z.im - Z2.im := by
    have hd : Z.im - Z2.im = ∑ j ∈ range (m + 1), ((I ^ j).im - (j : ℝ) * (I ^ j).im) * e θ j := by
      rw [imZ, imZ2, regroup θ (fun j => (I ^ j).im - (j : ℝ) * (I ^ j).im), ← sum_sub_distrib]
      apply sum_congr rfl; intro A _; ring
    rw [hd]
    · unfold f3
      apply sum_congr rfl; intro j _
      rw [imI]
      by_cases hj : Odd j
      · by_cases h3 : 3 ≤ j
        · rw [if_pos ⟨hj, h3⟩, if_pos hj]
          obtain ⟨k, hk⟩ := hj
          have e1 : (j - 3) / 2 = k - 1 := by omega
          have e2 : (j - 1) / 2 = (k - 1) + 1 := by omega
          rw [e1, e2, pow_succ]; ring
        · have : j = 1 := by obtain ⟨k, hk⟩ := hj; omega
          subst this; simp
      · rw [if_neg (fun h => hj h.1), if_neg hj]; ring
  have hZe : Z = Complex.exp ((∑ i, θ i : ℝ) * I) := Zeq θ
  refine ⟨?_, ?_, ?_⟩
  · rw [hf0, hZe, exp_ofReal_mul_I_re]
  · rw [hf1, hZe, exp_ofReal_mul_I_im]
  · intro hpi
    have hZ2e : Z2 = ∑ k, (-(Real.sin (θ k) : ℂ) ^ 2 - I * ((Real.sin (θ k) : ℂ) * Real.cos (θ k))) := by
      rw [hZ2, Z2eq]
      apply sum_congr rfl
      intro k _
      have hp : ∏ j ∈ univ.erase k, (I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) =
          -((Real.cos (θ k) : ℂ) - I * Real.sin (θ k)) := by
        have h1 : ∀ j ∈ univ.erase k, (I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) =
            Complex.exp ((θ j : ℂ) * I) := by
          intro j _
          rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring
        rw [prod_congr rfl h1, ← Complex.exp_sum, ← sum_mul]
        have hs : ∑ j ∈ univ.erase k, (θ j : ℂ) = (Real.pi : ℂ) - θ k := by
          have := Finset.add_sum_erase (univ : Finset (Fin m)) θ (mem_univ k)
          rw [hpi] at this
          have hr : ∑ j ∈ univ.erase k, θ j = Real.pi - θ k := by linarith
          rw [← ofReal_sum, hr]
          push_cast
          ring
        rw [hs, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_mul_I,
          ← ofReal_cos, ← ofReal_sin]
        have hc : (Real.cos (θ k) : ℂ) + (Real.sin (θ k) : ℂ) * I ≠ 0 := by
          rw [ofReal_cos, ofReal_sin, ← Complex.exp_mul_I]; exact Complex.exp_ne_zero _
        field_simp
        have hsc : (Real.sin (θ k) : ℂ) ^ 2 + (Real.cos (θ k) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.sin_sq_add_cos_sq (θ k)
        linear_combination hsc - (Real.sin (θ k) : ℂ) ^ 2 * I_sq
      rw [hp]
      ring_nf
      rw [I_sq]
      ring
    have hZpi : Z = -1 := by
      rw [hZe, hpi, Complex.exp_pi_mul_I]
    constructor
    · rw [hf2, hZ2e, re_sum]
      rw [← sum_neg_distrib]
      apply sum_congr rfl; intro k _
      simp [sq, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
    · rw [hf3, hZ2e, hZpi, im_sum]
      rw [mul_sum]
      simp only [neg_im, one_im, neg_zero, zero_sub, ← sum_neg_distrib]
      apply sum_congr rfl; intro k _
      rw [Real.sin_two_mul]
      simp [sq, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
      ring
