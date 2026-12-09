import OMAStatements.S_mo_487465
import Mathlib

namespace OMA.P_mo_487465

open Polynomial OMA.S_mo_487465

private lemma odd_alt_sq_choose {R : Type} [CommRing R] (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 2),
      (((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * (-1 : R) ^ i = 0 := by
  have hsplit : Finset.range (2 * k + 2) =
      Finset.range (k + 1) ∪ Finset.Ico (k + 1) (2 * k + 2) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (2 * k + 2)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hbij : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 2),
        (((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * (-1 : R) ^ i =
      ∑ i ∈ Finset.range (k + 1),
        -((((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * (-1 : R) ^ i) := by
    refine Finset.sum_nbij' (fun i => 2 * k + 1 - i) (fun i => 2 * k + 1 - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hle : i ≤ 2 * k + 1 := by omega
      rw [Nat.choose_symm hle]
      have hpow : (-1 : R) ^ i = -((-1 : R) ^ (2 * k + 1 - i)) := by
        have h1 : (-1 : R) ^ i * (-1 : R) ^ (2 * k + 1 - i) = -1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, pow_succ, pow_mul]
          norm_num
        have h2 : (-1 : R) ^ (2 * k + 1 - i) * (-1 : R) ^ (2 * k + 1 - i) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : R) ^ i = (-1 : R) ^ i * ((-1 : R) ^ (2 * k + 1 - i) * (-1 : R) ^ (2 * k + 1 - i)) := by
                rw [h2, mul_one]
          _ = ((-1 : R) ^ i * (-1 : R) ^ (2 * k + 1 - i)) * (-1 : R) ^ (2 * k + 1 - i) := by ring
          _ = -((-1 : R) ^ (2 * k + 1 - i)) := by rw [h1]; ring
      rw [hpow]
      ring
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma dvd_P_zero_left {R : Type} [CommRing R] (y₁ y₂ : R) {d : ℕ} (hd : Odd d) :
    X + C y₂ ∣ P 0 d y₁ y₂ := by
  have heq : X + C y₂ = X - C (-y₂) := by simp [sub_eq_add_neg]
  rw [heq, dvd_iff_isRoot, IsRoot]
  unfold P
  rcases hd with ⟨k, rfl⟩
  simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.sub_self, pow_zero,
    mul_one, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  have hterm : ∀ i ∈ Finset.range (2 * k + 2),
      ((((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * y₂ ^ (2 * k + 1 - i)) * (-y₂) ^ i =
      y₂ ^ (2 * k + 1) * ((((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * (-1 : R) ^ i) := by
    intro i hi
    have hle : i ≤ 2 * k + 1 := by
      have := Finset.mem_range.mp hi; omega
    have hneg : (-y₂) ^ i = (-1 : R) ^ i * y₂ ^ i := by
      rw [← mul_pow]; ring_nf
    rw [hneg]
    calc ((((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * y₂ ^ (2 * k + 1 - i)) *
          ((-1 : R) ^ i * y₂ ^ i)
        = (y₂ ^ (2 * k + 1 - i) * y₂ ^ i) *
          ((((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * (-1 : R) ^ i) := by ring
      _ = y₂ ^ (2 * k + 1) *
          ((((2 * k + 1).choose i * (2 * k + 1).choose i : ℕ) : R) * (-1 : R) ^ i) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, odd_alt_sq_choose k, mul_zero]

private lemma P_comm {R : Type} [CommRing R] (d₁ d₂ : ℕ) (y₁ y₂ : R) :
    P d₁ d₂ y₁ y₂ = P d₂ d₁ y₂ y₁ := by
  unfold P
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₁ _ => ?_
  rw [add_comm d₁ d₂, add_comm i₁ i₂]
  congr 1
  congr 1
  push_cast
  ring

end OMA.P_mo_487465

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  refine ⟨OMA.P_mo_487465.dvd_P_zero_left y₁ y₂ hd, ?_⟩
  rw [OMA.P_mo_487465.P_comm]
  exact OMA.P_mo_487465.dvd_P_zero_left y₂ y₁ hd
