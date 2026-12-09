import OMAStatements.S_mo_465877
import Mathlib

-- MathOverflow 465877. Over a finite set S of primes containing every prime factor of the
-- a_i, K(a_i, a_j) = Σ_{p ∈ S} v_p(a_i) v_p(a_j) (the extra primes contribute 0), so
-- Σ_{i,j} c_i c_j K(a_i, a_j) = Σ_{p ∈ S} (Σ_i c_i v_p(a_i))² ≥ 0.

namespace OMA.Proof_mo_465877

open OMA.S_mo_465877 Finset

lemma K_ext (a b : ℕ) (S : Finset ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hS : a.primeFactors ⊆ S) :
    (K a b : ℝ) = ∑ p ∈ S, (a.factorization p : ℝ) * (b.factorization p : ℝ) := by
  unfold K
  push_cast
  apply Finset.sum_subset
  · intro p hp
    apply hS
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans (Nat.gcd_dvd_left a b), ha⟩
  · intro p _ hp
    rw [Nat.mem_primeFactors] at hp
    by_cases hpr : p.Prime
    · by_cases hpa : p ∣ a
      · have hpb : ¬ p ∣ b := fun hpb =>
          hp ⟨hpr, Nat.dvd_gcd hpa hpb, Nat.gcd_ne_zero_left ha⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hpb]
        simp
      · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
        simp
    · rw [Nat.factorization_eq_zero_of_not_prime a hpr]
      simp

theorem main_proof : ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 1 ≤ a i) → ∀ c : Fin n → ℝ,
    0 ≤ ∑ i, ∑ j, c i * c j * (K (a i) (a j) : ℝ) := by
  intro n a ha c
  set S : Finset ℕ := Finset.univ.biUnion (fun i => (a i).primeFactors) with hS
  have hK : ∀ i j, (K (a i) (a j) : ℝ) =
      ∑ p ∈ S, ((a i).factorization p : ℝ) * ((a j).factorization p : ℝ) := fun i j =>
    K_ext (a i) (a j) S (by have := ha i; omega) (by have := ha j; omega)
      (fun p hp => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)
  simp_rw [hK]
  have : ∑ i, ∑ j, c i * c j *
      ∑ p ∈ S, ((a i).factorization p : ℝ) * ((a j).factorization p : ℝ) =
      ∑ p ∈ S, (∑ i, c i * ((a i).factorization p : ℝ)) *
        (∑ j, c j * ((a j).factorization p : ℝ)) := by
    set f : Fin n → ℕ → ℝ := fun i p => ((a i).factorization p : ℝ) with hf
    calc ∑ i, ∑ j, c i * c j * ∑ p ∈ S, f i p * f j p
        = ∑ i, ∑ j, ∑ p ∈ S, c i * c j * (f i p * f j p) := by simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ p ∈ S, ∑ j, c i * c j * (f i p * f j p) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p ∈ S, ∑ i, ∑ j, c i * c j * (f i p * f j p) := Finset.sum_comm
      _ = ∑ p ∈ S, (∑ i, c i * f i p) * (∑ j, c j * f j p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [this]
  exact Finset.sum_nonneg fun p _ => mul_self_nonneg _

end OMA.Proof_mo_465877

open OMA.Proof_mo_465877 in
theorem OMA.solution : type_of% @OMA.S_mo_465877.main := main_proof
