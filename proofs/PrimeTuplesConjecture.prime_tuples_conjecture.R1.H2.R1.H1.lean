import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  intro h k hk a b hloc hne
  have hcop : ∀ i, Nat.Coprime (a i : ℕ) (b i) := by
    intro i
    by_contra hc
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
    obtain ⟨n, hn⟩ := hloc p hp
    apply hn
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact dvd_add (dvd_mul_of_dvd_left (dvd_trans hpd (Nat.gcd_dvd_left _ _)) _)
      (dvd_trans hpd (Nat.gcd_dvd_right _ _))
  have hloc' : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    intro p hp
    obtain ⟨n, hn⟩ := hloc p hp
    exact ⟨n, fun i hi => hn (dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))⟩
  have hd : ∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j := by
    by_contra hc
    push_neg at hc
    exact hne hc
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hp⟩ := h hk a b hcop hloc' hd N
  exact ⟨n, hp, hn⟩
