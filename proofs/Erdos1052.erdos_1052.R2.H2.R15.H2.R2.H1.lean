import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R15.H2.R2.H1

If `k > 0` has `k.divisors.card ≤ T` and every prime factor `p ∈ k.primeFactors` satisfies
`p ≤ P`, then `k.factorization p ≤ T` (since `{p^0, ..., p^(v_p(k))} ⊆ k.divisors`) and
`k.primeFactors ⊆ Finset.Icc 1 P`, so `k = ∏ p ∈ k.primeFactors, p ^ k.factorization p ≤
(P ^ T) ^ P`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2.H1 := by
  intro P T
  refine ⟨(P ^ T) ^ P, fun k hk hdiv hpf => ?_⟩
  have hexp_le : ∀ p ∈ k.primeFactors, k.factorization p ≤ T := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let S := (Finset.range (k.factorization p + 1)).image (fun e => p ^ e)
    have hsub : S ⊆ k.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
      have he_le : e ≤ k.factorization p := by have := Finset.mem_range.mp he; omega
      have hdvd : p ^ e ∣ k := (pow_dvd_pow p he_le).trans (Nat.ordProj_dvd k p)
      exact Nat.mem_divisors.mpr ⟨hdvd, hk.ne'⟩
    have hinj : Function.Injective (fun e : ℕ => p ^ e) :=
      Nat.pow_right_injective hpp.two_le
    have hcard : k.factorization p + 1 ≤ k.divisors.card := by
      calc k.factorization p + 1 = (Finset.range (k.factorization p + 1)).card := by simp
        _ = S.card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ k.divisors.card := Finset.card_le_card hsub
    omega
  have hsub_P : k.primeFactors ⊆ Finset.Icc 1 P := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hpf p hp⟩
  have hfac : k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk.ne']
    rw [Finsupp.prod, Nat.support_factorization]
  have hP_pos : 1 ≤ P ∨ k.primeFactors = ∅ := by
    by_cases hemp : k.primeFactors = ∅
    · exact Or.inr hemp
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have := hpf p hp
      have := (Nat.prime_of_mem_primeFactors hp).pos
      exact Or.inl (by omega)
  rcases hP_pos with hP1 | hemp
  · calc k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := hfac
      _ ≤ ∏ _p ∈ k.primeFactors, P ^ T := by
          apply Finset.prod_le_prod'
          intro p hp
          calc p ^ k.factorization p ≤ P ^ k.factorization p := Nat.pow_le_pow_left (hpf p hp) _
            _ ≤ P ^ T := Nat.pow_le_pow_right hP1 (hexp_le p hp)
      _ = (P ^ T) ^ k.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ (P ^ T) ^ P := by
          apply Nat.pow_le_pow_right (Nat.one_le_pow T P hP1)
          calc k.primeFactors.card ≤ (Finset.Icc 1 P).card := Finset.card_le_card hsub_P
            _ = P := by simp
  · rw [hfac, hemp, Finset.prod_empty]
    by_cases hP0 : P = 0
    · subst hP0; simp
    · exact Nat.one_le_pow P (P ^ T) (Nat.one_le_pow T P (by omega))
