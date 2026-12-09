import OMAReductions.R_Erdos1052_erdos_1052_R22

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R22.H1 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hbi : n.primeFactors.biUnion (fun p => (1 + p ^ n.factorization p).primeFactors.erase 2) =
      n.primeFactors.erase 2 := by
    ext q
    rw [Finset.mem_biUnion, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨p, hp, hq⟩
      rw [Finset.mem_erase, Nat.mem_primeFactors] at hq
      obtain ⟨hqne2, hqp, hqdvd, _⟩ := hq
      refine ⟨hqne2, hqp, ?_, hn0⟩
      have hq2n : q ∣ 2 * n := hqdvd.trans (by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp)
      have hcop : Nat.Coprime q 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2q
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q
        exact hqne2 this.symm
      exact hcop.dvd_of_dvd_mul_left hq2n
    · rintro ⟨hqne2, hqp, hqn, _⟩
      have hq2n : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        rw [hprod]; exact hqn.trans (dvd_mul_left n 2)
      obtain ⟨p, hp, hqp_dvd⟩ := ((Nat.Prime.prime hqp).dvd_finset_prod_iff
        (fun p => 1 + p ^ n.factorization p)).mp hq2n
      exact ⟨p, hp, Finset.mem_erase.mpr ⟨hqne2, Nat.mem_primeFactors.mpr ⟨hqp, hqp_dvd, by positivity⟩⟩⟩
  have hirr : ∀ p ∈ n.primeFactors, p ∉ (1 + p ^ n.factorization p).primeFactors := by
    intro p hp hmem
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hpdvd : p ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mem_primeFactors hmem
    have hppow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact hpp.not_dvd_one ((Nat.dvd_add_left hppow).mp hpdvd)
  have hsink : ∀ p ∈ n.primeFactors.erase 2,
      ((1 + p ^ n.factorization p).primeFactors.erase 2 = ∅ ↔
        1 + p ^ n.factorization p = 2 ^ ((1 + p ^ n.factorization p).factorization 2)) := by
    intro p hp
    set m := 1 + p ^ n.factorization p
    have hm0 : m ≠ 0 := by positivity
    constructor
    · intro hemp
      have hfac := Nat.factorization_prod_pow_eq_self hm0
      have hsub : m.primeFactors ⊆ {2} := by
        intro q hq
        rw [Finset.mem_singleton]
        by_contra hq2
        have : q ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hq⟩
        rw [hemp] at this
        exact Finset.notMem_empty q this
      have hm_eq : ∏ q ∈ m.primeFactors, q ^ m.factorization q = 2 ^ m.factorization 2 := by
        by_cases h2m : 2 ∈ m.primeFactors
        · have heq : m.primeFactors = {2} :=
            Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2m)
          rw [heq, Finset.prod_singleton]
        · have hem : m.primeFactors = ∅ := by
            ext q; simp only [Finset.notMem_empty, iff_false]
            intro hq; exact h2m (Finset.mem_singleton.mp (hsub hq) ▸ hq)
          have hv2 : m.factorization 2 = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro h2d; exact h2m (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hm0⟩)
          rw [hem, Finset.prod_empty, hv2, pow_zero]
      calc m = m.factorization.prod (fun q e => q ^ e) := hfac.symm
        _ = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
            rw [Finsupp.prod, Nat.support_factorization]
        _ = 2 ^ m.factorization 2 := hm_eq
    · intro hpow
      ext q
      simp only [Finset.notMem_empty, iff_false, Finset.mem_erase, Nat.mem_primeFactors]
      rintro ⟨hqne2, hqp, hqdvd, _⟩
      rw [hpow] at hqdvd
      have hq2 : q ∣ 2 := hqp.dvd_of_dvd_pow hqdvd
      exact hqne2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2)
  exact ⟨hbi, hirr, hsink⟩
