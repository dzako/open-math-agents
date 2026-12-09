import OMAReductions.R_oeis_a373323_R1

/-! Nonemptiness of the candidate set for `next (terms k)` in OEIS A373323. -/

namespace OMA.P_oeis_a373323_R1_H2

open OMA.S_oeis_a373323

private lemma mem_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma prime_dvd_primProd {M p : ℕ} (hp : p.Prime) (hpM : p ≤ M) :
    p ∣ ∏ r ∈ (Finset.range (M + 1)).filter Nat.Prime, r :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma le_of_prime_dvd_primProd {M r : ℕ} (hr : r.Prime)
    (hdvd : r ∣ ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, p) : r ≤ M := by
  obtain ⟨p, hp_mem, hrp⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
  rw [Finset.mem_filter, Finset.mem_range] at hp_mem
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp_mem.2).mp hrp
  omega

private lemma next_spec (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  let i := l.getD 1 0
  let j := l.getD 0 0
  let M := max (max (i * j) (l.foldr max 0)) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hMij : i * j ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMl : l.foldr max 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  let P := ∏ r ∈ (Finset.range (M + 1)).filter Nat.Prime, r
  have hP_pos : 0 < P := Finset.prod_pos fun r hr => (Finset.mem_filter.mp hr).2.pos
  have h2P : 2 ∣ P := prime_dvd_primProd Nat.prime_two hM2
  have hq_nonempty : {q : ℕ | M < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q, hqM, hqp⟩ := Nat.exists_infinite_primes (M + 1)
    exact ⟨q, by omega, hqp⟩
  let q := sInf {q : ℕ | M < q ∧ q.Prime}
  have hq_mem : M < q ∧ q.Prime := Nat.sInf_mem hq_nonempty
  have hq_min : ∀ p : ℕ, M < p → p.Prime → q ≤ p := fun p hpM hpp => Nat.sInf_le ⟨hpM, hpp⟩
  let k₁ := 2 ^ (M + 1) * P
  let k₂ := k₁ * q
  have hk₁_pos : 0 < k₁ := mul_pos (by positivity) hP_pos
  have hk₂_pos : 0 < k₂ := mul_pos hk₁_pos hq_mem.2.pos
  have hM_lt_pow : M < 2 ^ (M + 1) := lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hk₁_gt : M < k₁ := lt_of_lt_of_le hM_lt_pow (Nat.le_mul_of_pos_right _ hP_pos)
  have hk₂_gt : M < k₂ := lt_of_lt_of_le hk₁_gt (Nat.le_mul_of_pos_right _ hq_mem.2.pos)
  have hk₁_not : k₁ ∉ l := fun h => absurd (le_trans (mem_le_foldr_max h) hMl) (not_le_of_gt hk₁_gt)
  have hk₂_not : k₂ ∉ l := fun h => absurd (le_trans (mem_le_foldr_max h) hMl) (not_le_of_gt hk₂_gt)
  have hq_not_dvd_k₁ : ¬ q ∣ k₁ := by
    intro hdvd
    rcases hq_mem.2.dvd_mul.mp hdvd with h2 | hP
    · have := hq_mem.2.dvd_of_dvd_pow h2
      have := (Nat.prime_dvd_prime_iff_eq hq_mem.2 Nat.prime_two).mp this
      omega
    · have := le_of_prime_dvd_primProd hq_mem.2 hP
      omega
  have homega : omega k₂ = omega k₁ + 1 := by
    unfold omega
    have hcop : Nat.Coprime k₁ q := (hq_mem.2.coprime_iff_not_dvd.mpr hq_not_dvd_k₁).symm
    rw [Nat.Coprime.primeFactors_mul hcop, hq_mem.2.primeFactors, Finset.card_union_of_disjoint]
    · simp
    · simp only [Finset.disjoint_singleton_right, Nat.mem_primeFactors]
      rintro ⟨_, hdvd, _⟩
      exact hq_not_dvd_k₁ hdvd
  have hpk₁ : PrimorialKernel (i * j * k₁) := by
    intro p r hp hr hpr hdvd
    by_cases hij0 : i * j = 0
    · rw [hij0, zero_mul]; exact dvd_zero p
    · have hrM : r ≤ M := by
        rcases hr.dvd_mul.mp hdvd with hij | hk1
        · exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hij0) hij) hMij
        · rcases hr.dvd_mul.mp hk1 with h2 | hP
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)
            omega
          · exact le_of_prime_dvd_primProd hr hP
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (prime_dvd_primProd hp (le_trans hpr hrM)) _) _
  have hpk₂ : PrimorialKernel (i * j * k₂) := by
    intro p r hp hr hpr hdvd
    by_cases hij0 : i * j = 0
    · rw [hij0, zero_mul]; exact dvd_zero p
    · by_cases hpM : p ≤ M
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime_dvd_primProd hp hpM) _) _) _
      · have hqp : q ≤ p := hq_min p (by omega) hp
        have hrq : r ≤ q := by
          rcases hr.dvd_mul.mp hdvd with hij | hk2
          · exact le_trans (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hij0) hij) hMij) hq_mem.1.le
          · rcases hr.dvd_mul.mp hk2 with hk1 | hq'
            · rcases hr.dvd_mul.mp hk1 with h2 | hP
              · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)
                omega
              · exact le_trans (le_of_prime_dvd_primProd hr hP) hq_mem.1.le
            · exact ((Nat.prime_dvd_prime_iff_eq hr hq_mem.2).mp hq').le
        have hpq : p = q := by omega
        subst hpq
        exact dvd_mul_of_dvd_right (dvd_mul_left q k₁) _
  have hne : {k : ℕ | 0 < k ∧ k ∉ l ∧
      (omega i = omega j → omega k ≠ omega j) ∧ PrimorialKernel (i * j * k)}.Nonempty := by
    by_cases h : omega k₁ = omega j
    · exact ⟨k₂, hk₂_pos, hk₂_not, fun _ => by omega, hpk₂⟩
    · exact ⟨k₁, hk₁_pos, hk₁_not, fun _ => h, hpk₁⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2.1⟩

end OMA.P_oeis_a373323_R1_H2

theorem OMA.solution : OMA.R_oeis_a373323_R1.H2 :=
  fun k => OMA.P_oeis_a373323_R1_H2.next_spec (OMA.S_oeis_a373323.terms k)
