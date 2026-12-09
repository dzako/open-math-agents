import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2

theorem L1 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → Finset.prod n.primeFactors (fun p => 1 + p ^ n.factorization p) = 2 * n := by
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hS : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hsplit :
      Finset.prod (n.primeFactors \ S) (fun p => 1 + p ^ n.factorization p) *
          Finset.prod S (fun p => 1 + p ^ n.factorization p) =
        Finset.prod n.primeFactors (fun p => 1 + p ^ n.factorization p) := by
    first
    | exact Finset.prod_sdiff hS
    | exact Finset.prod_sdiff hS _
    | apply Finset.prod_sdiff <;> exact hS
  have hsmall :
      Finset.prod S (fun p => 1 + p ^ n.factorization p) =
        Finset.prod S (fun p => p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    change p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) at hp
    have he : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
    rw [he, pow_one, Nat.add_comm]
  rw [← hsplit, hsmall]
  dsimp only [S]
  first
  | exact separated_product hn
  | exact separated_product n hn
  | exact OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.separated_product hn
  | exact?
  | simp_rw [fun p : ℕ => Nat.add_comm p 1]
    exact?

theorem L2 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 2 ≤ n.primeFactors.card := by
  intro n hn
  have hne : n ≠ 1 := by
    rintro rfl
    have hsum := hn.1
    simp [Erdos1052.properUnitaryDivisors] at hsum
  have hp : Finset.prod n.primeFactors (fun p => p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.factorization_prod_pow_eq_self hn.2.ne'
  have hs := L1 n hn
  by_contra hc
  have hcard : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by
    omega
  rcases hcard with hzero | hone
  · have he := Finset.card_eq_zero.mp hzero
    rw [he] at hp hs
    simp only [Finset.prod_empty] at hp hs
    omega
  · obtain ⟨p, he⟩ := Finset.card_eq_one.mp hone
    rw [he] at hp hs
    simp only [Finset.prod_singleton] at hp hs
    omega

theorem L3 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 2 ∉ n.primeFactors → 2 ^ n.primeFactors.card ∣ 2 * n := by
  intro n hn h₂
  have hprod : Finset.prod n.primeFactors (fun _ => (2 : ℕ)) =
      2 ^ n.primeFactors.card := by
    simp only [Finset.prod_const]
  rw [← L1 n hn, ← hprod]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := by
    intro heq
    exact h₂ (heq ▸ hp)
  have hodd : Odd p := hprime.odd_of_ne_two hne
  have hpow : Odd (p ^ n.factorization p) := by
    first
    | exact hodd.pow _
    | exact hodd.pow
  rw [Nat.odd_iff] at hpow
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem L4 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 2 ∈ n.primeFactors := by
  intro n hn
  by_contra hnot
  have hpow : (2 : ℕ) ^ 2 ∣ 2 ^ n.primeFactors.card :=
    pow_dvd_pow 2 (L2 n hn)
  have hfour : 4 ∣ 2 * n := hpow.trans (L3 n hn hnot)
  obtain ⟨k, hk⟩ := hfour
  have htwo : 2 ∣ n := ⟨k, by omega⟩
  exact hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn.2.ne'⟩)

theorem L5 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → Odd (1 + 2 ^ n.factorization 2) ∧ 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
  intro n hn
  have hmem : 2 ∈ n.primeFactors := L4 n hn
  have hd : 2 ∣ n := (Nat.mem_primeFactors.mp hmem).2.1
  have hpos : 1 ≤ n.factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mp
    simpa only [pow_one] using hd
  constructor
  · have he : n.factorization 2 = (n.factorization 2 - 1) + 1 := by
      omega
    rw [he, pow_succ]
    exact ⟨2 ^ (n.factorization 2 - 1), by omega⟩
  · rw [← L1 n hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem

theorem L6 : ∀ (a k m : ℕ), Odd a → a ∣ 2 ^ k * m → a ∣ m := by
  intro a k
  induction k with
  | zero =>
      intro m ha h
      simpa only [pow_zero, one_mul] using h
  | succ k ih =>
      intro m ha h
      obtain ⟨t, ht⟩ := h
      rw [pow_succ', mul_assoc] at ht
      have ha₂ : a % 2 = 1 := Nat.odd_iff.mp ha
      have ht₂ : t % 2 = 0 := by
        have hmod := congrArg (fun x : ℕ => x % 2) ht
        change (2 * (2 ^ k * m)) % 2 = (a * t) % 2 at hmod
        rw [Nat.mul_mod 2 (2 ^ k * m) 2, Nat.mul_mod a t 2, ha₂] at hmod
        simpa only [Nat.mod_self, zero_mul, Nat.zero_mod, one_mul, Nat.mod_mod] using hmod.symm
      have hdiv : 2 * (t / 2) = t := by
        simpa only [ht₂, add_zero] using (Nat.div_add_mod t 2)
      have he : 2 * (2 ^ k * m) = 2 * (a * (t / 2)) := by
        calc
          2 * (2 ^ k * m) = a * t := ht
          _ = a * (2 * (t / 2)) := congrArg (fun x : ℕ => a * x) hdiv.symm
          _ = 2 * (a * (t / 2)) := mul_left_comm a 2 (t / 2)
      apply ih m ha
      refine ⟨t / 2, ?_⟩
      omega

theorem L7 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  have hd : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').2 le_rfl
  have hsplit : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  have hmul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    calc
      2 * n = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) :=
        congrArg (fun t : ℕ => 2 * t) hsplit
      _ = _ := by simp only [pow_succ', Nat.mul_assoc]
  obtain ⟨hodd, hdiv⟩ := L5 n hn
  exact L6 _ (n.factorization 2 + 1) _ hodd (hmul ▸ hdiv)

theorem L8 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → (1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 ∧ ∀ (r : ℕ), r.Prime → r ∣ 1 + 2 ^ n.factorization 2 → r ∈ n.primeFactors.erase 2) := by
  intro n hn
  have hseed := L7 n hn
  refine ⟨hseed, ?_⟩
  intro r hr hd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpow : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).2 le_rfl
  have hquot : n / 2 ^ n.factorization 2 ∣ n :=
    ⟨2 ^ n.factorization 2, (Nat.div_mul_cancel hpow).symm⟩
  have hrn : r ∣ n := dvd_trans (dvd_trans hd hseed) hquot
  have hr2 : r ≠ 2 := by
    intro heq
    subst r
    have hzero := Nat.mod_eq_zero_of_dvd hd
    have hone := Nat.odd_iff.mp (L5 n hn).1
    omega
  exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro n hn
  exact L8 n hn
