import OMAReductions.R_oeis_a347228_R1_H2_R1

open ArithmeticFunction Finset OMA.S_oeis_a347228
open scoped Nat ArithmeticFunction

/-!
Modulo two, gcd(σ(n), ψ(n)) has the same value as σ(n). The stated support
is multiplicative: its allowed exponents are 0 or 1 at 2, and 0 or 2 at
each odd prime. Checking the convolution at prime powers gives the
Dirichlet inverse identity and therefore the required recurrence.
-/

namespace OMA.A347228Parity

private abbrev F := ZMod 2

private def admissible (n : ℕ) : Prop :=
  ∀ p : ℕ, if p = 2 then n.factorization p ≤ 1
    else n.factorization p = 0 ∨ n.factorization p = 2

private theorem admissible_iff {n : ℕ} (hn : n ≠ 0) :
    admissible n ↔ ∃ s ∈ range (n + 1), s % 2 = 1 ∧
      (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2) := by
  constructor
  · intro h
    let s := Nat.floorRoot 2 (ordCompl[2] n)
    have hs : s ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, (Nat.ordCompl_pos 2 hn).ne'⟩
    have hfac (p : ℕ) :
        s.factorization p = (if p = 2 then 0 else n.factorization p / 2) := by
      simp only [s, Nat.factorization_floorRoot, Nat.factorization_ordCompl, Finsupp.floorDiv_apply]
      split_ifs with hp
      · subst p
        simp
      · rw [Finsupp.erase_ne hp]; rfl
    have hpow : 2 ^ n.factorization 2 * s ^ 2 = n := by
      apply Nat.eq_of_factorization_eq (by positivity) hn
      intro p
      rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hs),
        Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, hfac]
      by_cases hp : p = 2
      · subst p
        simp
      · have hd : n.factorization p = 0 ∨ n.factorization p = 2 := by
          simpa only [hp, if_false] using h p
        rcases hd with hz | ht
        · simp [hp, hz]
        · simp [hp, ht]
    have h2 : n.factorization 2 ≤ 1 := by simpa using h 2
    have hshape : n = s ^ 2 ∨ n = 2 * s ^ 2 := by
      rcases (show n.factorization 2 = 0 ∨ n.factorization 2 = 1 by omega) with hz | ho
      · exact Or.inl (by simpa [hz] using hpow.symm)
      · exact Or.inr (by simpa [ho] using hpow.symm)
    have hsdvd : s ∣ n := by
      rw [← hpow, pow_two]
      exact dvd_mul_of_dvd_right (dvd_mul_right s s) _
    have hodd : s % 2 = 1 := by
      have hnot : ¬ 2 ∣ s := by
        intro hdiv
        have := Nat.prime_two.factorization_pos_of_dvd hs hdiv
        simp [hfac] at this
      rw [Nat.dvd_iff_mod_eq_zero] at hnot
      omega
    refine ⟨s, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hsdvd)),
      hodd, ?_, hshape⟩
    intro p hp hpdvd
    have hle : 2 ≤ s.factorization p :=
      ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hs).mp hpdvd
    by_cases he : p = 2
    · simp [hfac, he] at hle
    · have hm : n.factorization p = 0 ∨ n.factorization p = 2 := by
        simpa only [he, if_false] using h p
      rcases hm with hz | ht
      · simp [hfac, he, hz] at hle
      · simp [hfac, he, ht] at hle
  · rintro ⟨s, _, hodd, hsf, hshape⟩
    have hs : s ≠ 0 := by omega
    have hs2 : s.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.dvd_iff_mod_eq_zero, hodd]
      decide
    have hsq : Squarefree s := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hh
      have hm : p ∈ s.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hh, hs⟩
      exact hsf p hm (by simpa only [pow_two] using hh)
    have hfac (p : ℕ) : s.factorization p = 0 ∨ s.factorization p = 1 := by
      have := (Nat.squarefree_iff_factorization_le_one hs).mp hsq p
      omega
    intro p
    rcases hshape with rfl | rfl
    · rw [Nat.factorization_pow, Finsupp.smul_apply]
      by_cases he : p = 2
      · simp [he, hs2]
      · rcases hfac p with hz | ho
        · simp [he, hz]
        · simp [he, ho]
    · rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hs),
        Nat.prime_two.factorization, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply]
      by_cases he : p = 2
      · simp [he, hs2]
      · rcases hfac p with hz | ho
        · simp [he, hz]
        · simp [he, ho]

open scoped Classical in
private noncomputable def certificate : ArithmeticFunction F :=
  ⟨fun n => if n = 0 then 0 else if admissible n then 1 else 0, by simp⟩

open scoped Classical in
private theorem certificate_apply {n : ℕ} (hn : n ≠ 0) :
    certificate n = if admissible n then 1 else 0 := by simp [certificate, hn]

private theorem certificate_one : certificate 1 = 1 := by
  simp [certificate, admissible]

private theorem admissible_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : admissible (a * b) ↔ admissible a ∧ admissible b := by
  have hzero (p : ℕ) : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_cases hp : p.Prime
    · by_cases hpa : p ∣ a
      · right
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpb
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpa)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_prime a hp)
  unfold admissible
  rw [← forall_and]
  apply forall_congr'
  intro p
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  rcases hzero p with hz | hz <;> simp [hz]

private theorem certificate_mult : certificate.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨certificate_one, ?_⟩
  intro a b ha hb hcop
  rw [certificate_apply (mul_ne_zero ha hb), certificate_apply ha, certificate_apply hb,
    admissible_mul ha hb hcop]
  by_cases hA : admissible a <;> by_cases hB : admissible b <;> simp [hA, hB]

private theorem certificate_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    certificate (p ^ k) = if k = 0 ∨ k = (if p = 2 then 1 else 2) then 1 else 0 := by
  rw [certificate_apply (pow_ne_zero _ hp.ne_zero)]
  congr 1
  apply propext
  constructor
  · intro h
    have hlocal := h p
    rw [Nat.factorization_pow_self hp] at hlocal
    by_cases h2 : p = 2
    · simp only [h2, if_true] at hlocal ⊢
      omega
    · simpa only [h2, if_false] using hlocal
  · intro hk q
    rw [hp.factorization_pow]
    rcases eq_or_ne q p with rfl | hqp
    · by_cases h2 : q = 2
      · simp only [h2, if_true] at hk ⊢
        simpa using (show k ≤ 1 by omega)
      · simpa [h2] using hk
    · simp [hqp]

private noncomputable def sigma2 : ArithmeticFunction F :=
  (ArithmeticFunction.sigma 1 : ArithmeticFunction F)

private theorem sigma2_apply (n : ℕ) :
    sigma2 n = (OMA.S_oeis_a347228.sigma n : F) := by
  simp [sigma2, ArithmeticFunction.sigma_one_apply, OMA.S_oeis_a347228.sigma]

private theorem sigma2_mult : sigma2.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_sigma.natCast

private theorem prime_cast_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (p : F) = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact (h2 h).elim
  · exact (ZMod.natCast_eq_natCast_iff p 1 2).mpr (by simpa [Nat.ModEq] using h)

private theorem sigma2_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma2 (p ^ k) = if p = 2 then 1 else ((k + 1 : ℕ) : F) := by
  simp only [sigma2, ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Nat.cast_sum, Nat.cast_pow]
  by_cases h2 : p = 2
  · rw [if_pos h2, h2, ZMod.natCast_self, sum_eq_single 0]
    · simp
    · intro b _ hb
      exact zero_pow hb
    · simp
  · simp [h2, prime_cast_one hp h2]

private theorem gcd_cast_eq_sigma2 {n : ℕ} (hn : n ≠ 0) :
    (a344695 n : F) = sigma2 n := by
  rw [sigma2_apply]
  have binary : ∀ b : F, b = 0 ∨ b = 1 := by decide
  by_cases hs : 2 ∣ OMA.S_oeis_a347228.sigma n
  · have ht : 2 ∣ psi n := by
      by_contra ht
      have primes_two (p : ℕ) (hp : p ∈ n.primeFactors) : p = 2 := by
        by_contra h
        have hplus : 2 ∣ p + 1 := by
          apply (ZMod.natCast_eq_zero_iff (p + 1) 2).mp
          push_cast
          rw [prime_cast_one (Nat.prime_of_mem_primeFactors hp) h, CharTwo.add_self_eq_zero]
        exact ht (dvd_trans (dvd_mul_of_dvd_right hplus _)
          (Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q - 1) * (q + 1)) hp))
      have hpw : n = 2 ^ n.factorization 2 := by
        apply Nat.eq_of_factorization_eq hn (by positivity)
        intro p
        rcases eq_or_ne p 2 with rfl | h
        · rw [Nat.factorization_pow_self Nat.prime_two]
        · rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne h]
          by_contra he
          have hm : p ∈ n.primeFactors := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff]
            exact he
          exact h (primes_two p hm)
      have hval : sigma2 n = 1 := by
        nth_rw 1 [hpw]
        simp [sigma2_prime_pow Nat.prime_two]
      rw [sigma2_apply, (ZMod.natCast_eq_zero_iff _ 2).mpr hs] at hval
      exact zero_ne_one hval
    rw [(ZMod.natCast_eq_zero_iff _ 2).mpr hs]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_gcd hs ht)
  · have hσ : (OMA.S_oeis_a347228.sigma n : F) ≠ 0 :=
      fun hz => hs ((ZMod.natCast_eq_zero_iff _ 2).mp hz)
    have hg : (a344695 n : F) ≠ 0 := by
      intro h
      exact hs (dvd_trans ((ZMod.natCast_eq_zero_iff _ 2).mp h) (Nat.gcd_dvd_left _ _))
    rw [(binary _).resolve_left hg, (binary _).resolve_left hσ]

private theorem sum_two_terms {k t : ℕ} (ht : t ≤ k) (ht0 : t ≠ 0) (f : ℕ → F) :
    (∑ i ∈ range (k + 1), if i = 0 ∨ i = t then f i else 0) = f 0 + f t := by
  have hsub : ({0, t} : Finset ℕ) ⊆ range (k + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [ht]
  rw [← sum_subset hsub]
  · simp [ht0, ht0.symm]
  · intro i _ hi
    have hd : ¬ (i = 0 ∨ i = t) := by simpa using hi
    simp [hd]

private theorem prime_pow_conv (p k : ℕ) (hp : p.Prime) :
    (sigma2 * certificate) (p ^ k) = (1 : ArithmeticFunction F) (p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [certificate_one, sigma2_mult.map_one]
  rw [ArithmeticFunction.one_apply_ne ((Nat.one_lt_pow hk hp.one_lt).ne'),
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => sigma2 a * certificate b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1),
        if i = 0 ∨ i = (if p = 2 then 1 else 2) then sigma2 (p ^ (k - i)) else 0 := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [Nat.pow_div hik hp.pos, certificate_prime_pow hp]
      split <;> simp
    _ = 0 := by
      by_cases hp2 : p = 2
      · simp only [hp2, if_true]
        rw [sum_two_terms (by omega : 1 ≤ k) (by decide), sigma2_prime_pow Nat.prime_two,
          sigma2_prime_pow Nat.prime_two]
        simp [CharTwo.add_self_eq_zero]
      · simp only [hp2, if_false]
        by_cases hsmall : k = 1
        · subst k
          simp [sum_range_succ, sigma2_prime_pow hp, hp2, CharTwo.add_self_eq_zero]
        · rw [sum_two_terms (by omega : 2 ≤ k) (by decide),
            sigma2_prime_pow hp, sigma2_prime_pow hp]
          simp only [tsub_zero, hp2, if_false]
          have hshift : k + 1 = (k - 2 + 1) + 2 := by omega
          nth_rw 1 [hshift]
          simp [Nat.cast_add, CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]

private theorem convolution : sigma2 * certificate = 1 :=
  (IsMultiplicative.eq_iff_eq_on_prime_powers _ (sigma2_mult.mul certificate_mult) _ isMultiplicative_one).mpr
    prime_pow_conv

private theorem certificate_value (n : ℕ) (hn : n ≠ 0) :
    certificate n = (if ∃ s ∈ range (n + 1), s % 2 = 1 ∧
      (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2) then 1 else 0) := by
  rw [certificate_apply hn]
  by_cases h : admissible n
  · rw [if_pos h, if_pos ((admissible_iff hn).mp h)]
  · rw [if_neg h, if_neg (fun hs => h ((admissible_iff hn).mpr hs))]

end OMA.A347228Parity

open OMA.A347228Parity in
theorem OMA.solution : OMA.R_oeis_a347228_R1_H2_R1.H1 := by
  intro d hd
  have hd0 : d ≠ 0 := by omega
  have hi : (1 : ArithmeticFunction F) d = 0 := ArithmeticFunction.one_apply_ne (by omega)
  have hconv : (sigma2 * certificate) d = 0 := convolution ▸ hi
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => sigma2 a * certificate b),
    ← Nat.cons_self_properDivisors hd0, Finset.sum_cons, Nat.div_self (by omega : 0 < d),
    sigma2_mult.map_one, one_mul] at hconv
  dsimp only
  rw [← certificate_value d hd0]
  calc
    _ = -(∑ b ∈ d.properDivisors, sigma2 (d / b) * certificate b) := by
      congr 1
      apply sum_congr rfl
      intro b hb
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hb
      have hb0 : b ≠ 0 := by rintro rfl; simp at hdiv; omega
      have hq : d / b ≠ 0 := (Nat.div_pos hlt.le (Nat.pos_of_ne_zero hb0)).ne'
      rw [gcd_cast_eq_sigma2 hq, certificate_value b hb0]
    _ = _ := by linear_combination -hconv
