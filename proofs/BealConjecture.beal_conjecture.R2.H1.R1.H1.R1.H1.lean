import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of Prime-or-4 Exponent Descent, Mod-8 Restrictions, and FLT(3)/FLT(4) Discharge

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1.H1`:
1. Every exponent `k > 2` factors as `m * e` with `m > 0` and `e = 4` or `e` an odd prime `≥ 3`.
2. Absorbing cofactors preserves positivity, coprimality, non-power-of-2 bases, and both prime
   divisors of `c` (yielding `6 ≤ c'`), and pairwise coprimality with `c'` follows from
   `a'^x' + b'^y' = c'^z'`.
3. Swapping `(a', x')` and `(b', y')` if `Even a'` ensures `Odd a'`.
4. `fermatLastTheoremThree` and `fermatLastTheoremFour` exclude `(3, 3, 3)` and `(4, 4, 4)`.
5. Elementary mod-8 arithmetic (`u^2 ≡ 1`, `u^4 ≡ 1`, `u^(odd) ≡ u` for odd `u`, and `v^k ≡ 0` for
   even `v` and `k ≥ 3`) proves all mod-8 constraints when `2 ∣ c'` or `2 ∣ b'`.
-/

namespace OMA.BealCompositeR1H1

private lemma exists_prime_or_four_dvd {k : ℕ} (hk : 2 < k) :
    ∃ e m : ℕ, 0 < m ∧ k = m * e ∧ (e = 4 ∨ (e.Prime ∧ 3 ≤ e)) := by
  by_cases h4 : 4 ∣ k
  · obtain ⟨m, hm⟩ := h4
    exact ⟨4, m, by omega, by omega, Or.inl rfl⟩
  · by_cases h2 : 2 ∣ k
    · obtain ⟨u, hu⟩ := h2
      have hu_odd : ¬ 2 ∣ u := by
        intro h2u
        obtain ⟨t, ht⟩ := h2u
        exact h4 ⟨t, by omega⟩
      have hu_ne1 : u ≠ 1 := by omega
      let e := u.minFac
      have he_prime : e.Prime := Nat.minFac_prime hu_ne1
      have he_dvd : e ∣ u := Nat.minFac_dvd u
      have he_ne2 : e ≠ 2 := fun h2e => hu_odd (h2e ▸ he_dvd)
      have he_ge3 : 3 ≤ e := by
        have := he_prime.two_le
        omega
      obtain ⟨t, ht⟩ := he_dvd
      refine ⟨e, 2 * t, ?_, ?_, Or.inr ⟨he_prime, he_ge3⟩⟩
      · have hpos : 0 < u := by omega
        have htpos : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at ht
          omega
        omega
      · rw [hu, ht]; ring
    · have hk_ne1 : k ≠ 1 := by omega
      let e := k.minFac
      have he_prime : e.Prime := Nat.minFac_prime hk_ne1
      have he_dvd : e ∣ k := Nat.minFac_dvd k
      have he_ne2 : e ≠ 2 := fun h2e => h2 (h2e ▸ he_dvd)
      have he_ge3 : 3 ≤ e := by
        have := he_prime.two_le
        omega
      obtain ⟨m, hm⟩ := he_dvd
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      exact ⟨e, m, hmpos, by rw [hm, mul_comm], Or.inr ⟨he_prime, he_ge3⟩⟩

private lemma not_pow_two_of_pow {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hna : ¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) : ¬ ∃ j : ℕ, 0 < j ∧ a ^ m = 2 ^ j := by
  rintro ⟨j, hj, heq⟩
  have ha_ne1 : a ≠ 1 := by
    intro h1
    rw [h1, one_pow] at heq
    have h2 : 2 ≤ 2 ^ j := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  have ha_pf_sub : a.primeFactors ⊆ {2} := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ a := Nat.dvd_of_mem_primeFactors hr
    have hr2j : r ∣ 2 ^ j := heq ▸ dvd_trans hrdvd (dvd_pow_self a hm.ne')
    have hr2 : r ∣ 2 := hrp.dvd_of_dvd_pow hr2j
    have hreq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2
    exact Finset.mem_singleton.mpr hreq2
  have h2_mem : 2 ∈ a.primeFactors := by
    have hne : a.primeFactors.Nonempty := by
      refine ⟨a.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ha_ne1, Nat.minFac_dvd a, ha.ne'⟩⟩
    obtain ⟨r, hr⟩ := hne
    have hr2 := Finset.mem_singleton.mp (ha_pf_sub hr)
    exact hr2 ▸ hr
  have hpf_eq : a.primeFactors = {2} :=
    Finset.Subset.antisymm ha_pf_sub (Finset.singleton_subset_iff.mpr h2_mem)
  have ha_eq : a = 2 ^ a.factorization 2 := by
    have hprod : ∏ r ∈ a.primeFactors, r ^ a.factorization r = a := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self ha.ne'
    rw [hpf_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hf_pos : 0 < a.factorization 2 := by
    by_contra h0
    have hf0 : a.factorization 2 = 0 := by omega
    rw [hf0, pow_zero] at ha_eq
    exact ha_ne1 ha_eq
  exact hna ⟨a.factorization 2, hf_pos, ha_eq⟩

private lemma coprime_of_pow_add_pow_eq_pow {a b c x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hab : Nat.Coprime a b)
    (heq : a ^ x + b ^ y = c ^ z) : Nat.Coprime a c ∧ Nat.Coprime b c := by
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hra : r ∣ a := dvd_trans hrdvd (Nat.gcd_dvd_left a c)
    have hrc : r ∣ c := dvd_trans hrdvd (Nat.gcd_dvd_right a c)
    have hrax : r ∣ a ^ x := dvd_trans hra (dvd_pow_self a hx.ne')
    have hrcz : r ∣ c ^ z := dvd_trans hrc (dvd_pow_self c hz.ne')
    have hrby : r ∣ b ^ y := by
      rw [← heq] at hrcz
      exact (Nat.dvd_add_right hrax).mp hrcz
    have hrb : r ∣ b := hrp.dvd_of_dvd_pow hrby
    have hr1 : r ∣ 1 := hab.gcd_eq_one ▸ Nat.dvd_gcd hra hrb
    exact hrp.ne_one (Nat.dvd_one.mp hr1)
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hrb : r ∣ b := dvd_trans hrdvd (Nat.gcd_dvd_left b c)
    have hrc : r ∣ c := dvd_trans hrdvd (Nat.gcd_dvd_right b c)
    have hrby : r ∣ b ^ y := dvd_trans hrb (dvd_pow_self b hy.ne')
    have hrcz : r ∣ c ^ z := dvd_trans hrc (dvd_pow_self c hz.ne')
    have hrax : r ∣ a ^ x := by
      rw [← heq] at hrcz
      exact (Nat.dvd_add_left hrby).mp hrcz
    have hra : r ∣ a := hrp.dvd_of_dvd_pow hrax
    have hr1 : r ∣ 1 := hab.gcd_eq_one ▸ Nat.dvd_gcd hra hrb
    exact hrp.ne_one (Nat.dvd_one.mp hr1)

private lemma odd_sq_mod_eight {u : ℕ} (hu : Odd u) : u ^ 2 % 8 = 1 := by
  have hr : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
    rcases hu with ⟨k, rfl⟩
    omega
  rw [sq, Nat.mul_mod]
  rcases hr with h | h | h | h <;> rw [h]

private lemma odd_pow_four_mod_eight {u : ℕ} (hu : Odd u) : u ^ 4 % 8 = 1 := by
  have hsq : u ^ 4 = u ^ 2 * u ^ 2 := by ring
  rw [hsq, Nat.mul_mod, odd_sq_mod_eight hu]

private lemma odd_pow_odd_mod_eight {u k : ℕ} (hu : Odd u) (hk : Odd k) : u ^ k % 8 = u % 8 := by
  rcases hk with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ m ih =>
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx, pow_add, Nat.mul_mod, ih, odd_sq_mod_eight hu, mul_one, Nat.mod_mod]

private lemma even_pow_mod_eight {v k : ℕ} (hv : 2 ∣ v) (hk : 3 ≤ k) : v ^ k % 8 = 0 := by
  obtain ⟨t, rfl⟩ := hv
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 3 := ⟨k - 3, by omega⟩
  have h : (2 * t) ^ (s + 3) = 8 * (2 ^ s * t ^ (s + 3)) := by
    rw [mul_pow, pow_add]
    ring
  rw [h]
  omega

private lemma odd_of_coprime_even {u v : ℕ} (hcop : Nat.Coprime u v) (hv : 2 ∣ v) : Odd u := by
  by_contra hnot
  have hu2 : 2 ∣ u := by
    rw [Nat.not_odd_iff_even] at hnot
    exact even_iff_two_dvd.mp hnot
  have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hu2 hv
  omega

private lemma odd_of_prime_ge_three {k : ℕ} (hk : k = 4 ∨ (k.Prime ∧ 3 ≤ k)) (hne4 : k ≠ 4) :
    Odd k := by
  rcases hk with h4 | ⟨hp, hge3⟩
  · exact absurd h4 hne4
  · exact hp.odd_of_ne_two (by omega)

private lemma exp_ge_three {k : ℕ} (hk : k = 4 ∨ (k.Prime ∧ 3 ≤ k)) : 3 ≤ k := by
  rcases hk with rfl | ⟨_, hge3⟩ <;> omega

end OMA.BealCompositeR1H1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro a b c x y z p q ha hb hc hx hy hz hab hna hnb hp hq hpq hpc hqc heq
  obtain ⟨e, mx, hmx, hxeq, he⟩ := OMA.BealCompositeR1H1.exists_prime_or_four_dvd hx
  obtain ⟨f, my, hmy, hyeq, hf⟩ := OMA.BealCompositeR1H1.exists_prime_or_four_dvd hy
  obtain ⟨g, mz, hmz, hzeq, hg⟩ := OMA.BealCompositeR1H1.exists_prime_or_four_dvd hz
  let a1 := a ^ mx
  let b1 := b ^ my
  let c1 := c ^ mz
  have ha1 : 0 < a1 := pow_pos ha mx
  have hb1 : 0 < b1 := pow_pos hb my
  have hc1 : 0 < c1 := pow_pos hc mz
  have hab1 : Nat.Coprime a1 b1 := hab.pow mx my
  have hna1 : ¬ ∃ j : ℕ, 0 < j ∧ a1 = 2 ^ j :=
    OMA.BealCompositeR1H1.not_pow_two_of_pow ha hmx hna
  have hnb1 : ¬ ∃ j : ℕ, 0 < j ∧ b1 = 2 ^ j :=
    OMA.BealCompositeR1H1.not_pow_two_of_pow hb hmy hnb
  have hpc1 : p ∣ c1 := dvd_trans hpc (dvd_pow_self c hmz.ne')
  have hqc1 : q ∣ c1 := dvd_trans hqc (dvd_pow_self c hmz.ne')
  have heq1 : a1 ^ e + b1 ^ f = c1 ^ g := by
    dsimp [a1, b1, c1]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← hxeq, ← hyeq, ← hzeq]
    exact heq
  have hge3_e : 3 ≤ e := OMA.BealCompositeR1H1.exp_ge_three he
  have hge3_f : 3 ≤ f := OMA.BealCompositeR1H1.exp_ge_three hf
  have hge3_g : 3 ≤ g := OMA.BealCompositeR1H1.exp_ge_three hg
  have hcop1 := OMA.BealCompositeR1H1.coprime_of_pow_add_pow_eq_pow
    (by omega : 0 < e) (by omega : 0 < f) (by omega : 0 < g) hab1 heq1
  have hc1_ge6 : 6 ≤ c1 := by
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpq_dvd : p * q ∣ c1 := hcop_pq.mul_dvd_of_dvd_of_dvd hpc1 hqc1
    have hpq_le : p * q ≤ c1 := Nat.le_of_dvd hc1 hpq_dvd
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have h6 : 6 ≤ p * q := by
      by_cases hp3 : 3 ≤ p
      · nlinarith
      · have hp_eq2 : p = 2 := by omega
        have hq3 : 3 ≤ q := by omega
        nlinarith
    exact h6.trans hpq_le
  have build : ∀ (A B X Y : ℕ), 0 < A → 0 < B → Odd A →
      Nat.Coprime A B → Nat.Coprime A c1 → Nat.Coprime B c1 →
      (X = 4 ∨ (X.Prime ∧ 3 ≤ X)) → (Y = 4 ∨ (Y.Prime ∧ 3 ≤ Y)) →
      (¬ ∃ j : ℕ, 0 < j ∧ A = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ B = 2 ^ j) →
      A ^ X + B ^ Y = c1 ^ g →
      ∃ a' b' c' x' y' z' : ℕ, 0 < a' ∧ 0 < b' ∧ 6 ≤ c' ∧ Odd a' ∧
        Nat.Coprime a' b' ∧ Nat.Coprime a' c' ∧ Nat.Coprime b' c' ∧
        (x' = 4 ∨ (x'.Prime ∧ 3 ≤ x')) ∧
        (y' = 4 ∨ (y'.Prime ∧ 3 ≤ y')) ∧
        (z' = 4 ∨ (z'.Prime ∧ 3 ≤ z')) ∧
        ¬ (x' = 3 ∧ y' = 3 ∧ z' = 3) ∧ ¬ (x' = 4 ∧ y' = 4 ∧ z' = 4) ∧
        (¬ ∃ j : ℕ, 0 < j ∧ a' = 2 ^ j) ∧ (¬ ∃ j : ℕ, 0 < j ∧ b' = 2 ^ j) ∧
        (∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧ p' ∣ c' ∧ q' ∣ c') ∧
        (2 ∣ c' → ¬ (x' = 4 ∧ y' = 4) ∧ (x' = 4 → b' % 8 = 7) ∧ (y' = 4 → a' % 8 = 7)) ∧
        (2 ∣ b' → (z' = 4 → x' ≠ 4 → a' % 8 = 1) ∧ (x' = 4 → z' ≠ 4 → c' % 8 = 1)) ∧
        a' ^ x' + b' ^ y' = c' ^ z' := by
    intro A B X Y hA hB hAodd hAB hAc hBc hX hY hAn2 hBn2 hEq
    refine ⟨A, B, c1, X, Y, g, hA, hB, hc1_ge6, hAodd, hAB, hAc, hBc, hX, hY, hg,
      ?_, ?_, hAn2, hBn2, ⟨p, q, hp, hq, hpq, hpc1, hqc1⟩, ?_, ?_, hEq⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact fermatLastTheoremThree A B c1 hA.ne' hB.ne' hc1.ne' hEq
    · rintro ⟨rfl, rfl, rfl⟩
      exact fermatLastTheoremFour A B c1 hA.ne' hB.ne' hc1.ne' hEq
    · intro h2c
      have hBodd : Odd B := OMA.BealCompositeR1H1.odd_of_coprime_even hBc h2c
      have hcmod : c1 ^ g % 8 = 0 := OMA.BealCompositeR1H1.even_pow_mod_eight h2c hge3_g
      have hmod : (A ^ X % 8 + B ^ Y % 8) % 8 = 0 := by
        rw [← Nat.add_mod, hEq, hcmod]
      have hnot44 : ¬ (X = 4 ∧ Y = 4) := by
        rintro ⟨rfl, rfl⟩
        rw [OMA.BealCompositeR1H1.odd_pow_four_mod_eight hAodd,
          OMA.BealCompositeR1H1.odd_pow_four_mod_eight hBodd] at hmod
        norm_num at hmod
      refine ⟨hnot44, ?_, ?_⟩
      · intro hX4
        have hYne4 : Y ≠ 4 := fun hY4 => hnot44 ⟨hX4, hY4⟩
        have hYodd : Odd Y := OMA.BealCompositeR1H1.odd_of_prime_ge_three hY hYne4
        rw [hX4, OMA.BealCompositeR1H1.odd_pow_four_mod_eight hAodd,
          OMA.BealCompositeR1H1.odd_pow_odd_mod_eight hBodd hYodd] at hmod
        omega
      · intro hY4
        have hXne4 : X ≠ 4 := fun hX4 => hnot44 ⟨hX4, hY4⟩
        have hXodd : Odd X := OMA.BealCompositeR1H1.odd_of_prime_ge_three hX hXne4
        rw [hY4, OMA.BealCompositeR1H1.odd_pow_odd_mod_eight hAodd hXodd,
          OMA.BealCompositeR1H1.odd_pow_four_mod_eight hBodd] at hmod
        omega
    · intro h2b
      have hCodd : Odd c1 := OMA.BealCompositeR1H1.odd_of_coprime_even hBc.symm h2b
      have hbmod : B ^ Y % 8 = 0 :=
        OMA.BealCompositeR1H1.even_pow_mod_eight h2b (OMA.BealCompositeR1H1.exp_ge_three hY)
      have hmod : A ^ X % 8 = c1 ^ g % 8 := by
        have h := congrArg (· % 8) hEq
        rw [Nat.add_mod, hbmod, add_zero, Nat.mod_mod] at h
        exact h
      refine ⟨?_, ?_⟩
      · intro hg4 hXne4
        have hXodd : Odd X := OMA.BealCompositeR1H1.odd_of_prime_ge_three hX hXne4
        rw [OMA.BealCompositeR1H1.odd_pow_odd_mod_eight hAodd hXodd, hg4,
          OMA.BealCompositeR1H1.odd_pow_four_mod_eight hCodd] at hmod
        exact hmod
      · intro hX4 hgne4
        have hgodd : Odd g := OMA.BealCompositeR1H1.odd_of_prime_ge_three hg hgne4
        rw [hX4, OMA.BealCompositeR1H1.odd_pow_four_mod_eight hAodd,
          OMA.BealCompositeR1H1.odd_pow_odd_mod_eight hCodd hgodd] at hmod
        exact hmod.symm
  by_cases ha1_odd : Odd a1
  · exact build a1 b1 e f ha1 hb1 ha1_odd hab1 hcop1.1 hcop1.2 he hf hna1 hnb1 heq1
  · have ha1_even : 2 ∣ a1 := by
      rw [Nat.not_odd_iff_even] at ha1_odd
      exact even_iff_two_dvd.mp ha1_odd
    have hb1_odd : Odd b1 := OMA.BealCompositeR1H1.odd_of_coprime_even hab1.symm ha1_even
    exact build b1 a1 f e hb1 ha1 hb1_odd hab1.symm hcop1.2 hcop1.1 hf he hnb1 hna1
      (by rw [add_comm]; exact heq1)
