import OMAStatements.S_oeis_a091529
import Mathlib

/-!
# Proof of density zero for nonzero harmonic factorial residues (`oeis-a091529`)

For every `n : ℕ` such that `m = n + 1 > 16` is neither prime nor `2 * p` for a prime `p`,
every prime power `p ^ e ∥ m` satisfies `(2 * e + 1) * p ≤ m`. Splitting `k ≤ n` at
`(e + 1) * p` shows `p ^ e` divides either `(k ! / j)` (when `(e + 1) * p ≤ k`) or
`(n - k) !` (when `k < (e + 1) * p`, since then `e * p ≤ n - k`), so `m` divides every
summand `(k ! / j) * (n - k) !` and hence `residue n = 0`.
An elementary Eratosthenes sieve + Euler finite-product lower bound against the harmonic
series proves that primes have natural density zero, whence `residue n ≠ 0` has natural
density zero.
-/

namespace OMA.P_oeis_a091529

open OMA.S_oeis_a091529
open Filter Topology

private lemma prod_Icc_one_eq_factorial (k : ℕ) :
    ∏ x ∈ Finset.Icc 1 k, x = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ, mul_comm]

private lemma pow_dvd_prod_of_all_dvd {α : Type*} (s : Finset α) (f : α → ℕ) (p : ℕ)
    (h : ∀ x ∈ s, p ∣ f x) : p ^ s.card ∣ ∏ x ∈ s, f x := by
  have h1 : ∏ _x ∈ s, p ∣ ∏ x ∈ s, f x := Finset.prod_dvd_prod_of_dvd _ f h
  simpa using h1

private lemma pow_dvd_factorial_of_mul_le {p e k : ℕ} (hp : 0 < p) (hle : e * p ≤ k) :
    p ^ e ∣ k.factorial := by
  let t : Finset ℕ := (Finset.Icc 1 e).image (· * p)
  have hinj : Function.Injective (· * p) := mul_left_injective₀ (Nat.ne_of_gt hp)
  have hcard : t.card = e := by
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  have hsub : t ⊆ Finset.Icc 1 k := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨Nat.succ_le_of_lt (Nat.mul_pos hx.1 hp), le_trans (Nat.mul_le_mul_right p hx.2) hle⟩
  have hdvd_t : p ^ e ∣ ∏ y ∈ t, y := by
    rw [← hcard]
    refine pow_dvd_prod_of_all_dvd t id p fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact dvd_mul_left p x
  have hdvd_fac : ∏ y ∈ t, y ∣ k.factorial := by
    rw [← prod_Icc_one_eq_factorial k]
    exact Finset.prod_dvd_prod_of_subset t (Finset.Icc 1 k) id hsub
  exact hdvd_t.trans hdvd_fac

private lemma pow_dvd_factorial_div_of_mul_le {p e k j : ℕ} (hp : 0 < p)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hle : (e + 1) * p ≤ k) :
    p ^ e ∣ k.factorial / j := by
  let t : Finset ℕ := (Finset.Icc 1 (e + 1)).image (· * p)
  have hinj : Function.Injective (· * p) := mul_left_injective₀ (Nat.ne_of_gt hp)
  have hcard_t : t.card = e + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
  have hfac_eq : k.factorial / j = ∏ x ∈ (Finset.Icc 1 k).erase j, x := by
    have hmul : j * (∏ x ∈ (Finset.Icc 1 k).erase j, x) = k.factorial := by
      rw [← prod_Icc_one_eq_factorial k]
      exact Finset.mul_prod_erase (Finset.Icc 1 k) id hj_mem
    rw [← hmul, Nat.mul_div_cancel_left _ hj1]
  have hsub : t.erase j ⊆ (Finset.Icc 1 k).erase j := by
    refine Finset.erase_subset_erase j fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨Nat.succ_le_of_lt (Nat.mul_pos hx.1 hp), le_trans (Nat.mul_le_mul_right p hx.2) hle⟩
  have hcard_ge : e ≤ (t.erase j).card := by
    have hle1 : t.card - 1 ≤ (t.erase j).card := Finset.pred_card_le_card_erase
    omega
  have hdvd_erase : p ^ e ∣ ∏ y ∈ t.erase j, y := by
    refine (Nat.pow_dvd_pow p hcard_ge).trans ?_
    refine pow_dvd_prod_of_all_dvd (t.erase j) id p fun y hy => ?_
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨x, _, rfl⟩
    exact dvd_mul_left p x
  rw [hfac_eq]
  exact hdvd_erase.trans (Finset.prod_dvd_prod_of_subset _ _ id hsub)

private lemma two_pow_sub_one_ge (e : ℕ) (he : 5 ≤ e) : 2 * e + 1 ≤ 2 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ']
    omega

private lemma factor_bound_of_not_prime_not_two_prime {m p : ℕ}
    (hm : 16 < m) (hnp : ¬ Nat.Prime m) (hn2p : ¬ (2 ∣ m ∧ Nat.Prime (m / 2)))
    (hp_mem : p ∈ m.primeFactors) :
    (2 * m.factorization p + 1) * p ≤ m := by
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hm0 : m ≠ 0 := by omega
  set e := m.factorization p
  have he : 1 ≤ e := hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp_mem)
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  rcases hpe_dvd with ⟨r, hr_eq⟩
  have hr0 : 0 < r := by
    by_contra h
    have hr_zero : r = 0 := by omega
    rw [hr_zero, mul_zero] at hr_eq
    exact hm0 hr_eq
  have hp_ndvd_r : ¬ p ∣ r := by
    intro hdvd
    have hpe1 : p ^ (e + 1) ∣ m := by
      rcases hdvd with ⟨r', rfl⟩
      refine ⟨r', ?_⟩
      rw [hr_eq, pow_succ]
      ring
    exact Nat.pow_succ_factorization_not_dvd hm0 hp hpe1
  have hr_ne_one_of_e_one : e = 1 → r ≠ 1 := by
    intro he1 hr1
    rw [he1, pow_one, hr1, mul_one] at hr_eq
    rw [hr_eq] at hnp
    exact hnp hp
  have hr_ne_two_of_e_one : e = 1 → r ≠ 2 := by
    intro he1 hr2
    rw [he1, pow_one, hr2] at hr_eq
    apply hn2p
    refine ⟨⟨p, by rw [hr_eq, mul_comm]⟩, ?_⟩
    rw [hr_eq, mul_comm, Nat.mul_div_cancel_left _ (by norm_num)]
    exact hp
  by_cases he1 : e = 1
  · have hr_ge3 : 3 ≤ r := by
      have h1 := hr_ne_one_of_e_one he1
      have h2 := hr_ne_two_of_e_one he1
      omega
    rw [he1]
    calc
      (2 * 1 + 1) * p = 3 * p := by ring
      _ ≤ r * p := Nat.mul_le_mul_right p hr_ge3
      _ = m := by rw [hr_eq, he1, pow_one, mul_comm]
  · by_cases he2 : e = 2
    · by_cases hr1 : r = 1
      · have hp2_gt : 16 < p ^ 2 := by
          rw [hr_eq, he2, hr1, mul_one] at hm
          exact hm
        have hp5 : 5 ≤ p := by nlinarith [hp.two_le]
        rw [he2]
        calc
          (2 * 2 + 1) * p = 5 * p := by ring
          _ ≤ p * p := Nat.mul_le_mul_right p hp5
          _ = m := by rw [hr_eq, he2, hr1, mul_one, sq]
      · have hr2 : 2 ≤ r := by omega
        by_cases hp2 : p = 2
        · have hr3 : 3 ≤ r := by
            by_contra h
            have hr_eq2 : r = 2 := by omega
            apply hp_ndvd_r
            rw [hp2, hr_eq2]
          rw [he2, hp2]
          calc
            (2 * 2 + 1) * 2 = 10 := by norm_num
            _ ≤ 4 * r := by omega
            _ = m := by rw [hr_eq, he2, hp2]; norm_num
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          rw [he2]
          calc
            (2 * 2 + 1) * p = 5 * p := by ring
            _ ≤ 2 * (p * p) := by nlinarith
            _ ≤ r * p ^ 2 := by
              rw [sq]
              exact Nat.mul_le_mul_right (p * p) hr2
            _ = m := by rw [hr_eq, mul_comm, he2]
    · by_cases he3 : e = 3
      · by_cases hp2 : p = 2
        · have hr3 : 3 ≤ r := by
            by_contra h
            have hle2 : r ≤ 2 := by omega
            rw [hr_eq, he3, hp2] at hm
            omega
          rw [he3, hp2]
          calc
            (2 * 3 + 1) * 2 = 14 := by norm_num
            _ ≤ 8 * r := by omega
            _ = m := by rw [hr_eq, he3, hp2]; norm_num
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          rw [he3]
          calc
            (2 * 3 + 1) * p = 7 * p := by ring
            _ ≤ p * p * p := by nlinarith
            _ = p ^ 3 := by ring
            _ ≤ p ^ 3 * r := Nat.le_mul_of_pos_right _ hr0
            _ = m := by rw [hr_eq, he3]
      · by_cases he4 : e = 4
        · by_cases hp2 : p = 2
          · have hr2 : 2 ≤ r := by
              by_contra h
              have hr1 : r = 1 := by omega
              rw [hr_eq, he4, hp2, hr1] at hm
              omega
            rw [he4, hp2]
            calc
              (2 * 4 + 1) * 2 = 18 := by norm_num
              _ ≤ 16 * r := by omega
              _ = m := by rw [hr_eq, he4, hp2]; norm_num
          · have hp3 : 3 ≤ p := by have := hp.two_le; omega
            rw [he4]
            calc
              (2 * 4 + 1) * p = 9 * p := by ring
              _ ≤ (p * p * p) * p := by
                have hp3_ge9 : 9 ≤ p * p * p := by nlinarith
                exact Nat.mul_le_mul_right p hp3_ge9
              _ = p ^ 4 := by ring
              _ ≤ p ^ 4 * r := Nat.le_mul_of_pos_right _ hr0
              _ = m := by rw [hr_eq, he4]
        · have he5 : 5 ≤ e := by omega
          have h2 : 2 * e + 1 ≤ 2 ^ (e - 1) := two_pow_sub_one_ge e he5
          have hp_pow : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp.two_le (e - 1)
          have he_split : p ^ e = p ^ (e - 1) * p := by
            have : e = (e - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          calc
            (2 * e + 1) * p ≤ p ^ (e - 1) * p := Nat.mul_le_mul_right p (h2.trans hp_pow)
            _ = p ^ e := he_split.symm
            _ ≤ p ^ e * r := Nat.le_mul_of_pos_right _ hr0
            _ = m := hr_eq.symm

private lemma prod_dvd_of_pairwise_coprime (t : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hcop : (t : Set ℕ).Pairwise fun p q => Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ t, f p ∣ x) : (∏ p ∈ t, f p) ∣ x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hcop_at : Nat.Coprime (f a) (∏ p ∈ t, f p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hp) (fun h => hat (h ▸ hp))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih (hcop.mono (Finset.subset_insert a t)) fun p hp => hdvd p (Finset.mem_insert_of_mem hp))

private lemma residue_eq_zero_of_composite {n : ℕ}
    (hn16 : 16 < n + 1) (hnp : ¬ Nat.Prime (n + 1))
    (hn2p : ¬ (2 ∣ (n + 1) ∧ Nat.Prime ((n + 1) / 2))) :
    residue n = 0 := by
  set m := n + 1
  have hm0 : m ≠ 0 := Nat.succ_ne_zero n
  have hdvd_term : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 k,
      m ∣ (k.factorial / j) * (n - k).factorial := by
    intro k hk j hj
    rw [Finset.mem_Icc] at hk hj
    have hdvd_pp : ∀ p ∈ m.primeFactors,
        p ^ (m.factorization p) ∣ (k.factorial / j) * (n - k).factorial := by
      intro p hp_mem
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
      have hbound : (2 * m.factorization p + 1) * p ≤ m :=
        factor_bound_of_not_prime_not_two_prime hn16 hnp hn2p hp_mem
      set e := m.factorization p
      have hdist1 : (2 * e + 1) * p = 2 * (e * p) + p := by ring
      have hdist2 : (e + 1) * p = e * p + p := by ring
      by_cases hk_big : (e + 1) * p ≤ k
      · exact dvd_mul_of_dvd_left
          (pow_dvd_factorial_div_of_mul_le hp.pos hj.1 hj.2 hk_big) _
      · rw [hdist1] at hbound
        rw [hdist2] at hk_big
        have hnk : e * p ≤ n - k := by omega
        exact dvd_mul_of_dvd_right (pow_dvd_factorial_of_mul_le hp.pos hnk) _
    have hprod_eq : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
      (Nat.prod_primeFactors_pow_factorization hm0).symm
    have hcop : (m.primeFactors : Set ℕ).Pairwise
        fun p q => Nat.Coprime (p ^ (m.factorization p)) (q ^ (m.factorization q)) := by
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    have hdvd_prod : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) ∣
        (k.factorial / j) * (n - k).factorial :=
      prod_dvd_of_pairwise_coprime m.primeFactors (fun p => p ^ (m.factorization p)) _
        hcop hdvd_pp
    rwa [hprod_eq] at hdvd_prod
  have hdvd_sum : m ∣ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
      (k.factorial / j) * (n - k).factorial :=
    Finset.dvd_sum fun k hk => Finset.dvd_sum fun j hj => hdvd_term k hk j hj
  unfold residue
  exact Nat.mod_eq_zero_of_dvd hdvd_sum

private lemma harmonic_two_pow_ge (K : ℕ) :
    1 + (K : ℝ) * (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ K), (m : ℝ)⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    let a : ℕ := 2 ^ K + 1
    let b : ℕ := 2 ^ (K + 1)
    have hsplit :
        Finset.Icc (1 : ℕ) b =
          Finset.Icc (1 : ℕ) (2 ^ K) ∪ Finset.Icc a b := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      have hle : 2 ^ K ≤ b := by
        dsimp [b]
        rw [pow_succ']
        omega
      have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      dsimp [a]
      omega
    have hdisj :
        Disjoint (Finset.Icc (1 : ℕ) (2 ^ K)) (Finset.Icc a b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have htail :
        (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹ := by
      have hterm : ∀ m ∈ Finset.Icc a b, ((b : ℕ) : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact inv_anti₀ hm_pos (by exact_mod_cast hm.2)
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_ge
      have hpow : b = 2 * 2 ^ K := by dsimp [b]; rw [pow_succ']
      have hcard : b + 1 - a = 2 ^ K := by dsimp [a]; omega
      rw [hcard] at hsum_ge
      have heq : ((2 ^ K : ℕ) : ℝ) * ((b : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
        dsimp [b]
        push_cast
        rw [pow_succ']
        field_simp [ne_of_gt hpos]
      linarith
    have hsub_eq : Finset.Icc (1 : ℕ) (2 ^ (K + 1)) = Finset.Icc (1 : ℕ) b := rfl
    rw [hsub_eq, hsplit, Finset.sum_union hdisj]
    push_cast
    linarith

private lemma primeFactors_le_self_subset {B : ℕ} {m : ℕ} (hm : m ∈ Finset.Icc 1 B) :
    m.primeFactors ⊆ (Finset.Icc 1 B).filter Nat.Prime := by
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  have hpm : p ≤ m := Nat.le_of_dvd hm_pos hdvd
  exact ⟨⟨hpr.pos, le_trans hpm (Finset.mem_Icc.mp hm).2⟩, hpr⟩

private lemma euler_product_le_inv_harmonic (B : ℕ) (hB : 2 ≤ B) :
    ∏ p ∈ (Finset.Icc (1 : ℕ) B).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤
      (∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹)⁻¹ := by
  classical
  let s : Finset ℕ := (Finset.Icc (1 : ℕ) B).filter Nat.Prime
  have hfac_lhs :
      ∀ p ∈ s,
        (1 - (p : ℝ)⁻¹) * (∑ k ∈ Finset.range (B + 1), ((p : ℝ)⁻¹) ^ k) ≤ 1 := by
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hmul :
        (1 - (p : ℝ)⁻¹) * (∑ k ∈ Finset.range (B + 1), ((p : ℝ)⁻¹) ^ k) =
          1 - ((p : ℝ)⁻¹) ^ (B + 1) := by
      have := geom_sum_mul_neg ((p : ℝ)⁻¹) (B + 1)
      linarith
    rw [hmul]
    have hnonneg : 0 ≤ ((p : ℝ)⁻¹) ^ (B + 1) := pow_nonneg (inv_nonneg.mpr hp_pos.le) _
    linarith
  have hprod_le_one :
      (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ s, ∑ k ∈ Finset.range (B + 1), ((p : ℝ)⁻¹) ^ k) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one ?_ hfac_lhs
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have h1 : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hp1
    have h2 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (B + 1), ((p : ℝ)⁻¹) ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg (inv_nonneg.mpr (by linarith)) k
    exact mul_nonneg h1 h2
  have hprod_ge_harm :
      ∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹ ≤
        ∏ p ∈ s, ∑ k ∈ Finset.range (B + 1), ((p : ℝ)⁻¹) ^ k := by
    rw [Finset.prod_sum]
    let g : ℕ → ∀ a ∈ s, ℕ := fun m a _ => m.factorization a
    let F : (∀ a ∈ s, ℕ) → ℝ := fun f => ∏ p ∈ s.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2)
    have hmaps :
        ∀ m ∈ Finset.Icc (1 : ℕ) B, g m ∈ s.pi (fun _ => Finset.range (B + 1)) := by
      intro m hm
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hpow_le : 2 ^ (m.factorization p) ≤ m := by
        have h1 : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        have h2 : p ^ (m.factorization p) ≤ m :=
          Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p)
        exact h1.trans h2
      have hlt : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
      have hmB : m ≤ B := (Finset.mem_Icc.mp hm).2
      dsimp [g]
      omega
    have hinj :
        Set.InjOn g (Finset.Icc (1 : ℕ) B : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : ∏ p ∈ s, p ^ (m₁.factorization p) = m₁ := by
        have hm₁0 : m₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm₁).1; omega
        have hsub1 :
            ∏ p ∈ m₁.primeFactors, p ^ (m₁.factorization p) =
              ∏ p ∈ s, p ^ (m₁.factorization p) := by
          refine Finset.prod_subset (primeFactors_le_self_subset hm₁) fun p hp_s hp_not => ?_
          have hzero : m₁.factorization p = 0 := by
            by_contra hne
            have hdvd : p ∣ m₁ := (dvd_pow_self p hne).trans (Nat.ordProj_dvd m₁ p)
            exact hp_not (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp_s).2, hdvd, hm₁0⟩)
          rw [hzero, pow_zero]
        exact hsub1.symm.trans (Nat.prod_primeFactors_pow_factorization hm₁0).symm
      have h2 : ∏ p ∈ s, p ^ (m₂.factorization p) = m₂ := by
        have hm₂0 : m₂ ≠ 0 := by have := (Finset.mem_Icc.mp hm₂).1; omega
        have hsub2 :
            ∏ p ∈ m₂.primeFactors, p ^ (m₂.factorization p) =
              ∏ p ∈ s, p ^ (m₂.factorization p) := by
          refine Finset.prod_subset (primeFactors_le_self_subset hm₂) fun p hp_s hp_not => ?_
          have hzero : m₂.factorization p = 0 := by
            by_contra hne
            have hdvd : p ∣ m₂ := (dvd_pow_self p hne).trans (Nat.ordProj_dvd m₂ p)
            exact hp_not (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp_s).2, hdvd, hm₂0⟩)
          rw [hzero, pow_zero]
        exact hsub2.symm.trans (Nat.prod_primeFactors_pow_factorization hm₂0).symm
      rw [← h1, ← h2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congrArg (fun f => f p hp) heq
      dsimp [g] at this
      rw [this]
    have hval : ∀ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹ = F (g m) := by
      intro m hm
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      have h1 : ∏ p ∈ s, p ^ (m.factorization p) = m := by
        have hsub_m :
            ∏ p ∈ m.primeFactors, p ^ (m.factorization p) =
              ∏ p ∈ s, p ^ (m.factorization p) := by
          refine Finset.prod_subset (primeFactors_le_self_subset hm) fun p hp_s hp_not => ?_
          have hzero : m.factorization p = 0 := by
            by_contra hne
            have hdvd : p ∣ m := (dvd_pow_self p hne).trans (Nat.ordProj_dvd m p)
            exact hp_not (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp_s).2, hdvd, hm0⟩)
          rw [hzero, pow_zero]
        exact hsub_m.symm.trans (Nat.prod_primeFactors_pow_factorization hm0).symm
      have hreal : (m : ℝ) = ∏ p ∈ s, (p : ℝ) ^ (m.factorization p) := by
        exact_mod_cast h1.symm
      have hattach :
          F (g m) = (∏ p ∈ s, (p : ℝ) ^ (m.factorization p))⁻¹ := by
        dsimp [F, g]
        have hsimp :
            ∏ p ∈ s.attach, ((p.1 : ℝ)⁻¹) ^ (m.factorization p.1) =
              ∏ p ∈ s, ((p : ℝ)⁻¹) ^ (m.factorization p) :=
          Finset.prod_attach s (fun p => ((p : ℝ)⁻¹) ^ (m.factorization p))
        rw [hsimp]
        simp_rw [inv_pow]
        rw [Finset.prod_inv_distrib]
      rw [hattach, ← hreal]
    calc
      ∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹
          = ∑ m ∈ Finset.Icc (1 : ℕ) B, F (g m) := Finset.sum_congr rfl hval
      _ = ∑ f ∈ (Finset.Icc (1 : ℕ) B).image g, F f :=
        (Finset.sum_image fun a ha b hb heq => hinj ha hb heq).symm
      _ ≤ ∑ f ∈ s.pi (fun _ => Finset.range (B + 1)), F f := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
          exact hmaps m hm
        · intro f _ _
          exact Finset.prod_nonneg fun ⟨p, hp⟩ _ =>
            pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _
  have hprod_pos : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ hp1
  have hharm_pos : 0 < ∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹ := by
    refine Finset.sum_pos (fun m hm => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    exact inv_pos.mpr (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
  have hmul_le : (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) * (∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hprod_ge_harm hprod_pos).trans hprod_le_one
  have hdiv := div_le_div_of_nonneg_right hmul_le hharm_pos.le
  rw [mul_div_cancel_right₀ _ (ne_of_gt hharm_pos), one_div] at hdiv
  exact hdiv

private lemma prime_density_zero :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 + (K : ℝ) * (1 / 2))⁻¹ < ε / 2 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
    refine ⟨K, ?_⟩
    have hK_pos : 0 < 1 + (K : ℝ) * (1 / 2) := by positivity
    rw [inv_eq_one_div, div_lt_iff₀ hK_pos]
    rw [div_lt_iff₀ hε] at hK
    nlinarith
  let B := 2 ^ K + 1
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  let s : Finset ℕ := (Finset.Icc 1 B).filter Nat.Prime
  let P : ℕ := ∏ p ∈ s, p
  have hP_pos : 0 < P :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hprod_lt : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) < ε / 2 := by
    have h1 := euler_product_le_inv_harmonic B hB2
    have h2 :
        ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ K), (m : ℝ)⁻¹ ≤
          ∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      exact ⟨hm.1, le_trans hm.2 (by omega)⟩
    have h3 : 1 + (K : ℝ) * (1 / 2) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹ :=
      (harmonic_two_pow_ge K).trans h2
    have hpos : 0 < 1 + (K : ℝ) * (1 / 2 : ℝ) := by positivity
    have h4 : (∑ m ∈ Finset.Icc (1 : ℕ) B, (m : ℝ)⁻¹)⁻¹ ≤ (1 + (K : ℝ) * (1 / 2))⁻¹ :=
      inv_anti₀ hpos h3
    exact lt_of_le_of_lt (h1.trans h4) hK
  have htot_eq : (Nat.totient P : ℝ) / (P : ℝ) = ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have htot_prod : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
        (Nat.totient (∏ p ∈ t, p) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        have ha_pr : Nat.Prime a := ht a (Finset.mem_insert_self a t)
        have ht_pr : ∀ p ∈ t, Nat.Prime p := fun p hp => ht p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_pr (ht_pr p hp)).mpr (fun h => hat (h ▸ hp))
        rw [Finset.prod_insert hat, Nat.totient_mul hcop, Nat.totient_prime ha_pr]
        rw [Nat.cast_mul, ih ht_pr, Nat.cast_sub ha_pr.pos, Nat.cast_one, Finset.prod_insert hat]
    rw [htot_prod s fun p hp => (Finset.mem_filter.mp hp).2]
    have hP_cast : (P : ℝ) = ∏ p ∈ s, (p : ℝ) := by
      dsimp [P]
      rw [Nat.cast_prod]
    rw [hP_cast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
    field_simp [hp0]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((B : ℝ) + (P : ℝ)) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hcard_le :
      ((Finset.Icc 1 N).filter Nat.Prime).card ≤ B + (N / P + 1) * Nat.totient P := by
    have hsplit :
        ((Finset.Icc 1 N).filter Nat.Prime) ⊆
          Finset.Icc 1 B ∪ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m P) := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨hq1, hqN⟩, hq_pr⟩
      rw [Finset.mem_union]
      by_cases hqB : q ≤ B
      · exact Or.inl (Finset.mem_Icc.mpr ⟨hq1, hqB⟩)
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqN⟩, ?_⟩)
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_le : p ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        exact (Nat.coprime_primes hq_pr hp_pr).mpr (by omega)
    have hcop_card :
        ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m P)).card ≤
          (N / P + 1) * Nat.totient P := by
      let mapfn : ℕ → ℕ × ℕ := fun m => (m / P, m % P)
      have hinj :
          Set.InjOn mapfn ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m P) : Set ℕ) := by
        intro m₁ _ m₂ _ heq
        have h1 : m₁ / P = m₂ / P := congrArg Prod.fst heq
        have h2 : m₁ % P = m₂ % P := congrArg Prod.snd heq
        rw [← Nat.div_add_mod m₁ P, ← Nat.div_add_mod m₂ P, h1, h2]
      have hmaps :
          Set.MapsTo mapfn ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m P) : Set ℕ)
            (((Finset.range (N / P + 1) ×ˢ
              (Finset.range P).filter (fun r => Nat.Coprime r P)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro m hm
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
          Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2), Nat.mod_lt m hP_pos, ?_⟩
        dsimp only [mapfn]
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec P m]
        exact hm.2.symm.gcd_eq_one
      have hcard_box := Finset.card_le_card_of_injOn mapfn hmaps hinj
      rw [Finset.card_product, Finset.card_range] at hcard_box
      have htot : ((Finset.range P).filter (fun r => Nat.Coprime r P)).card = Nat.totient P := by
        rw [Nat.totient_eq_card_coprime]
        congr 1
        ext r
        simp [Nat.coprime_comm]
      rwa [htot] at hcard_box
    calc
      ((Finset.Icc 1 N).filter Nat.Prime).card
          ≤ (Finset.Icc 1 B ∪ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m P)).card :=
        Finset.card_le_card hsplit
      _ ≤ (Finset.Icc 1 B).card + ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m P)).card :=
        Finset.card_union_le _ _
      _ ≤ B + (N / P + 1) * Nat.totient P := by
        rw [Nat.card_Icc]
        omega
  have hreal_bound :
      (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) / (N : ℝ) ≤
        ((B : ℝ) + (P : ℝ)) / (N : ℝ) + (Nat.totient P : ℝ) / (P : ℝ) := by
    have hdiv_le : ((N / P : ℕ) : ℝ) ≤ (N : ℝ) / (P : ℝ) := by
      have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
      rw [le_div_iff₀ hP_posR]
      exact_mod_cast Nat.div_mul_le_self N P
    have htot_le : (Nat.totient P : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
    have h1 : (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) ≤
        (B : ℝ) + (((N : ℝ) / (P : ℝ)) + 1) * (Nat.totient P : ℝ) := by
      have hc : (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) ≤
          (B : ℝ) + (((N / P : ℕ) : ℝ) + 1) * (Nat.totient P : ℝ) := by
        exact_mod_cast hcard_le
      nlinarith [show (0 : ℝ) ≤ (Nat.totient P : ℝ) from Nat.cast_nonneg _]
    have h2 : (((N : ℝ) / (P : ℝ)) + 1) * (Nat.totient P : ℝ) ≤
        (N : ℝ) * ((Nat.totient P : ℝ) / (P : ℝ)) + (P : ℝ) := by
      have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
      have hmul : ((N : ℝ) / (P : ℝ)) * (Nat.totient P : ℝ) =
          (N : ℝ) * ((Nat.totient P : ℝ) / (P : ℝ)) := by ring
      nlinarith
    rw [div_le_iff₀ hN_pos]
    have hmulR :
        (((B : ℝ) + (P : ℝ)) / (N : ℝ) + (Nat.totient P : ℝ) / (P : ℝ)) * (N : ℝ) =
          (B : ℝ) + (P : ℝ) + (N : ℝ) * ((Nat.totient P : ℝ) / (P : ℝ)) := by
      field_simp [ne_of_gt hN_pos]
    linarith
  have hsmall : ((B : ℝ) + (P : ℝ)) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have hBP_pos : 0 < (B : ℝ) + (P : ℝ) := by positivity
    have hlt0 : 2 * ((B : ℝ) + (P : ℝ)) / ε < (N : ℝ) := lt_of_lt_of_le hN₀ hN0
    rw [div_lt_iff₀ hε] at hlt0
    linarith
  have hval_nonneg : 0 ≤ (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) / (N : ℝ) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nonneg]
  linarith

private lemma solve_main :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have hcard_le :
      ∀ N : ℕ,
        ((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
          16 + 2 * ((Finset.Icc 1 (N + 1)).filter Nat.Prime).card := by
    intro N
    let S := (Finset.Icc 1 N).filter (fun n => residue n ≠ 0)
    let S₁ := S.filter (fun n => n + 1 ≤ 16)
    let S₂ := S.filter (fun n => Nat.Prime (n + 1))
    let S₃ := S.filter (fun n => 2 ∣ (n + 1) ∧ Nat.Prime ((n + 1) / 2))
    have hsub : S ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃]
      by_cases h16 : n + 1 ≤ 16
      · exact Or.inl ⟨hn, h16⟩
      · by_cases hp : Nat.Prime (n + 1)
        · exact Or.inr (Or.inl ⟨hn, hp⟩)
        · by_cases h2p : 2 ∣ (n + 1) ∧ Nat.Prime ((n + 1) / 2)
          · exact Or.inr (Or.inr ⟨hn, h2p⟩)
          · have hres := (Finset.mem_filter.mp hn).2
            exact absurd (residue_eq_zero_of_composite (by omega) hp h2p) hres
    have h1 : S₁.card ≤ 16 := by
      have hsub1 : S₁ ⊆ Finset.Icc 1 16 := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1).1, by omega⟩
      exact (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc])
    have h2 : S₂.card ≤ ((Finset.Icc 1 (N + 1)).filter Nat.Prime).card := by
      refine Finset.card_le_card_of_injOn (· + 1) ?_ (fun a _ b _ h => by dsimp at h; omega)
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1 with ⟨hn1, hnN⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, hn'.2⟩
    have h3 : S₃.card ≤ ((Finset.Icc 1 (N + 1)).filter Nat.Prime).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n + 1) / 2) ?_ ?_
      · intro n hn
        have hn' := Finset.mem_filter.mp hn
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1 with ⟨hn1, hnN⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hn'.2.2.pos, ?_⟩, hn'.2.2⟩
        have hdiv : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self _ _
        dsimp only
        omega
      · intro a ha b hb heq
        have ha2 : 2 ∣ a + 1 := (Finset.mem_filter.mp ha).2.1
        have hb2 : 2 ∣ b + 1 := (Finset.mem_filter.mp hb).2.1
        have hmul : 2 * ((a + 1) / 2) = 2 * ((b + 1) / 2) := congrArg (2 * ·) heq
        rw [Nat.mul_div_cancel' ha2, Nat.mul_div_cancel' hb2] at hmul
        omega
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hu2 := Finset.card_union_le S₂ S₃
    change S.card ≤ 16 + 2 * ((Finset.Icc 1 (N + 1)).filter Nat.Prime).card
    omega
  have hshift :
      Tendsto (fun N : ℕ =>
        (16 : ℝ) / (N : ℝ) +
          2 * ((((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / ((N + 1 : ℕ) : ℝ)) *
            (((N + 1 : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 0) := by
    have h16 : Tendsto (fun N : ℕ => (16 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hp : Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      prime_density_zero.comp (tendsto_add_atTop_nat 1)
    have hrat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hrewrite :
          (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
            (fun N : ℕ => 1 + 1 / (N : ℝ)) := by
        rw [Filter.EventuallyEq, eventually_atTop]
        refine ⟨1, fun N hN => ?_⟩
        have hN_pos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hN_pos]
      refine Tendsto.congr' (Filter.EventuallyEq.symm hrewrite) ?_
      have hinv : Tendsto (fun N : ℕ => 1 + (1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using hinv
    have hmul :
        Tendsto (fun N : ℕ =>
          (16 : ℝ) / (N : ℝ) +
            2 * ((((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / ((N + 1 : ℕ) : ℝ)) *
              (((N + 1 : ℕ) : ℝ) / (N : ℝ)))
          atTop (𝓝 (0 + 2 * 0 * 1)) :=
      h16.add ((tendsto_const_nhds.mul hp).mul hrat)
    simpa using hmul
  refine squeeze_zero' ?_ ?_ hshift
  · exact Eventually.of_forall fun N => by positivity
  · rw [eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1)
    have hleR :
        (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
          16 + 2 * (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hcard_le N
    have hle_div :
        (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) / (N : ℝ) ≤
          (16 + 2 * (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hleR hN_pos.le
    have heq :
        (16 + 2 * (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ)) / (N : ℝ) =
          (16 : ℝ) / (N : ℝ) +
            2 * ((((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / ((N + 1 : ℕ) : ℝ)) *
              (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      field_simp [ne_of_gt hN_pos, ne_of_gt hN1_pos]
    linarith

end OMA.P_oeis_a091529

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main :=
  OMA.P_oeis_a091529.solve_main
