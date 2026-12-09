import OMAStatements.S_mo_184712
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

-- Credit: @nithinlw
-- Proves both parts of OMA.S_mo_184712.main:
-- 1. Exact Gram matrix diag(2^-i) + 11^T and unique OLS solution.
-- 2. Superpolynomial denominator bit length via Erdős-Chebyshev prime product
--    lower bound on (2^m, 2^(m+1)) and pigeonhole over binary popcounts.

namespace OMA.Proof_mo_184712

open Finset BigOperators
open OMA.S_mo_184712

/-! ### Part 1: Normal equations -/

private lemma rhs_eq_one {N : ℕ} (i : Fin N) : rhs i = 1 := by
  dsimp only [rhs]
  rw [Fintype.sum_option]
  have hsome : ∑ x : Fin N × Bool, design (some x) i * response (some x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [response]
  rw [hsome, add_zero]
  simp [design, response]

private lemma diag_sq_sum (i : ℕ) :
    (diagEntry i false) ^ 2 + (diagEntry i true) ^ 2 = 1 / (2 : ℚ) ^ i := by
  dsimp only [diagEntry]
  rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod : i % 2 = 0 := by omega
    have hdiv : (i + 1) / 2 = t := by omega
    simp only [hmod, hdiv, zero_ne_one, or_false, ↓reduceIte, Bool.true_eq_false]
    rw [ht, ← two_mul, mul_comm 2 t, pow_mul]
    have h4 : ((2 : ℚ) ^ t) ^ 2 = (2 : ℚ) ^ (t * 2) := by rw [← pow_mul]
    field_simp
    ring
  · have hmod : i % 2 = 1 := by omega
    have hdiv : (i + 1) / 2 = t + 1 := by omega
    simp only [hmod, hdiv, or_true, ↓reduceIte]
    rw [ht, pow_succ (2 : ℚ) (2 * t), mul_comm 2 t, pow_mul, pow_succ (2 : ℚ) t]
    field_simp
    ring

private lemma gram_eq {N : ℕ} (i j : Fin N) :
    gram i j = 1 + if i = j then 1 / (2 : ℚ) ^ i.val else 0 := by
  dsimp only [gram]
  rw [Fintype.sum_option]
  simp only [design, mul_one]
  congr 1
  rw [Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp only [↓reduceIte, Fintype.sum_bool, ← sq]
      rw [add_comm]
      exact diag_sq_sum i.val
    · intro x _ hxi
      simp [hxi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · simp [hxi]

private lemma mass_nonneg {N : ℕ} (S : Finset (Fin N)) : (0 : ℚ) ≤ mass S := by
  dsimp only [mass]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private lemma normalEq_iff {m : ℕ} (S : Finset (Fin m)) (b : Fin m → ℚ) :
    NormalEq S b ↔ b = candidate S := by
  have hden_pos : (0 : ℚ) < 1 + mass S := by linarith [mass_nonneg S]
  have hden_ne : (1 + mass S : ℚ) ≠ 0 := ne_of_gt hden_pos
  constructor
  · rintro ⟨hout, hin⟩
    let T : ℚ := ∑ j ∈ S, b j
    have hbi : ∀ i ∈ S, b i = (2 : ℚ) ^ i.val * (1 - T) := by
      intro i hi
      have h1 := hin i hi
      rw [rhs_eq_one] at h1
      have hsum : ∑ j ∈ S, gram i j * b j = T + (1 / (2 : ℚ) ^ i.val) * b i := by
        have : ∀ j ∈ S, gram i j * b j = b j + if j = i then (1 / (2 : ℚ) ^ i.val) * b j else 0 := by
          intro j _
          rw [gram_eq]
          by_cases hji : j = i
          · subst hji; simp; ring
          · have hij : i ≠ j := Ne.symm hji
            simp [hij, hji]
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' S i, if_pos hi]
      rw [hsum] at h1
      have h2pos : (2 : ℚ) ^ i.val ≠ 0 := by positivity
      field_simp [h2pos] at h1 ⊢
      linarith
    have hT : T = mass S * (1 - T) := by
      change ∑ j ∈ S, b j = mass S * (1 - T)
      rw [Finset.sum_congr rfl hbi, ← Finset.sum_mul]
      rfl
    have h1T : 1 - T = 1 / (1 + mass S) := by
      field_simp [hden_ne]; linarith
    funext i
    dsimp only [candidate]
    by_cases hi : i ∈ S
    · rw [if_pos hi, hbi i hi, h1T]; ring
    · rw [if_neg hi, hout i hi]
  · rintro rfl
    refine ⟨fun i hi => by simp [candidate, hi], fun i hi => ?_⟩
    rw [rhs_eq_one]
    have hsum_cand : ∑ j ∈ S, candidate S j = mass S / (1 + mass S) := by
      have : ∀ j ∈ S, candidate S j = (2 : ℚ) ^ j.val / (1 + mass S) := fun j hj => by
        simp [candidate, hj]
      rw [Finset.sum_congr rfl this, ← Finset.sum_div]; rfl
    have hsum : ∑ j ∈ S, gram i j * candidate S j =
        (∑ j ∈ S, candidate S j) + (1 / (2 : ℚ) ^ i.val) * candidate S i := by
      have : ∀ j ∈ S, gram i j * candidate S j =
          candidate S j + if j = i then (1 / (2 : ℚ) ^ i.val) * candidate S j else 0 := by
        intro j _
        rw [gram_eq]
        by_cases hji : j = i
        · subst hji; simp; ring
        · have hij : i ≠ j := Ne.symm hji
          simp [hij, hji]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' S i, if_pos hi]
    rw [hsum, hsum_cand]
    simp only [candidate, if_pos hi]
    have h2pos : (2 : ℚ) ^ i.val ≠ 0 := by positivity
    field_simp [hden_ne, h2pos]
    ring

/-! ### Part 2: Prime survival and Erdős-Chebyshev lower bound -/

private def maskOf (m u : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => Nat.testBit u i.val)

private lemma sum_two_pow_maskOf {m u : ℕ} (hu : u < 2 ^ m) :
    ∑ i ∈ maskOf m u, 2 ^ i.val = u := by
  induction m generalizing u with
  | zero =>
    have : u = 0 := by omega
    subst this; simp [maskOf]
  | succ m ih =>
    have hdiv : u / 2 < 2 ^ m := by omega
    have hrec := ih hdiv
    -- Split maskOf (m + 1) u into bit 0 and bits > 0
    have hsplit : ∑ i ∈ maskOf (m + 1) u, 2 ^ i.val =
        (if Nat.testBit u 0 then 1 else 0) + 2 * ∑ i ∈ maskOf m (u / 2), 2 ^ i.val := by
      have h1 : ∑ i ∈ maskOf (m + 1) u, 2 ^ i.val =
          ∑ i : Fin (m + 1), if Nat.testBit u i.val then 2 ^ i.val else 0 := by
        rw [maskOf, Finset.sum_filter]
      have h2 : ∑ i ∈ maskOf m (u / 2), 2 ^ i.val =
          ∑ i : Fin m, if Nat.testBit (u / 2) i.val then 2 ^ i.val else 0 := by
        rw [maskOf, Finset.sum_filter]
      rw [h1, h2, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hbit : Nat.testBit u (i.val + 1) = Nat.testBit (u / 2) i.val := by
        rw [Nat.testBit_succ]
      rw [hbit]
      split_ifs <;> ring
    rw [hsplit, hrec]
    have hbit0 : (if Nat.testBit u 0 then 1 else 0) = u % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h]
    rw [hbit0]; omega

private lemma mask_mass_lt {m : ℕ} (S : Finset (Fin (m + 1))) :
    (∑ j ∈ S, 2 ^ j.val) < 2 ^ (m + 1) := by
  calc ∑ j ∈ S, 2 ^ j.val
      ≤ ∑ j : Fin (m + 1), 2 ^ j.val :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ j ∈ Finset.range (m + 1), 2 ^ j := Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) (m + 1)
    _ = 2 ^ (m + 1) - 1 := by
        clear S
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
          omega
    _ < 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
        omega

private lemma sum_two_pow_inj {m : ℕ} {A B : Finset (Fin m)}
    (heq : ∑ j ∈ A, 2 ^ j.val = ∑ j ∈ B, 2 ^ j.val) : A = B := by
  induction m with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hsplit : ∀ X : Finset (Fin (m + 1)), ∑ j ∈ X, 2 ^ j.val =
        (if (0 : Fin (m + 1)) ∈ X then 1 else 0) +
        2 * ∑ j ∈ (Finset.univ.filter fun j : Fin m => j.succ ∈ X), 2 ^ j.val := by
      intro X
      rw [← Finset.univ_inter X, ← Finset.sum_ite_mem, Fin.sum_univ_succ, Finset.sum_filter, Finset.mul_sum]
      simp only [Finset.univ_inter, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [hsplit A, hsplit B] at heq
    have h0 : (0 : Fin (m + 1)) ∈ A ↔ (0 : Fin (m + 1)) ∈ B := by
      by_cases ha : (0 : Fin (m + 1)) ∈ A <;> by_cases hb : (0 : Fin (m + 1)) ∈ B <;>
        simp [ha, hb] at heq ⊢ <;> omega
    have hrest : ∑ j ∈ (Finset.univ.filter fun j : Fin m => j.succ ∈ A), 2 ^ j.val =
        ∑ j ∈ (Finset.univ.filter fun j : Fin m => j.succ ∈ B), 2 ^ j.val := by
      by_cases ha : (0 : Fin (m + 1)) ∈ A
      · have hb := h0.mp ha; simp [ha, hb] at heq; omega
      · have hb : (0 : Fin (m + 1)) ∉ B := fun h => ha (h0.mpr h)
        simp [ha, hb] at heq; omega
    have hsub := ih hrest
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    have := Finset.ext_iff.mp hsub j
    simpa using this

private lemma not_dvd_sum_den {ι : Type*} (s : Finset ι) (f : ι → ℚ) {p : ℕ} (hp : p.Prime)
    (h : ∀ x ∈ s, ¬ p ∣ (f x).den) : ¬ p ∣ (∑ x ∈ s, f x).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ¬ p ∣ (f a).den := h a (Finset.mem_insert_self a s)
    have h2 : ¬ p ∣ (∑ x ∈ s, f x).den := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    intro hdvd
    have hmul : (f a + ∑ x ∈ s, f x).den ∣ (f a).den * (∑ x ∈ s, f x).den := Rat.add_den_dvd _ _
    rcases hp.dvd_mul.mp (hdvd.trans hmul) with hpa | hps
    · exact h1 hpa
    · exact h2 hps

private lemma prime_dvd_coordinateAverage_den {m k p : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (hk : (maskOf m (p - 1 - 2 ^ m)).card + 1 = k) :
    p ∣ (coordinateAverage (N := m + 1) k (Fin.last m)).den := by
  classical
  let u := p - 1 - 2 ^ m
  have hu_lt : u < 2 ^ m := by dsimp [u]; omega
  let T : Finset (Fin m) := maskOf m u
  let S0 : Finset (Fin (m + 1)) := insert (Fin.last m) (T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
  have hlast_not : Fin.last m ∉ T.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
    simp [Fin.castSucc_ne_last]
  have hS0_card : S0.card = k := by
    rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map]; omega
  have hS0_mem : S0 ∈ allOfSize (m + 1) k := by
    rw [allOfSize, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hS0_card⟩
  have hS0_mass : 1 + mass S0 = (p : ℚ) := by
    dsimp only [mass, S0]
    rw [Finset.sum_insert hlast_not, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Fin.val_last, Fin.val_castSucc]
    have hsum_nat : ∑ j ∈ T, 2 ^ j.val = u := sum_two_pow_maskOf hu_lt
    have hsum_rat : ∑ j ∈ T, (2 : ℚ) ^ j.val = (u : ℚ) := by exact_mod_cast hsum_nat
    rw [hsum_rat]
    have hp_eq : (p : ℚ) = 1 + (2 : ℚ) ^ m + (u : ℚ) := by
      have : p = 1 + 2 ^ m + u := by dsimp [u]; omega
      exact_mod_cast this
    linarith
  have hcand_S0 : candidate S0 (Fin.last m) = (2 : ℚ) ^ m / (p : ℚ) := by
    dsimp only [candidate]
    rw [if_pos (Finset.mem_insert_self _ _), Fin.val_last, hS0_mass]
  let R : ℚ := ∑ S ∈ (allOfSize (m + 1) k).erase S0, candidate S (Fin.last m)
  have hR_not_dvd : ¬ p ∣ R.den := by
    apply not_dvd_sum_den _ _ hp
    intro S hS
    have hne : S ≠ S0 := Finset.ne_of_mem_erase hS
    dsimp only [candidate]
    by_cases hlast : Fin.last m ∈ S
    · rw [if_pos hlast]
      let dNat : ℕ := 1 + ∑ j ∈ S, 2 ^ j.val
      have hd_eq : (1 + mass S : ℚ) = (dNat : ℚ) := by
        dsimp only [mass, dNat]; push_cast; rfl
      rw [hd_eq]
      have hd_ne_p : dNat ≠ p := by
        intro heq
        apply hne
        apply sum_two_pow_inj
        have hS0_nat : 1 + ∑ j ∈ S0, 2 ^ j.val = p := by
          have : (1 + mass S0 : ℚ) = ((1 + ∑ j ∈ S0, 2 ^ j.val : ℕ) : ℚ) := by
            dsimp only [mass]; push_cast; rfl
          rw [hS0_mass] at this
          exact_mod_cast this.symm
        omega
      have hd_pos : 0 < dNat := by dsimp [dNat]; omega
      have hd_lt : dNat < 2 * p := by
        have hlt := mask_mass_lt S
        dsimp [dNat]; omega
      have hnot_dvd_d : ¬ p ∣ dNat := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · simp at ht; exact hd_ne_p ht
        · nlinarith
      intro hdvd
      have hrat_eq : ((2 : ℚ) ^ (Fin.last m).val / (dNat : ℚ)) = ((2 ^ m : ℤ) : ℚ) / (dNat : ℚ) := by
        simp [Fin.val_last]
      rw [hrat_eq] at hdvd
      have hmul : (((2 ^ m : ℤ) : ℚ) / (dNat : ℚ)).den ∣ dNat := by
        have hq := Rat.mul_den_eq_num (((2 ^ m : ℤ) : ℚ) / (dNat : ℚ))
        have hden_ne : (dNat : ℚ) ≠ 0 := by positivity
        have hdiv : ((2 ^ m : ℤ) : ℚ) / (dNat : ℚ) = Rat.divInt (2 ^ m : ℤ) dNat := by
          rw [Rat.divInt_eq_div]; push_cast; rfl
        rw [hdiv]
        exact_mod_cast Rat.den_dvd (2 ^ m : ℤ) dNat
      exact hnot_dvd_d (hdvd.trans hmul)
    · rw [if_neg hlast]; simp [hp.ne_one]
  -- Now coordinateAverage = ((2^m / p) + R) / M where M = (allOfSize (m+1) k).card > 0
  let M : ℕ := (allOfSize (m + 1) k).card
  have hM_pos : 0 < M := Finset.card_pos.mpr ⟨S0, hS0_mem⟩
  have havg : coordinateAverage (N := m + 1) k (Fin.last m) = ((2 : ℚ) ^ m / (p : ℚ) + R) / (M : ℚ) := by
    dsimp only [coordinateAverage, M, R]
    rw [← Finset.add_sum_erase _ _ hS0_mem, hcand_S0]
  let q := coordinateAverage (N := m + 1) k (Fin.last m)
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = ((2 : ℚ) ^ m / (p : ℚ) + (R.num : ℚ) / (R.den : ℚ)) / (M : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den]
    exact havg
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hRden_ne : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_nz
  have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hqden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hcrossQ : (q.num : ℚ) * (p : ℚ) * (R.den : ℚ) * (M : ℚ) =
      (q.den : ℚ) * ((2 : ℚ) ^ m * (R.den : ℚ) + (R.num : ℚ) * (p : ℚ)) := by
    field_simp [hp_ne, hRden_ne, hM_ne, hqden_ne] at hq_eq
    linarith
  have hcrossZ : q.num * (p : ℤ) * (R.den : ℤ) * (M : ℤ) =
      (q.den : ℤ) * ((2 : ℤ) ^ m * (R.den : ℤ) + R.num * (p : ℤ)) := by
    exact_mod_cast hcrossQ
  have hp_dvd_rhs : (p : ℤ) ∣ (q.den : ℤ) * ((2 : ℤ) ^ m * (R.den : ℤ) + R.num * (p : ℤ)) := by
    rw [← hcrossZ]
    exact ⟨q.num * (R.den : ℤ) * (M : ℤ), by ring⟩
  have hp_dvd_term : (p : ℤ) ∣ (q.den : ℤ) * ((2 : ℤ) ^ m * (R.den : ℤ)) := by
    have : (q.den : ℤ) * ((2 : ℤ) ^ m * (R.den : ℤ)) =
        (q.den : ℤ) * ((2 : ℤ) ^ m * (R.den : ℤ) + R.num * (p : ℤ)) - (p : ℤ) * ((q.den : ℤ) * R.num) := by ring
    rw [this]
    exact dvd_sub hp_dvd_rhs (dvd_mul_right _ _)
  have hp_dvd_nat : p ∣ q.den * (2 ^ m * R.den) := by
    exact_mod_cast hp_dvd_term
  rcases hp.dvd_mul.mp hp_dvd_nat with h1 | h2
  · exact h1
  · rcases hp.dvd_mul.mp h2 with h2pow | hR
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h2pow
      have := Nat.le_of_dvd (by decide) hp2
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      omega
    · exact absurd hR hR_not_dvd

/-! ### Erdős-Chebyshev lower bound on ∏_{p ∈ (n, 2n]} p -/

private lemma centralBinom_le_mul_bertrand_primes (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  have hfull : n.centralBinom = ∏ x ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, f x := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  rw [hfull]
  -- Split primes in [0, 2n] into ≤ 2n/3, (2n/3, n], and (n, 2n]
  let P_all := (Finset.range (2 * n + 1)).filter Nat.Prime
  let P_lo := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let P_hi := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hdisj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P_lo, P_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  have hsub : P_lo ∪ P_hi ⊆ P_all := by
    intro p hp
    simp only [P_lo, P_hi, P_all, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc] at hp ⊢
    rcases hp with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, h3⟩
  have heq_prod : ∏ x ∈ P_all, f x = (∏ x ∈ P_lo, f x) * (∏ x ∈ P_hi, f x) := by
    rw [← Finset.prod_union hdisj]
    symm
    apply Finset.prod_subset hsub
    intro p hp hnot
    simp only [P_all, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc] at hp hnot
    push Not at hnot
    have h1 : 2 * n / 3 + 1 ≤ p := by
      by_contra hlt; exact hnot.1 (by omega) hp.2
    have h2 : p ≤ n := by
      by_contra hgt; exact hnot.2 ⟨by omega, by omega⟩ hp.2
    have h3 : 2 * n < 3 * p := by omega
    dsimp only [f]
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn h2 h3, pow_zero]
  rw [heq_prod]
  apply Nat.mul_le_mul
  · -- Bound ∏ x ∈ P_lo, f x ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3)
    rw [← Finset.prod_filter_mul_prod_filter_not P_lo (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard_icc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc]; omega
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard_icc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.mp h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  · -- Bound ∏ x ∈ P_hi, f x ≤ ∏ x ∈ P_hi, x
    apply Finset.prod_le_prod'
    intro p hp
    simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hsq : 2 * n < p ^ 2 := by nlinarith
    have hle1 : n.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
    exact (Nat.pow_le_pow_right hp.2.one_lt.le hle1).trans (pow_one p).le

private lemma prod_bertrand_primes_ge (m : ℕ) (hm : 20 ≤ m) :
    2 ^ (2 ^ (m - 2)) ≤ ∏ p ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, p := by
  let n := 2 ^ m
  have hn : 2 < n := by
    have : 2 ^ 20 ≤ n := Nat.pow_le_pow_right (by decide) hm
    omega
  have h1 : 4 ^ n ≤ (2 * n + 1) * n.centralBinom := by
    calc 4 ^ n = (2 ^ 2) ^ n := by norm_num
      _ = 2 ^ (2 * n) := by rw [← pow_mul]
      _ = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
      _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), n.centralBinom :=
          Finset.sum_le_sum (fun k _ => by
            simpa [Nat.centralBinom, Nat.mul_div_cancel_left n two_pos] using
              Nat.choose_le_middle k (2 * n))
      _ = (2 * n + 1) * n.centralBinom := by simp
  have h2 := centralBinom_le_mul_bertrand_primes n hn
  have h2n : 2 * n = 2 ^ (m + 1) := by dsimp [n]; rw [pow_succ']
  have h3 : 2 ^ (2 * n) ≤ (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) := by
    calc 2 ^ (2 * n) = (2 ^ 2) ^ n := by rw [← pow_mul]
      _ = 4 ^ n := by norm_num
      _ ≤ (2 * n + 1) * n.centralBinom := h1
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  -- Bound (2 * n + 1) * (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 2 ^ (2 * n - 2 ^ (m - 2))
  have hsqrt : Nat.sqrt (2 * n) ≤ 2 ^ (m / 2 + 1) := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt']
    have hle : 2 * n ≤ (2 ^ (m / 2 + 1)) ^ 2 := by
      rw [h2n, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have hbound1 : 2 * n + 1 ≤ 2 ^ (m + 2) := by
    have h1pow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    rw [h2n, show m + 2 = (m + 1) + 1 by omega, pow_succ]
    omega
  have hbound2 : (2 * n) ^ Nat.sqrt (2 * n) ≤ 2 ^ ((m + 1) * 2 ^ (m / 2 + 1)) := by
    calc (2 * n) ^ Nat.sqrt (2 * n)
        = (2 ^ (m + 1)) ^ Nat.sqrt (2 * n) := by rw [h2n]
      _ = 2 ^ ((m + 1) * Nat.sqrt (2 * n)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((m + 1) * 2 ^ (m / 2 + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hsqrt)
  have hbound3 : 4 ^ (2 * n / 3) ≤ 2 ^ (2 * (2 * n / 3)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hexp_gap : (m + 2) + (m + 1) * 2 ^ (m / 2 + 1) + 2 * (2 * n / 3) + 2 ^ (m - 2) ≤ 2 * n := by
    -- We have 2 * (2 * n / 3) ≤ 4 * n / 3, and 2 ^ (m - 2) = n / 4, leaving 5 * n / 12 ≥ n / 3!
    -- Show (m + 2) + (m + 1) * 2^(m/2 + 1) ≤ 2^(m - 2) for m ≥ 20:
    have hsmall : (m + 2) + (m + 1) * 2 ^ (m / 2 + 1) ≤ 2 ^ (m - 2) := by
      -- Since m + 2 ≤ 2 ^ (m / 2 - 4) for m ≥ 20! Wait: check m = 20: 22 ≤ 2^6 = 64!
      have hlin : m + 2 ≤ 2 ^ (m / 2 - 4) := by
        have hstep : ∀ t : ℕ, 10 ≤ t → 2 * t + 3 ≤ 2 ^ (t - 4) := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            by_cases h10 : t < 10
            · interval_cases t <;> omega
            · have ih1 := iht (by omega)
              rw [show t + 1 - 4 = (t - 4) + 1 by omega, pow_succ]
              omega
        have := hstep (m / 2) (by omega)
        omega
      calc (m + 2) + (m + 1) * 2 ^ (m / 2 + 1)
          ≤ (m + 2) * 2 ^ (m / 2 + 1) + (m + 2) * 2 ^ (m / 2 + 1) := by
            have h1 : 1 ≤ 2 ^ (m / 2 + 1) := Nat.one_le_pow _ _ (by decide)
            nlinarith
        _ = 2 * ((m + 2) * 2 ^ (m / 2 + 1)) := by ring
        _ ≤ 2 * (2 ^ (m / 2 - 4) * 2 ^ (m / 2 + 1)) := by gcongr
        _ = 2 ^ (1 + (m / 2 - 4) + (m / 2 + 1)) := by
            rw [← pow_add, ← pow_succ']; congr 1; omega
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 4 * 2 ^ (m - 2) = n := by
      dsimp [n]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 2) = m by omega]
    omega
  have hpre : (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * 2 ^ (2 ^ (m - 2)) ≤
      2 ^ (2 * n) := by
    calc (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * 2 ^ (2 ^ (m - 2))
        ≤ 2 ^ (m + 2) * (2 ^ ((m + 1) * 2 ^ (m / 2 + 1)) * 2 ^ (2 * (2 * n / 3))) * 2 ^ (2 ^ (m - 2)) := by
          gcongr
      _ = 2 ^ ((m + 2) + (m + 1) * 2 ^ (m / 2 + 1) + 2 * (2 * n / 3) + 2 ^ (m - 2)) := by
          simp only [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) hexp_gap
  have hpos : 0 < (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) := by positivity
  rw [← h2n]
  have h3' : (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * 2 ^ (2 ^ (m - 2)) ≤
      (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    calc _ ≤ 2 ^ (2 * n) := hpre
      _ ≤ _ := by linarith
  exact Nat.le_of_mul_le_mul_left h3' hpos

private lemma two_sq_le_two_pow (s : ℕ) (hs : 7 ≤ s) : 2 * s ^ 2 ≤ 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h7 : s < 7
    · have hs6 : s = 6 := by omega
      subst hs6; norm_num
    · have h7' : 7 ≤ s := by omega
      have hih := ih h7'
      rw [pow_succ]
      have hstep : 2 * (s + 1) ^ 2 ≤ 2 * s ^ 2 * 2 := by nlinarith
      exact hstep.trans (Nat.mul_le_mul_right 2 hih)

end OMA.Proof_mo_184712

theorem OMA.solution : type_of% @OMA.S_mo_184712.main := by
  constructor
  · intro m S b
    exact OMA.Proof_mo_184712.normalEq_iff S b
  · intro C d N
    let s : ℕ := max (C + d + 7) (N + 7)
    have hs7 : 7 ≤ s := by omega
    let m : ℕ := 2 ^ s
    have hm_ge_N : N ≤ m := by
      have : s ≤ 2 ^ s := le_of_lt Nat.lt_two_pow_self
      omega
    have hm20 : 20 ≤ m := by
      have : 2 ^ 7 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs7
      dsimp [m]; omega
    -- Partition primes in (2^m, 2^(m+1)) by popcount j ∈ Finset.range (m + 1)
    let P_all := (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
    let P_class (j : ℕ) := P_all.filter (fun p => (OMA.Proof_mo_184712.maskOf m (p - 1 - 2 ^ m)).card = j)
    have hprod_eq : ∏ p ∈ P_all, p = ∏ j ∈ Finset.range (m + 1), ∏ p ∈ P_class j, p := by
      rw [← Finset.prod_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, P_class, Finset.mem_filter]
        constructor
        · intro hp
          refine ⟨(OMA.Proof_mo_184712.maskOf m (p - 1 - 2 ^ m)).card, ?_, hp, rfl⟩
          have hcard : (OMA.Proof_mo_184712.maskOf m (p - 1 - 2 ^ m)).card ≤ m := by
            simpa using Finset.card_le_univ (OMA.Proof_mo_184712.maskOf m (p - 1 - 2 ^ m))
          omega
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [P_class, Finset.mem_filter] at h1 h2
        exact hij (h1.2.symm.trans h2.2)
    -- Pigeonhole: ∃ j < m + 1 with (∏ p ∈ P_class j, p) ^ (m + 1) ≥ 2 ^ (2 ^ (m - 2))
    have hex_j : ∃ j ∈ Finset.range (m + 1), 2 ^ (2 ^ (m - 2)) ≤ (∏ p ∈ P_class j, p) ^ (m + 1) := by
      by_contra hall
      push Not at hall
      have hprod_lt : (∏ j ∈ Finset.range (m + 1), ∏ p ∈ P_class j, p) ^ (m + 1) <
          (2 ^ (2 ^ (m - 2))) ^ (m + 1) := by
        rw [← Finset.prod_pow]
        calc ∏ j ∈ Finset.range (m + 1), (∏ p ∈ P_class j, p) ^ (m + 1)
            < ∏ _j ∈ Finset.range (m + 1), 2 ^ (2 ^ (m - 2)) :=
              Finset.prod_lt_prod_of_nonempty
                (fun j _ => pow_pos (Finset.prod_pos fun p hp => by
                  simp only [P_class, P_all, Finset.mem_filter] at hp; exact hp.1.2.pos) _)
                (fun j hj => hall j hj) ⟨0, Finset.mem_range.mpr (by omega)⟩
          _ = (2 ^ (2 ^ (m - 2))) ^ (m + 1) := by simp
      have hge := OMA.Proof_mo_184712.prod_bertrand_primes_ge m hm20
      rw [← hprod_eq] at hprod_lt
      have hpow_ge : (2 ^ (2 ^ (m - 2))) ^ (m + 1) ≤ (∏ p ∈ P_all, p) ^ (m + 1) :=
        Nat.pow_le_pow_left hge (m + 1)
      omega
    rcases hex_j with ⟨j, hj, hpow_ge⟩
    rw [Finset.mem_range] at hj
    refine ⟨m, hm_ge_N, j + 1, by omega, by omega, ?_⟩
    let den := (OMA.S_mo_184712.coordinateAverage (N := m + 1) (j + 1) (Fin.last m)).den
    have hdvd : (∏ p ∈ P_class j, p) ∣ den := by
      apply Finset.prod_primes_dvd
      · intro p hp
        simp only [P_class, P_all, Finset.mem_filter] at hp
        exact hp.1.2.prime
      · intro p hp
        simp only [P_class, P_all, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hlt_top : p < 2 ^ (m + 1) := by
          rcases eq_or_lt_of_le hp.1.1.2 with rfl | hlt
          · exfalso
            have h2dvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
            have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1.2).mp h2dvd
            have : 4 ≤ 2 ^ (m + 1) := by
              have : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            omega
          · exact hlt
        exact OMA.Proof_mo_184712.prime_dvd_coordinateAverage_den (by omega) hp.1.2 hp.1.1.1 hlt_top
          (by omega)
    have hden_pos : 0 < den := Rat.den_pos _
    have hprod_le_den : ∏ p ∈ P_class j, p ≤ den := Nat.le_of_dvd hden_pos hdvd
    have hden_lt : den < 2 ^ (Nat.log2 den + 1) := by
      have h1 : den ≠ 0 := hden_pos.ne'
      exact (Nat.log2_lt h1).mp (Nat.lt_succ_self _)
    have hbig : 2 ^ (m - 2) < (Nat.log2 den + 1) * (m + 1) := by
      have hlt_pow : 2 ^ (2 ^ (m - 2)) < 2 ^ ((Nat.log2 den + 1) * (m + 1)) := by
        calc 2 ^ (2 ^ (m - 2)) ≤ (∏ p ∈ P_class j, p) ^ (m + 1) := hpow_ge
          _ ≤ den ^ (m + 1) := Nat.pow_le_pow_left hprod_le_den (m + 1)
          _ < (2 ^ (Nat.log2 den + 1)) ^ (m + 1) := Nat.pow_lt_pow_left hden_lt (by omega)
          _ = 2 ^ ((Nat.log2 den + 1) * (m + 1)) := by rw [← pow_mul]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
    -- Show C * (m + 2) ^ d * (m + 1) ≤ 2 ^ (m - 2)
    have hpoly : C * (m + 2) ^ d * (m + 1) ≤ 2 ^ (m - 2) := by
      have hC : C ≤ 2 ^ s := by
        have : s ≤ 2 ^ s := le_of_lt Nat.lt_two_pow_self
        omega
      have hm2 : m + 2 ≤ 2 ^ (s + 1) := by
        dsimp [m]; rw [pow_succ]; have : 2 ≤ 2 ^ s := by omega
        omega
      have hm1 : m + 1 ≤ 2 ^ (s + 1) := by omega
      have hexp : s + (s + 1) * d + (s + 1) ≤ m - 2 := by
        have hsq := OMA.Proof_mo_184712.two_sq_le_two_pow s hs7
        dsimp [m]
        have hd_le : d + 7 ≤ s := by omega
        have hsum_le : s + (s + 1) * d + (s + 1) + 2 ≤ 2 * s ^ 2 := by nlinarith
        omega
      calc C * (m + 2) ^ d * (m + 1)
          ≤ 2 ^ s * (2 ^ (s + 1)) ^ d * 2 ^ (s + 1) := by gcongr
        _ = 2 ^ (s + (s + 1) * d + (s + 1)) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) hexp
    nlinarith
