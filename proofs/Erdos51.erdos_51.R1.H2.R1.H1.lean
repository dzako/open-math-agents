import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1

-- Step Erdos51.erdos_51.R1.H2.R1.H1: hypothesis H1 of reduction Erdos51.erdos_51.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ K : ℕ, ∃ d : ℕ, Squarefree d ∧ K * φ d ≤ d

open scoped BigOperators Nat

private lemma squarefree_and_totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧
      φ (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) ∧
      0 < ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsq, htot, hpos⟩ := ih hs_prime
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (hp_prime.coprime_iff_not_dvd).2 fun hdvd =>
        hp ((Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).1 hdvd ▸ hq)
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.prod_insert hp]
      exact (Nat.squarefree_mul hcop).2 ⟨hp_prime.squarefree, hsq⟩
    · rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
        Nat.totient_prime hp_prime, htot]
    · rw [Finset.prod_insert hp]
      exact Nat.mul_pos hp_prime.pos hpos

private lemma harmonic_lower (k : ℕ) :
    ((k : ℚ) / 2) + 1 ≤ ∑ m ∈ Finset.range (2 ^ k), ((m + 1 : ℕ) : ℚ)⁻¹ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hblock :
        (1 : ℚ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ k), ((2 ^ k + m + 1 : ℕ) : ℚ)⁻¹ := by
      have hle_each :
          ∀ m ∈ Finset.range (2 ^ k),
            ((2 ^ k + 2 ^ k : ℕ) : ℚ)⁻¹ ≤ ((2 ^ k + m + 1 : ℕ) : ℚ)⁻¹ := by
        intro m hm
        have hm' : m < 2 ^ k := Finset.mem_range.1 hm
        have hmpos : (0 : ℚ) < ((2 ^ k + m + 1 : ℕ) : ℚ) := by positivity
        exact inv_anti₀ hmpos (by exact_mod_cast (by omega : 2 ^ k + m + 1 ≤ 2 ^ k + 2 ^ k))
      calc
        (1 : ℚ) / 2
            = ((Finset.range (2 ^ k)).card : ℚ) * ((2 ^ k + 2 ^ k : ℕ) : ℚ)⁻¹ := by
              rw [Finset.card_range]
              push_cast
              have hne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
              field_simp [hne]
              ring
        _ = ∑ _m ∈ Finset.range (2 ^ k), ((2 ^ k + 2 ^ k : ℕ) : ℚ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range (2 ^ k), ((2 ^ k + m + 1 : ℕ) : ℚ)⁻¹ :=
              Finset.sum_le_sum hle_each
    rw [Nat.cast_add, Nat.cast_one]
    linarith

private lemma geom_sum_le_ratio {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ e ∈ Finset.range (N + 1), ((p : ℚ)⁻¹) ^ e ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℚ) < 1 - (p : ℚ)⁻¹ := by
    have : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hgeom :
      (∑ e ∈ Finset.range (N + 1), ((p : ℚ)⁻¹) ^ e) * ((p : ℚ)⁻¹ - 1) =
        ((p : ℚ)⁻¹) ^ (N + 1) - 1 :=
    geom_sum_mul ((p : ℚ)⁻¹) (N + 1)
  have hpow_nonneg : (0 : ℚ) ≤ ((p : ℚ)⁻¹) ^ (N + 1) :=
    pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) _
  have h1 : (∑ e ∈ Finset.range (N + 1), ((p : ℚ)⁻¹) ^ e) * (1 - (p : ℚ)⁻¹) ≤ 1 := by
    linarith
  have hmul : (p : ℚ) / ((p : ℚ) - 1) * (1 - (p : ℚ)⁻¹) = 1 := by
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1' : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1']
  nlinarith

private lemma harmonic_le_euler_prod (N : ℕ) :
    let S := (Finset.Icc 1 N).filter Nat.Prime
    ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℚ)⁻¹ ≤ ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
  classical
  intro S
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hprod_le :
      (∏ p ∈ S, ∑ e ∈ Finset.range (N + 1), ((p : ℚ)⁻¹) ^ e) ≤
        ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro p _
      exact Finset.sum_nonneg fun e _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) e
    · intro p hp
      exact geom_sum_le_ratio (hS_prime p hp) N
  have hprod_eq :
      (∏ p ∈ S, ∑ e ∈ Finset.range (N + 1), ((p : ℚ)⁻¹) ^ e) =
        ∑ f ∈ S.pi (fun _ => Finset.range (N + 1)),
          ∏ p ∈ S.attach, ((p.1 : ℚ)⁻¹) ^ (f p.1 p.2) := by
    rw [Finset.prod_sum]
  have hsum_le :
      ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℚ)⁻¹ ≤
        ∑ f ∈ S.pi (fun _ => Finset.range (N + 1)),
          ∏ p ∈ S.attach, ((p.1 : ℚ)⁻¹) ^ (f p.1 p.2) := by
    let emb : ℕ → ∀ p ∈ S, ℕ := fun m p _ => (m + 1).factorization p
    have hemb_mem : ∀ m ∈ Finset.range N, emb m ∈ S.pi (fun _ => Finset.range (N + 1)) := by
      intro m hm
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      dsimp only [emb]
      have hmN : m + 1 ≤ N := Finset.mem_range.1 hm
      have hp_prime : p.Prime := hS_prime p hp
      have hpow_le : p ^ (m + 1).factorization p ≤ m + 1 :=
        Nat.le_of_dvd (Nat.succ_pos m) (Nat.ordProj_dvd (m + 1) p)
      have hlt : (m + 1).factorization p < p ^ (m + 1).factorization p :=
        Nat.lt_pow_self hp_prime.one_lt
      omega
    have hemb_prod : ∀ m ∈ Finset.range N,
        ∏ p ∈ S.attach, p.1 ^ (emb m p.1 p.2) = m + 1 := by
      intro m hm
      have hmN : m + 1 ≤ N := Finset.mem_range.1 hm
      have hsub : (m + 1).primeFactors ⊆ S := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        exact ⟨⟨hp_prime.one_lt.le, (Nat.le_of_dvd (Nat.succ_pos m) hp_dvd).trans hmN⟩, hp_prime⟩
      have hprod_eq' : ∏ p ∈ (m + 1).primeFactors, p ^ (m + 1).factorization p = m + 1 := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero m)
        simpa [Finsupp.prod, Nat.support_factorization] using h
      calc
        ∏ p ∈ S.attach, p.1 ^ (emb m p.1 p.2)
            = ∏ p ∈ S, p ^ (m + 1).factorization p :=
              Finset.prod_attach S (fun p => p ^ (m + 1).factorization p)
        _ = ∏ p ∈ (m + 1).primeFactors, p ^ (m + 1).factorization p := by
              symm
              refine Finset.prod_subset hsub ?_
              intro p _ hpnot
              have hzero : (m + 1).factorization p = 0 := by
                rw [← Nat.support_factorization] at hpnot
                exact Finsupp.notMem_support_iff.1 hpnot
              rw [hzero, pow_zero]
        _ = m + 1 := hprod_eq'
    have hemb_inj : Set.InjOn emb (Finset.range N) := by
      intro m1 hm1 m2 hm2 heq
      have h1 := hemb_prod m1 hm1
      have h2 := hemb_prod m2 hm2
      have hsucc : m1 + 1 = m2 + 1 := by
        rw [← h1, ← h2]
        refine Finset.prod_congr rfl fun p _ => ?_
        have : emb m1 p.1 p.2 = emb m2 p.1 p.2 := by
          simpa using congrFun (congrFun heq p.1) p.2
        rw [this]
      omega
    have hemb_val : ∀ m ∈ Finset.range N,
        ((m + 1 : ℕ) : ℚ)⁻¹ = ∏ p ∈ S.attach, ((p.1 : ℚ)⁻¹) ^ (emb m p.1 p.2) := by
      intro m hm
      conv_lhs => rw [← hemb_prod m hm]
      push_cast
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [inv_pow]
    calc
      ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℚ)⁻¹
          = ∑ m ∈ Finset.range N, ∏ p ∈ S.attach, ((p.1 : ℚ)⁻¹) ^ (emb m p.1 p.2) :=
            Finset.sum_congr rfl hemb_val
      _ = ∑ f ∈ (Finset.range N).image emb, ∏ p ∈ S.attach, ((p.1 : ℚ)⁻¹) ^ (f p.1 p.2) := by
            symm
            exact Finset.sum_image (fun a ha b hb h => hemb_inj ha hb h)
      _ ≤ ∑ f ∈ S.pi (fun _ => Finset.range (N + 1)), ∏ p ∈ S.attach, ((p.1 : ℚ)⁻¹) ^ (f p.1 p.2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro f hf
              rcases Finset.mem_image.1 hf with ⟨m, hm, rfl⟩
              exact hemb_mem m hm
            · intro f _ _
              exact Finset.prod_nonneg fun p _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p.1)) _
  exact hsum_le.trans (hprod_eq ▸ hprod_le)

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R1.H1 := by
  intro K
  let N := 2 ^ (2 * K)
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨hsq, htot, hpos⟩ := squarefree_and_totient_prod_primes S hS_prime
  refine ⟨∏ p ∈ S, p, hsq, ?_⟩
  have hharm : (K : ℚ) ≤ ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℚ)⁻¹ := by
    have h := harmonic_lower (2 * K)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    change (K : ℚ) ≤ ∑ m ∈ Finset.range (2 ^ (2 * K)), ((m + 1 : ℕ) : ℚ)⁻¹
    linarith
  have heuler := harmonic_le_euler_prod N
  have hratio : (K : ℚ) ≤ ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := hharm.trans heuler
  have hprod_div :
      (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) =
        ((∏ p ∈ S, p : ℕ) : ℚ) / ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · push_cast; rfl
    · push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hS_prime p hp).one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hprod_div, ← htot] at hratio
  have htot_pos : (0 : ℚ) < (φ (∏ p ∈ S, p) : ℚ) := by
    exact_mod_cast Nat.totient_pos.2 hpos
  have hmul : (K : ℚ) * (φ (∏ p ∈ S, p) : ℚ) ≤ ((∏ p ∈ S, p : ℕ) : ℚ) :=
    (le_div_iff₀ htot_pos).1 hratio
  exact_mod_cast hmul
