import OMAStatements.S_oeis_a335083

-- Credit: @LiJiaHua1024

namespace OMA.Proof_oeis_a335083

open OMA.S_oeis_a335083

/-! ### Part 1: CRT Uniqueness and Spectral Basis Characterization -/

lemma dvd_sub_of_mod_eq {a b q : ℕ} (hle : b ≤ a) (hmod : a % q = b % q) :
    q ∣ (a - b) := by
  have ha : q * (a / q) + a % q = a := Nat.div_add_mod a q
  have hb : q * (b / q) + b % q = b := Nat.div_add_mod b q
  refine ⟨a / q - b / q, ?_⟩
  have hdiv : b / q ≤ a / q := Nat.div_le_div_right hle
  rw [Nat.mul_sub_left_distrib]
  omega

lemma eq_of_lt_of_mod_eq_of_dvd {N q x y : ℕ}
    (hq_dvd : q ∣ N) (hcop : Nat.Coprime q (N / q))
    (hx_lt : x < N) (hy_lt : y < N)
    (hx_mod : x % q = 1) (hy_mod : y % q = 1)
    (hx_dvd : (N / q) ∣ x) (hy_dvd : (N / q) ∣ y) :
    x = y := by
  have hN_eq : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
  rcases le_total y x with hle | hle
  · have hd_q : q ∣ (x - y) := dvd_sub_of_mod_eq hle (hx_mod.trans hy_mod.symm)
    have hd_c : (N / q) ∣ (x - y) := Nat.dvd_sub hx_dvd hy_dvd
    have hd_N : N ∣ (x - y) := hN_eq ▸ hcop.mul_dvd_of_dvd_of_dvd hd_q hd_c
    have hlt : x - y < N := by omega
    have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd_N hlt
    omega
  · have hd_q : q ∣ (y - x) := dvd_sub_of_mod_eq hle (hy_mod.trans hx_mod.symm)
    have hd_c : (N / q) ∣ (y - x) := Nat.dvd_sub hy_dvd hx_dvd
    have hd_N : N ∣ (y - x) := hN_eq ▸ hcop.mul_dvd_of_dvd_of_dvd hd_q hd_c
    have hlt : y - x < N := by omega
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd_N hlt
    omega

lemma idempotent_injOn {N : ℕ} {P : Finset ℕ} {e_fn : ℕ → ℕ}
    (hP_eq : N.primeFactors = P)
    (he_mod : ∀ p ∈ P, e_fn p % (p ^ N.factorization p) = 1)
    (he_dvd : ∀ p ∈ P, (N / (p ^ N.factorization p)) ∣ e_fn p) :
    Set.InjOn e_fn P := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  have hp₁_mem : p₁ ∈ N.primeFactors := hP_eq.symm ▸ hp₁
  have hp₂_mem : p₂ ∈ N.primeFactors := hP_eq.symm ▸ hp₂
  have hp₁_prime : Nat.«Prime» p₁ := Nat.«prime_of_mem_primeFactors» hp₁_mem
  have hp₂_prime : Nat.«Prime» p₂ := Nat.«prime_of_mem_primeFactors» hp₂_mem
  have hN0 : N ≠ 0 := (Nat.mem_primeFactors.«mp» hp₁_mem).2.2
  let q₁ := p₁ ^ N.factorization p₁
  let q₂ := p₂ ^ N.factorization p₂
  have hq₁_dvd : q₁ ∣ N := Nat.ordProj_dvd N p₁
  have hq₂_dvd : q₂ ∣ N := Nat.ordProj_dvd N p₂
  have hcop₁₂ : Nat.Coprime q₁ q₂ :=
    ((Nat.coprime_primes hp₁_prime hp₂_prime).mpr hne).pow _ _
  have hmul_dvd : q₁ * q₂ ∣ N := hcop₁₂.mul_dvd_of_dvd_of_dvd hq₁_dvd hq₂_dvd
  have hq₁_dvd_compl : q₁ ∣ (N / q₂) := by
    refine Nat.dvd_div_of_mul_dvd ?_
    rwa [mul_comm]
  have hf₁_pos : 1 ≤ N.factorization p₁ :=
    Nat.«Prime».factorization_pos_of_dvd hp₁_prime hN0 (Nat.dvd_of_mem_primeFactors hp₁_mem)
  have hp₁_dvd_q₁ : p₁ ∣ q₁ := dvd_pow_self p₁ (by omega)
  have hp₁_dvd_e₁ : p₁ ∣ e_fn p₁ := by
    have h1 : p₁ ∣ (N / q₂) := dvd_trans hp₁_dvd_q₁ hq₁_dvd_compl
    have h2 : p₁ ∣ e_fn p₂ := dvd_trans h1 (he_dvd p₂ hp₂)
    rwa [← heq] at h2
  have hp₁_dvd_mod : p₁ ∣ (e_fn p₁ % q₁) := (Nat.dvd_mod_iff hp₁_dvd_q₁).mpr hp₁_dvd_e₁
  rw [he_mod p₁ hp₁] at hp₁_dvd_mod
  have := Nat.le_of_dvd one_pos hp₁_dvd_mod
  exact absurd this (not_le_of_gt hp₁_prime.«one_lt»)

lemma spectralBasis_eq_image {N : ℕ} {P : Finset ℕ} {e_fn : ℕ → ℕ}
    (hP_eq : N.primeFactors = P)
    (he_lt : ∀ p ∈ P, e_fn p < N)
    (he_mod : ∀ p ∈ P, e_fn p % (p ^ N.factorization p) = 1)
    (he_dvd : ∀ p ∈ P, (N / (p ^ N.factorization p)) ∣ e_fn p) :
    spectralBasis N = P.image e_fn := by
  ext x
  simp only [spectralBasis, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx_lt, p, hp_mem, hx_mod, hx_dvd⟩
    have hpP : p ∈ P := hP_eq ▸ hp_mem
    have hp_prime : Nat.«Prime» p := Nat.«prime_of_mem_primeFactors» hp_mem
    have hN0 : N ≠ 0 := (Nat.mem_primeFactors.«mp» hp_mem).2.2
    let q := p ^ N.factorization p
    have hq_dvd : q ∣ N := Nat.ordProj_dvd N p
    have hcop : Nat.Coprime q (N / q) := (Nat.coprime_ordCompl hp_prime hN0).pow_left _
    have hx_eq : x = e_fn p :=
      eq_of_lt_of_mod_eq_of_dvd hq_dvd hcop hx_lt (he_lt p hpP)
        hx_mod (he_mod p hpP) hx_dvd (he_dvd p hpP)
    exact ⟨p, hpP, hx_eq.symm⟩
  · rintro ⟨p, hpP, rfl⟩
    exact ⟨he_lt p hpP, p, hP_eq.symm ▸ hpP, he_mod p hpP, he_dvd p hpP⟩

lemma spectralSum_eq_sum {N : ℕ} {P : Finset ℕ} {e_fn : ℕ → ℕ}
    (hP_eq : N.primeFactors = P)
    (he_lt : ∀ p ∈ P, e_fn p < N)
    (he_mod : ∀ p ∈ P, e_fn p % (p ^ N.factorization p) = 1)
    (he_dvd : ∀ p ∈ P, (N / (p ^ N.factorization p)) ∣ e_fn p) :
    spectralSum N = ∑ p ∈ P, e_fn p := by
  unfold spectralSum
  rw [spectralBasis_eq_image hP_eq he_lt he_mod he_dvd]
  exact Finset.sum_image (idempotent_injOn hP_eq he_mod he_dvd)

/-! ### Part 2: Base Case `n = 1` (`N_1 = 6`) -/

lemma chain_len_one : ∃ N : ℕ → ℕ, IsIsospectralChain 1 N := by
  refine ⟨fun _ => 6, ?_⟩
  intro k hk1 hkn
  have hk : k = 1 := by omega
  subst hk
  have hpf : (6 : ℕ).primeFactors = ({2, 3} : Finset ℕ) := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hle : p ≤ 6 := Nat.le_of_dvd (by omega) hdvd
      have h2 : 2 ≤ p := hp.two_le
      interval_cases p <;> revert hp hdvd <;> decide
    · rintro (rfl | rfl)
      · exact ⟨Nat.«prime_two», by decide⟩
      · exact ⟨Nat.«prime_three», by decide⟩
  have hf2 : (6 : ℕ).factorization 2 = 1 := by
    have : (6 : ℕ) = 2 ^ 1 * 3 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.«Prime».factorization_pow Nat.«prime_two»,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    simp
  have hf3 : (6 : ℕ).factorization 3 = 1 := by
    have : (6 : ℕ) = 2 * 3 ^ 1 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.«Prime».factorization_pow Nat.«prime_three»,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    simp
  let e_fn : ℕ → ℕ := fun p => if p = 2 then 3 else 4
  have hsum : spectralSum 6 = 7 := by
    rw [spectralSum_eq_sum hpf (e_fn := e_fn)]
    · simp [e_fn]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [e_fn]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [e_fn, hf2]
      · simp [e_fn, hf3]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [e_fn, hf2]
      · simp [e_fn, hf3]
  refine ⟨by norm_num, rfl, ?_⟩
  refine ⟨?_, le_rfl, ?_⟩
  · rw [hpf]; decide
  · omega

/-! ### Part 3: Choosing `n` Distinct Primes Covering All Primes `≤ n` -/

lemma exists_finset_primes_ext (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.«Prime» p) :
    ∀ m : ℕ, ∃ S : Finset ℕ, T ⊆ S ∧ (∀ p ∈ S, Nat.«Prime» p) ∧ S.card = T.card + m := by
  intro m
  induction m with
  | zero => exact ⟨T, Finset.Subset.refl T, hT, by omega⟩
  | succ m ih =>
    obtain ⟨S', hTS', hS'_prime, hS'_card⟩ := ih
    obtain ⟨q, hq_le, hq_prime⟩ := Nat.exists_infinite_primes (S'.sup id + 1)
    have hq_not_mem : q ∉ S' := by
      intro hmem
      have hle : q ≤ S'.sup id := Finset.le_sup (f := id) hmem
      omega
    refine ⟨insert q S', (Finset.subset_insert q S').trans' hTS', ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.«mp» hp with rfl | hp'
      · exact hq_prime
      · exact hS'_prime p hp'
    · rw [Finset.card_insert_of_notMem hq_not_mem, hS'_card]
      omega

lemma exists_prime_set_card_eq (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, Nat.«Prime» p) ∧ (∀ p ≤ n, Nat.«Prime» p → p ∈ S) := by
  let P₀ := (Finset.Icc 2 n).filter Nat.«Prime»
  have hP₀_prime : ∀ p ∈ P₀, Nat.«Prime» p := fun p hp => (Finset.mem_filter.«mp» hp).2
  have hP₀_card : P₀.card ≤ n := by
    have h1 : P₀.card ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    omega
  obtain ⟨S, hsub, hS_prime, hS_card⟩ := exists_finset_primes_ext P₀ hP₀_prime (n - P₀.card)
  refine ⟨S, by omega, hS_prime, ?_⟩
  intro p hple hp
  apply hsub
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hple⟩, hp⟩

/-! ### Part 4: Exponential & Coefficient Bounds -/

lemma two_mul_sq_lt_pow (n : ℕ) (hn : 2 ≤ n) :
    2 * n ^ 2 < 2 ^ (2 * n + 2) ∧ 3 * n + 1 ≤ 2 ^ (2 * n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (2 * (m + 1) + 2) = 4 * 2 ^ (2 * m + 2) := by
      have : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [hpow]
    constructor <;> nlinarith

lemma prod_prime_pow_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.«Prime» p) (a : ℕ) :
    ∀ r : ℕ, (∏ p ∈ S, p ^ a).factorization r = if r ∈ S then a else 0 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hp_not_mem ih =>
    intro r
    have hp : Nat.«Prime» p := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, Nat.«Prime» q := fun q hq => hS q (Finset.mem_cons.mpr (Or.inr hq))
    rw [Finset.«prod_cons»]
    have hp0 : p ^ a ≠ 0 := pow_ne_zero a hp.«ne_zero»
    have hT0 : (∏ x ∈ T, x ^ a) ≠ 0 :=
      Finset.«prod_ne_zero_iff».mpr fun q hq => pow_ne_zero a (hT q hq).«ne_zero»
    rw [Nat.factorization_mul hp0 hT0, Finsupp.add_apply, ih hT r]
    by_cases hrp : r = p
    · subst hrp
      simp [hp_not_mem, Nat.«Prime».factorization_pow hp]
    · have hfp : (p ^ a).factorization r = 0 := by
        rw [Nat.«Prime».factorization_pow hp, Finsupp.single_apply]
        exact if_neg (Ne.symm hrp)
      rw [hfp, zero_add]
      simp [hrp]

/-! ### Part 5: Main Inductive / Prime-Lifting Construction for `n ≥ 2` -/

theorem main_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ N : ℕ → ℕ, IsIsospectralChain n N := by
  obtain ⟨S, hS_card, hS_prime, hS_all_le⟩ := exists_prime_set_card_eq n hn
  have hS_nonempty : S.Nonempty := Finset.card_pos.«mp» (by omega)
  let a : ℕ := 2 * n + 2
  let Q : ℕ → ℕ := fun p => p ^ a
  let M : ℕ := ∏ p ∈ S, Q p
  let M' : ℕ → ℕ := fun p => ∏ r ∈ S.erase p, Q r
  have hQ_gt : ∀ p ∈ S, 2 * n ^ 2 < Q p ∧ 3 * n + 1 ≤ Q p := by
    intro p hp
    have h2le : 2 ^ a ≤ Q p := Nat.pow_le_pow_left (hS_prime p hp).two_le a
    obtain ⟨h1, h2⟩ := two_mul_sq_lt_pow n hn
    exact ⟨lt_of_lt_of_le h1 h2le, le_trans h2 h2le⟩
  have hQM' : ∀ p ∈ S, Q p * M' p = M := fun p hp => Finset.mul_prod_erase S Q hp
  have hM'_pos : ∀ p ∈ S, 0 < M' p := fun p _ =>
    Finset.«prod_pos» fun r hr => pow_pos (hS_prime r (Finset.mem_of_mem_erase hr)).pos a
  have hM_gt : n < M ∧ 1 < M := by
    obtain ⟨p₀, hp₀⟩ := hS_nonempty
    have hQ₀ := (hQ_gt p₀ hp₀).2
    have hM'₀ := hM'_pos p₀ hp₀
    have h := hQM' p₀ hp₀
    constructor <;> nlinarith

  let u : ℕ → ℕ := fun p => (Q p - 1) / n
  let c : ℕ → ℕ := fun p => if p ∣ u p then u p - 1 else u p

  have hu_ge : ∀ p ∈ S, 3 ≤ u p := by
    intro p hp
    have hQ := (hQ_gt p hp).2
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

  have hc_cop : ∀ p ∈ S, Nat.Coprime (c p) p := by
    intro p hp
    have hp_pr := hS_prime p hp
    rw [Nat.coprime_comm, hp_pr.coprime_iff_not_dvd]
    dsimp only [c]
    split_ifs with hdvd
    · intro hdvd2
      have hu3 := hu_ge p hp
      have hsub : p ∣ u p - (u p - 1) := Nat.dvd_sub hdvd hdvd2
      have heq1 : u p - (u p - 1) = 1 := by omega
      rw [heq1] at hsub
      exact absurd (Nat.le_of_dvd one_pos hsub) (not_le_of_gt hp_pr.«one_lt»)
    · exact hdvd

  have hc_upper : ∀ p ∈ S, n * c p + 1 ≤ Q p := by
    intro p hp
    have hle : c p ≤ u p := by dsimp only [c]; split_ifs <;> omega
    have h1 : n * c p ≤ n * u p := Nat.mul_le_mul_left n hle
    have h2 : n * u p ≤ Q p - 1 := Nat.mul_div_le (Q p - 1) n
    have hQ1 : 1 ≤ Q p := by have := (hQ_gt p hp).2; omega
    omega

  have hc_lower : ∀ p ∈ S, Q p ≤ n * c p + 2 * n := by
    intro p hp
    have hlt : Q p - 1 < n * (u p + 1) := Nat.«lt_mul_div_succ» (Q p - 1) (by omega : 0 < n)
    have hQ_le_nu : Q p ≤ n * (u p + 1) := by
      have hQ1 : 1 ≤ Q p := by have := (hQ_gt p hp).2; omega
      omega
    have hu_le_c : u p + 1 ≤ c p + 2 := by
      have hu3 := hu_ge p hp
      dsimp only [c]; split_ifs <;> omega
    have hmul_le : n * (u p + 1) ≤ n * (c p + 2) := Nat.mul_le_mul_left n hu_le_c
    linarith

  let Sigma : ℕ := ∑ p ∈ S, c p * M' p
  have hSigma_lt : Sigma < M := by
    have hterm : ∀ p ∈ S, n * (c p * M' p) < M := by
      intro p hp
      have hup := hc_upper p hp
      have hMp := hM'_pos p hp
      have hQM := hQM' p hp
      have hmul : (n * c p + 1) * M' p ≤ Q p * M' p := Nat.mul_le_mul_right (M' p) hup
      nlinarith
    have hsum : ∑ p ∈ S, n * (c p * M' p) < ∑ _p ∈ S, M :=
      Finset.sum_lt_sum_of_nonempty hS_nonempty hterm
    rw [← Finset.mul_sum, Finset.sum_const, hS_card, smul_eq_mul] at hsum
    exact lt_of_mul_lt_mul_left hsum (by omega)

  let A : ℕ := M - Sigma
  have hSigma_add : Sigma + A = M := Nat.add_sub_of_le (le_of_lt hSigma_lt)

  have hnA_lt : n * A < M := by
    have hterm : ∀ p ∈ S, n * M < n ^ 2 * (c p * M' p) + M := by
      intro p hp
      have hlo := hc_lower p hp
      have hQ2 := (hQ_gt p hp).1
      have hMp := hM'_pos p hp
      have hQM := hQM' p hp
      have h1 : n * (Q p * M' p) ≤ n * ((n * c p + 2 * n) * M' p) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_right (M' p) hlo)
      have h2 : 2 * n ^ 2 * M' p < Q p * M' p :=
        (mul_lt_mul_iff_left₀ hMp).mpr hQ2
      nlinarith
    have hsum : ∑ _p ∈ S, (n * M) < ∑ p ∈ S, (n ^ 2 * (c p * M' p) + M) :=
      Finset.sum_lt_sum_of_nonempty hS_nonempty hterm
    rw [Finset.sum_const, hS_card, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, hS_card, smul_eq_mul] at hsum
    change n * (n * M) < n ^ 2 * Sigma + n * M at hsum
    nlinarith

  have hAM_cop : Nat.Coprime A M := by
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    apply Nat.Coprime.pow_right
    have hp_pr := hS_prime p hp
    rw [Nat.coprime_comm, hp_pr.coprime_iff_not_dvd]
    intro hdvdA
    have hp_dvd_Qp : p ∣ Q p := dvd_pow_self p (by omega : a ≠ 0)
    have hp_dvd_M : p ∣ M := hQM' p hp ▸ dvd_mul_of_dvd_left hp_dvd_Qp (M' p)
    have hSigma_split : c p * M' p + ∑ r ∈ S.erase p, c r * M' r = Sigma :=
      Finset.add_sum_erase S (fun r => c r * M' r) hp
    have hp_dvd_rest : p ∣ ∑ r ∈ S.erase p, c r * M' r := by
      refine Finset.dvd_sum fun r hr => ?_
      have hne : r ≠ p := Finset.«ne_of_mem_erase» hr
      have hp_mem_er : p ∈ S.erase r := Finset.mem_erase.mpr ⟨hne.symm, hp⟩
      have hQp_dvd_M'r : Q p ∣ M' r := Finset.dvd_prod_of_mem Q hp_mem_er
      exact dvd_mul_of_dvd_right (dvd_trans hp_dvd_Qp hQp_dvd_M'r) (c r)
    have hp_dvd_cM' : p ∣ c p * M' p := by
      have h1 : (c p * M' p) + (∑ r ∈ S.erase p, c r * M' r + A) = M := by omega
      have h2 : p ∣ (∑ r ∈ S.erase p, c r * M' r + A) := Nat.dvd_add hp_dvd_rest hdvdA
      exact (Nat.dvd_add_iff_left h2).mpr (h1 ▸ hp_dvd_M)
    have hcop_M' : Nat.Coprime (M' p) p := by
      rw [Nat.coprime_prod_left_iff]
      intro r hr
      have hr_pr := hS_prime r (Finset.mem_of_mem_erase hr)
      have hne : r ≠ p := Finset.«ne_of_mem_erase» hr
      exact ((Nat.coprime_primes hr_pr hp_pr).mpr hne).pow_left a
    have hcop_prod : Nat.Coprime (c p * M' p) p := (hc_cop p hp).mul_left hcop_M'
    rw [Nat.coprime_comm, hp_pr.coprime_iff_not_dvd] at hcop_prod
    exact hcop_prod hp_dvd_cM'

  have : NeZero M := ⟨by omega⟩
  have hA_unit : IsUnit (A : ZMod M) := (ZMod.isUnit_iff_coprime A M).mpr hAM_cop
  let u_unit : (ZMod M)ˣ := hA_unit.unit
  let target_unit : (ZMod M)ˣ := (-u_unit)⁻¹
  obtain ⟨q_last, hq_gt_M, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (Units.isUnit target_unit) M

  have hM_dvd_Aq1 : M ∣ A * q_last + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hq_mod]
    have hu_coe : (u_unit : ZMod M) = (A : ZMod M) := IsUnit.unit_spec hA_unit
    rw [← hu_coe]
    change (u_unit : ZMod M) * (((-u_unit)⁻¹ : (ZMod M)ˣ) : ZMod M) + 1 = 0
    have hmul : (u_unit : ZMod M) * (((-u_unit)⁻¹ : (ZMod M)ˣ) : ZMod M) = -1 := by
      have h1 : ((-u_unit : (ZMod M)ˣ) : ZMod M) * (((-u_unit)⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 :=
        Units.mul_inv (-u_unit)
      rw [Units.val_neg, neg_mul] at h1
      exact neg_eq_iff_eq_neg.«mp» h1
    rw [hmul]
    ring

  let c_last : ℕ := (A * q_last + 1) / M
  have hc_last_mul : c_last * M = A * q_last + 1 := Nat.div_mul_cancel hM_dvd_Aq1

  have hq_not_mem_S : q_last ∉ S := by
    intro hmem
    have h1 : q_last ≤ Q q_last := Nat.le_self_pow (by omega : a ≠ 0) q_last
    have h2 : Q q_last ≤ M := by
      rw [← hQM' q_last hmem]
      exact Nat.le_mul_of_pos_right (Q q_last) (hM'_pos q_last hmem)
    omega

  let N1 : ℕ := M * q_last
  let P_all : Finset ℕ := insert q_last S
  let e_fn : ℕ → ℕ := fun r => if r = q_last then c_last * M else c r * M' r * q_last

  have hP_all_prime : ∀ r ∈ P_all, Nat.«Prime» r := by
    intro r hr
    rcases Finset.mem_insert.«mp» hr with hr_eq | hrS
    · subst r; exact hq_prime
    · exact hS_prime r hrS

  have he_sum : ∑ r ∈ P_all, e_fn r = N1 + 1 := by
    rw [Finset.sum_insert hq_not_mem_S]
    have hfirst : e_fn q_last = A * q_last + 1 := by simp [e_fn, hc_last_mul]
    have hrest : ∑ p ∈ S, e_fn p = Sigma * q_last := by
      have hcongr : ∑ p ∈ S, e_fn p = ∑ p ∈ S, (c p * M' p) * q_last := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ q_last := fun heq => hq_not_mem_S (heq ▸ hp)
        simp [e_fn, hne]
      rw [hcongr, ← Finset.sum_mul]
    rw [hfirst, hrest]
    have : Sigma + A = M := hSigma_add
    dsimp only [N1]
    nlinarith

  have hM_fact : ∀ r : ℕ, M.factorization r = if r ∈ S then a else 0 :=
    prod_prime_pow_factorization hS_prime a
  have hM0 : M ≠ 0 := by omega
  have hN1_0 : N1 ≠ 0 := Nat.mul_ne_zero hM0 hq_prime.«ne_zero»

  have hN1_fact : ∀ r : ℕ, N1.factorization r =
      if r = q_last then 1 else if r ∈ S then a else 0 := by
    intro r
    rw [Nat.factorization_mul hM0 hq_prime.«ne_zero», Finsupp.add_apply, hM_fact r,
      hq_prime.factorization, Finsupp.single_apply]
    by_cases hrq : r = q_last
    · subst r
      simp [hq_not_mem_S]
    · have hneq : q_last ≠ r := Ne.symm hrq
      simp [hrq, hneq]

  let N : ℕ → ℕ := fun k => N1 / k
  have h_chain_step : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      N1 = k * N k ∧
      (N k).primeFactors = P_all ∧
      spectralBasis (N k) = P_all.image e_fn ∧
      spectralSum (N k) = N1 + 1 := by
    intro k hk1 hkn
    have hk0 : k ≠ 0 := by omega
    have hk_fact_lt : ∀ p ∈ S, k.factorization p < a := by
      intro p hp
      have h1 : k.factorization p < 2 ^ k.factorization p := (k.factorization p).«lt_two_pow_self»
      have h2 : 2 ^ k.factorization p ≤ p ^ k.factorization p :=
        Nat.pow_le_pow_left (hS_prime p hp).two_le _
      have h3 : p ^ k.factorization p ≤ k := Nat.ordProj_le p hk0
      omega
    have hk_fact_out : ∀ r : ℕ, r ∉ S → k.factorization r = 0 := by
      intro r hr_not
      by_cases hr_pr : Nat.«Prime» r
      · by_cases hdvd : r ∣ k
        · exfalso
          exact hr_not (hS_all_le r (le_trans (Nat.le_of_dvd (by omega) hdvd) hkn) hr_pr)
        · exact Nat.factorization_eq_zero_of_not_dvd hdvd
      · exact Nat.factorization_eq_zero_of_not_prime k hr_pr
    have hk_dvd_M : k ∣ M := by
      rw [← Nat.factorization_le_iff_dvd hk0 hM0]
      intro r
      rw [hM_fact r]
      by_cases hr : r ∈ S
      · simp only [hr, ↓reduceIte]
        exact le_of_lt (hk_fact_lt r hr)
      · simp only [hr, ↓reduceIte]
        rw [hk_fact_out r hr]
    have hk_dvd_N1 : k ∣ N1 := dvd_mul_of_dvd_left hk_dvd_M q_last
    have hNk_mul : N1 = k * N k := (Nat.mul_div_cancel' hk_dvd_N1).symm
    have hNk_0 : N k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hNk_mul
      exact hN1_0 hNk_mul
    have hNk_fact : ∀ r : ℕ, (N k).factorization r =
        if r = q_last then 1 else if r ∈ S then a - k.factorization r else 0 := by
      intro r
      change (N1 / k).factorization r = _
      rw [Nat.factorization_div hk_dvd_N1, Finsupp.tsub_apply, hN1_fact r]
      by_cases hrq : r = q_last
      · subst r
        simp [hk_fact_out q_last hq_not_mem_S]
      · simp only [hrq, ↓reduceIte]
        by_cases hrS : r ∈ S
        · simp [hrS]
        · simp [hrS, hk_fact_out r hrS]

    have hNk_pf : (N k).primeFactors = P_all := by
      ext r
      rw [← Nat.«support_factorization», Finsupp.mem_support_iff, hNk_fact r, Finset.mem_insert]
      by_cases hrq : r = q_last
      · simp [hrq]
      · simp only [hrq, ↓reduceIte, false_or]
        by_cases hrS : r ∈ S
        · have hlt := hk_fact_lt r hrS
          simp [hrS]; omega
        · simp [hrS]

    have he_lt : ∀ r ∈ P_all, e_fn r < N k := by
      intro r hr
      suffices h_n : n * e_fn r < N1 by
        have hk_le : k * e_fn r ≤ n * e_fn r := Nat.mul_le_mul_right _ hkn
        nlinarith
      rcases Finset.mem_insert.«mp» hr with hr_eq | hrS
      · subst r
        simp only [e_fn, ↓reduceIte, hc_last_mul]
        have hM1 : n * A ≤ M - 1 := by omega
        have h1 : n * (A * q_last + 1) = (n * A) * q_last + n := by ring
        have h2 : (n * A) * q_last ≤ (M - 1) * q_last := Nat.mul_le_mul_right q_last hM1
        dsimp only [N1]
        have : 1 ≤ M := by omega
        have h3 : (M - 1) * q_last + q_last = M * q_last := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left q_last (by omega))]
        omega
      · have hne : r ≠ q_last := fun heq => hq_not_mem_S (heq ▸ hrS)
        simp only [e_fn, hne, ↓reduceIte]
        have hup := hc_upper r hrS
        have hQM := hQM' r hrS
        have hMp_pos : 0 < M' r * q_last := Nat.mul_pos (hM'_pos r hrS) hq_prime.pos
        have h1 : (n * c r) * (M' r * q_last) < Q r * (M' r * q_last) :=
          (mul_lt_mul_iff_left₀ hMp_pos).mpr (by omega)
        dsimp only [N1]
        nlinarith

    have he_dvd : ∀ r ∈ P_all, (N k / (r ^ (N k).factorization r)) ∣ e_fn r := by
      intro r hr
      let qk := r ^ (N k).factorization r
      have hr_pr := hP_all_prime r hr
      have hqk_dvd : qk ∣ N k := Nat.ordProj_dvd (N k) r
      have hqk_pos : 0 < qk := pow_pos hr_pr.pos _
      have hdiv_pos : 0 < N k / qk :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hNk_0) hqk_dvd) hqk_pos
      have hdiv_ne : N k / qk ≠ 0 := by omega
      rcases Finset.mem_insert.«mp» hr with hr_eq | hrS
      · subst r
        simp only [e_fn, ↓reduceIte]
        refine dvd_mul_of_dvd_right ?_ c_last
        rw [← Nat.factorization_le_iff_dvd hdiv_ne hM0]
        intro s
        rw [Nat.factorization_div hqk_dvd, Finsupp.tsub_apply,
          hr_pr.factorization_pow, Finsupp.single_apply, hNk_fact s, hM_fact s]
        by_cases hsq : s = q_last
        · subst s; simp [hNk_fact q_last]
        · have hneq : q_last ≠ s := Ne.symm hsq
          simp only [hsq, hneq, ↓reduceIte, tsub_zero]
          split_ifs <;> omega
      · have hne : r ≠ q_last := fun heq => hq_not_mem_S (heq ▸ hrS)
        simp only [e_fn, hne, ↓reduceIte]
        rw [mul_assoc]
        refine dvd_mul_of_dvd_right ?_ (c r)
        have hMq_ne : M' r * q_last ≠ 0 :=
          Nat.mul_ne_zero (by have := hM'_pos r hrS; omega) hq_prime.«ne_zero»
        rw [← Nat.factorization_le_iff_dvd hdiv_ne hMq_ne]
        intro s
        rw [Nat.factorization_div hqk_dvd, Finsupp.tsub_apply,
          hr_pr.factorization_pow, Finsupp.single_apply]
        by_cases hsr : s = r
        · subst s; simp
        · have hneq_rs : r ≠ s := Ne.symm hsr
          simp only [hneq_rs, ↓reduceIte, tsub_zero]
          have hN1_split : Q r * (M' r * q_last) = N1 := by
            dsimp only [N1]; rw [← mul_assoc, hQM' r hrS]
          have hQr_ne : Q r ≠ 0 := pow_ne_zero a hr_pr.«ne_zero»
          have hN1_f_s : N1.factorization s = (M' r * q_last).factorization s := by
            rw [← hN1_split, Nat.factorization_mul hQr_ne hMq_ne, Finsupp.add_apply,
              hr_pr.factorization_pow, Finsupp.single_apply, if_neg hneq_rs, zero_add]
          rw [← hN1_f_s, hNk_fact s, hN1_fact s]
          split_ifs <;> omega

    have he_mod : ∀ r ∈ P_all, e_fn r % (r ^ (N k).factorization r) = 1 := by
      intro r hr
      let qk := r ^ (N k).factorization r
      let Q1 := r ^ N1.factorization r
      have hr_pr := hP_all_prime r hr
      have hfk_le_f1 : (N k).factorization r ≤ N1.factorization r := by
        rw [hNk_fact r, hN1_fact r]
        split_ifs <;> omega
      have hfk_pos : 1 ≤ (N k).factorization r := by
        rw [hNk_fact r]
        rcases Finset.mem_insert.«mp» hr with hr_eq | hrS
        · subst r; simp
        · have hne : r ≠ q_last := fun heq => hq_not_mem_S (heq ▸ hrS)
          have hlt := hk_fact_lt r hrS
          simp [hne, hrS]; omega
      have hqk_gt_one : 1 < qk := by
        calc 1 < r := hr_pr.«one_lt»
          _ = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ (N k).factorization r := Nat.pow_le_pow_right hr_pr.pos hfk_pos
      have hqk_dvd_Q1 : qk ∣ Q1 := Nat.pow_dvd_pow r hfk_le_f1
      have hqk_dvd_N1 : qk ∣ N1 := dvd_trans hqk_dvd_Q1 (Nat.ordProj_dvd N1 r)
      have hQ1_dvd_other : ∀ s ∈ P_all.erase r, Q1 ∣ e_fn s := by
        intro s hs
        have hs_ne : s ≠ r := Finset.«ne_of_mem_erase» hs
        have hs_mem : s ∈ P_all := Finset.mem_of_mem_erase hs
        rcases Finset.mem_insert.«mp» hr with hr_eq | hrS
        · subst r
          have hQ1_eq : Q1 = q_last := by
            dsimp only [Q1]; rw [hN1_fact q_last]; simp
          rw [hQ1_eq]
          have hsS : s ∈ S := by
            rcases Finset.mem_insert.«mp» hs_mem with hs_eq | h
            · exact absurd hs_eq hs_ne
            · exact h
          simp only [e_fn, hs_ne, ↓reduceIte]
          exact dvd_mul_left q_last (c s * M' s)
        · have hr_ne_q : r ≠ q_last := fun heq => hq_not_mem_S (heq ▸ hrS)
          have hQ1_eq : Q1 = Q r := by
            dsimp only [Q1]; rw [hN1_fact r]; simp [hr_ne_q, hrS, Q]
          rw [hQ1_eq]
          rcases Finset.mem_insert.«mp» hs_mem with hs_eq | hsS
          · subst s
            simp only [e_fn, ↓reduceIte]
            have hQr_dvd_M : Q r ∣ M := hQM' r hrS ▸ dvd_mul_right (Q r) (M' r)
            exact dvd_mul_of_dvd_right hQr_dvd_M c_last
          · have hs_ne_q : s ≠ q_last := fun heq => hq_not_mem_S (heq ▸ hsS)
            simp only [e_fn, hs_ne_q, ↓reduceIte]
            have hr_er : r ∈ S.erase s := Finset.mem_erase.mpr ⟨hs_ne.symm, hrS⟩
            have hQr_dvd_M's : Q r ∣ M' s := Finset.dvd_prod_of_mem Q hr_er
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQr_dvd_M's (c s)) q_last
      have hqk_dvd_rest : qk ∣ ∑ s ∈ P_all.erase r, e_fn s :=
        Finset.dvd_sum fun s hs => dvd_trans hqk_dvd_Q1 (hQ1_dvd_other s hs)
      have hsplit : e_fn r + ∑ s ∈ P_all.erase r, e_fn s = N1 + 1 := by
        rw [Finset.add_sum_erase P_all e_fn hr, he_sum]
      obtain ⟨u1, hu1⟩ := hqk_dvd_rest
      obtain ⟨u2, hu2⟩ := hqk_dvd_N1
      have hu_le : u1 ≤ u2 := by
        by_contra hgt
        have hge : u2 + 1 ≤ u1 := by omega
        have hmul_ge : qk * (u2 + 1) ≤ qk * u1 := Nat.mul_le_mul_left qk hge
        nlinarith
      have he_eq : e_fn r = qk * (u2 - u1) + 1 := by
        rw [Nat.mul_sub_left_distrib]
        have hmul_le : qk * u1 ≤ qk * u2 := Nat.mul_le_mul_left qk hu_le
        omega
      rw [he_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hqk_gt_one]

    exact ⟨hNk_mul, hNk_pf,
      spectralBasis_eq_image hNk_pf he_lt he_mod he_dvd,
      (spectralSum_eq_sum hNk_pf he_lt he_mod he_dvd).trans he_sum⟩

  obtain ⟨_, _, hBasis1, _⟩ := h_chain_step 1 le_rfl (by omega)
  refine ⟨N, fun k hk1 hkn => ?_⟩
  obtain ⟨hNk_mul, hNk_pf, hBasisk, hSumk⟩ := h_chain_step k hk1 hkn
  have hN1_def : N 1 = N1 := Nat.div_one N1
  refine ⟨hN1_def.trans hNk_mul, hBasisk.trans hBasis1.symm, ?_⟩
  refine ⟨?_, hk1, ?_⟩
  · rw [hNk_pf, Finset.card_insert_of_notMem hq_not_mem_S, hS_card]
    omega
  · rw [hSumk, hNk_mul]

theorem main_proof : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ → ℕ, IsIsospectralChain n N := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact chain_len_one
  · exact main_ge_two n hgt

end OMA.Proof_oeis_a335083

theorem OMA.solution : type_of% @OMA.S_oeis_a335083.main :=
  OMA.Proof_oeis_a335083.main_proof
