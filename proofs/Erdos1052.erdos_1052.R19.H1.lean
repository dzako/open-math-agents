import OMAReductions.R_Erdos1052_erdos_1052_R19

private lemma pow_mod_four_of_odd {p e : ℕ} (hp : p % 2 = 1) (he : 1 ≤ e) :
    (p ^ e % 4 = 1 ↔ (p % 4 = 1 ∨ Even e)) ∧
    (p ^ e % 4 = 3 ↔ (p % 4 = 3 ∧ Odd e)) := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have h1 : ∀ k : ℕ, (p % 4 = 1 → p ^ k % 4 = 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hk]
  have h3_even : ∀ k : ℕ, p % 4 = 3 → p ^ (2 * k) % 4 = 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hp2 : p ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hk]
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih, hp2]
  have h3_odd : ∀ k : ℕ, p % 4 = 3 → p ^ (2 * k + 1) % 4 = 3 := by
    intro k hk
    rw [pow_succ, Nat.mul_mod, h3_even k hk, hk]
  rcases hmod with hp1 | hp3
  · have hpe : p ^ e % 4 = 1 := h1 e hp1
    constructor
    · simp [hpe, hp1]
    · simp [hpe, hp1]
  · rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpe : p ^ (k + k) % 4 = 1 := by simpa [two_mul] using h3_even k hp3
      have hev : Even (k + k) := ⟨k, rfl⟩
      have hnodd : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr hev
      constructor
      · simp [hpe, hev]
      · simp [hpe, hnodd]
    · have hpe : p ^ (2 * k + 1) % 4 = 3 := h3_odd k hp3
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr hodd
      constructor
      · simp [hpe, hp3, hnev]
      · simp [hpe, hp3, hodd]

private lemma fact2_one_add_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    ((1 + p ^ e).factorization 2 = 1 ↔ (p % 4 = 1 ∨ Even e)) ∧
    (2 ≤ (1 + p ^ e).factorization 2 ↔ (p % 4 = 3 ∧ Odd e)) := by
  have hpodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hne0 : 1 + p ^ e ≠ 0 := by positivity
  have hpe_odd : p ^ e % 2 = 1 := by
    have h1 := pow_mod_four_of_odd hpodd he
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with hp1 | hp3
    · have := h1.1.mpr (Or.inl hp1); omega
    · rcases Nat.even_or_odd e with hev | hodd
      · have := h1.1.mpr (Or.inr hev); omega
      · have := h1.2.mpr ⟨hp3, hodd⟩; omega
  have h2dvd : 2 ∣ 1 + p ^ e := by omega
  have hv_ge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne0 h2dvd
  have h4iff : 2 ≤ (1 + p ^ e).factorization 2 ↔ 4 ∣ 1 + p ^ e := by
    have h := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0 (k := 2)).symm
    simpa using h
  have h4mod : 4 ∣ 1 + p ^ e ↔ p ^ e % 4 = 3 := by omega
  have h1iff : (1 + p ^ e).factorization 2 = 1 ↔ ¬ 4 ∣ 1 + p ^ e := by
    constructor
    · intro h h4; have := h4iff.mpr h4; omega
    · intro hn4
      by_contra hne
      have h2 : 2 ≤ (1 + p ^ e).factorization 2 := by omega
      exact hn4 (h4iff.mp h2)
  have hmod := pow_mod_four_of_odd hpodd he
  constructor
  · rw [h1iff, h4mod, ← hmod.1]
    omega
  · rw [h4iff, h4mod, hmod.2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R19.H1 := by
  refine ⟨fun p e hp hp2 he => fact2_one_add_pow hp hp2 he, ?_⟩
  intro n hn hsum
  set S_odd := n.primeFactors.erase 2
  set Q₄ := S_odd.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hv_ge1 : ∀ p ∈ S_odd, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have he : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hn.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    have hd := fact2_one_add_pow hpp hp2 he
    rcases Nat.even_or_odd (n.factorization p) with hev | hodd
    · have := hd.1.mpr (Or.inr hev); omega
    · have hpodd : p % 2 = 1 := by have := hpp.eq_two_or_odd; omega
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod with hp1 | hp3
      · have := hd.1.mpr (Or.inl hp1); omega
      · have := hd.2.mpr ⟨hp3, hodd⟩; omega
  have hv_surplus : ∀ p ∈ S_odd,
      (p ∈ Q₄ → 1 ≤ (1 + p ^ n.factorization p).factorization 2 - 1) ∧
      (p ∉ Q₄ → (1 + p ^ n.factorization p).factorization 2 - 1 = 0) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have he : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hn.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    have hd := fact2_one_add_pow hpp hp2 he
    constructor
    · intro hq
      have hcond : p % 4 = 3 ∧ Odd (n.factorization p) := (Finset.mem_filter.mp hq).2
      have h2 := hd.2.mpr hcond
      omega
    · intro hnq
      have hnot : ¬ (p % 4 = 3 ∧ Odd (n.factorization p)) := fun hc => hnq (Finset.mem_filter.mpr ⟨hp, hc⟩)
      have hnot2 : ¬ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := fun h2 => hnot (hd.2.mp h2)
      have h1 := hv_ge1 p hp
      omega
  have hdecomp : padicValNat 2 n + 1 =
      S_odd.card + ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    rw [hsum]
    have h1 : ∑ p ∈ S_odd, (1 + p ^ n.factorization p).factorization 2 =
        ∑ p ∈ S_odd, (1 + ((1 + p ^ n.factorization p).factorization 2 - 1)) := by
      refine Finset.sum_congr rfl fun p hp => by have := hv_ge1 p hp; omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    have hsub : Q₄ ⊆ S_odd := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    intro p hp hnq
    exact (hv_surplus p hp).2 hnq
  have hQ_le : Q₄.card ≤ ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    calc Q₄.card = ∑ _p ∈ Q₄, 1 := by simp
      _ ≤ ∑ p ∈ Q₄, ((1 + p ^ n.factorization p).factorization 2 - 1) := by
          refine Finset.sum_le_sum fun p hp => (hv_surplus p (Finset.mem_of_mem_filter p hp)).1 hp
  have hle : S_odd.card + Q₄.card ≤ padicValNat 2 n + 1 := by omega
  have hiff : Q₄ = ∅ ↔ S_odd.card = padicValNat 2 n + 1 := by
    constructor
    · intro hemp
      rw [hemp, Finset.sum_empty, add_zero] at hdecomp
      exact hdecomp.symm
    · intro heq
      have hQ0 : Q₄.card = 0 := by omega
      exact Finset.card_eq_zero.mp hQ0
  exact ⟨hdecomp, hle, hiff⟩
