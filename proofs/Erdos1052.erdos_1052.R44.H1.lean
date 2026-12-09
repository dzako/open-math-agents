import OMAReductions.R_Erdos1052_erdos_1052_R44

private lemma r44_dvd_add_pow_odd (y m : ℕ) : 1 + y ∣ 1 + y ^ (2 * m + 1) := by
  have hz : ((1 + y : ℕ) : ℤ) ∣ ((1 + y ^ (2 * m + 1) : ℕ) : ℤ) := by
    induction m with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      have hstep : (1 : ℤ) + (y : ℤ) ^ (2 * (k + 1) + 1) =
          (y : ℤ) ^ 2 * (1 + (y : ℤ) ^ (2 * k + 1)) - (1 + (y : ℤ)) * ((y : ℤ) - 1) := by ring
      rw [hstep]
      exact dvd_sub (ih.mul_left _) (dvd_mul_right _ _)
  exact Int.natCast_dvd_natCast.mp hz

private lemma r44_order_pow_two {G : Type*} [Group G] (u : G) (k : ℕ)
    (h1 : u ^ (2 ^ (k + 1)) = 1) (hne : u ^ (2 ^ k) ≠ 1) :
    orderOf u = 2 ^ (k + 1) := by
  have hdvd : orderOf u ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rw [hjeq]
  have hjne : j ≠ k + 1 → False := by
    intro hlt
    have hjk : j ≤ k := by omega
    have hdk : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
    have hord_dvd : orderOf u ∣ 2 ^ k := hjeq ▸ hdk
    exact hne (orderOf_dvd_iff_pow_eq_one.mp hord_dvd)
  have : j = k + 1 := by by_contra h; exact hjne h
  rw [this]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R44.H1 := by
  have hpart1 : ∀ a : ℕ, 1 ≤ a →
      Odd (a / 2 ^ a.factorization 2) ∧ 1 + 2 ^ (2 ^ a.factorization 2) ∣ 1 + 2 ^ a := by
    intro a ha
    have ha0 : a ≠ 0 := by omega
    have hnot2 : ¬ 2 ∣ a / 2 ^ a.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two ha0
    have hodd : Odd (a / 2 ^ a.factorization 2) :=
      Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ => hnot2 ⟨t, by omega⟩)
    refine ⟨hodd, ?_⟩
    obtain ⟨m, hm⟩ := hodd
    have hmul : 2 ^ a.factorization 2 * (2 * m + 1) = a := by
      rw [← hm]; exact Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)
    conv_rhs => rw [← hmul, pow_mul]
    exact r44_dvd_add_pow_odd (2 ^ (2 ^ a.factorization 2)) m
  have hpart2 : ∀ k : ℕ,
      (∀ b r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + b ^ (2 ^ k) → 2 ^ (k + 1) ∣ r - 1) ∧
      (2 ≤ k → ∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ (2 ^ k) →
        2 ^ (k + 2) ∣ r - 1 ∧ 2 ^ (k + 2) + 1 ≤ r) := by
    intro k
    have hgen : ∀ b r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + b ^ (2 ^ k) → 2 ^ (k + 1) ∣ r - 1 := by
      intro b r hr hr2 hrd
      haveI : Fact r.Prime := ⟨hr⟩
      have hz : (b : ZMod r) ^ (2 ^ k) = -1 := by
        have h0 : ((1 + b ^ (2 ^ k) : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff (1 + b ^ (2 ^ k)) r).mpr hrd
        push_cast at h0; linear_combination h0
      have hb0 : (b : ZMod r) ≠ 0 := by
        intro h0
        have hpos : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
        rw [h0, zero_pow hpos] at hz
        norm_num at hz
      let u : (ZMod r)ˣ := Units.mk0 (b : ZMod r) hb0
      have huk : u ^ (2 ^ k) = -1 := by ext; simpa [u] using hz
      have huk1 : u ^ (2 ^ (k + 1)) = 1 := by
        rw [pow_succ, pow_mul, huk]; simp
      have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
        intro h
        have h20 : (2 : ZMod r) = 0 := by linear_combination -h
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)))
      have huk_ne1 : u ^ (2 ^ k) ≠ 1 := by
        intro h; apply hneg1_ne1
        have := congrArg Units.val h; rw [huk] at this; simpa using this
      have hord : orderOf u = 2 ^ (k + 1) := r44_order_pow_two u k huk1 huk_ne1
      have hd := orderOf_dvd_card (x := u)
      rwa [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
    refine ⟨hgen, fun hk2 r hr hrd => ?_⟩
    have hr2 : r ≠ 2 := by
      intro h2; subst h2
      have h2p : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (pow_ne_zero k (by decide))
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left h2p).mp hrd)
    have hdiv1 : 2 ^ (k + 1) ∣ r - 1 := hgen 2 r hr hr2 hrd
    have h8div : 8 ∣ r - 1 :=
      (by simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ k + 1) : 8 ∣ 2 ^ (k + 1)).trans hdiv1
    have hr8 : r % 8 = 1 := by have := hr.two_le; omega
    haveI : Fact r.Prime := ⟨hr⟩
    have h2sq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inl hr8)
    obtain ⟨t, ht⟩ := h2sq
    have hz : (2 : ZMod r) ^ (2 ^ k) = -1 := by
      have h0 : ((1 + 2 ^ (2 ^ k) : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + 2 ^ (2 ^ k)) r).mpr hrd
      push_cast at h0; linear_combination h0
    have htpow : t ^ (2 ^ (k + 1)) = -1 := by
      rw [pow_succ', pow_mul, sq, ← ht]; exact hz
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_pow (pow_ne_zero _ (by decide))] at htpow; norm_num at htpow
    let u : (ZMod r)ˣ := Units.mk0 t ht0
    have huk1 : u ^ (2 ^ (k + 1)) = -1 := by ext; simpa [u] using htpow
    have huk2 : u ^ (2 ^ (k + 2)) = 1 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_mul, huk1]; simp
    have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
      intro h
      have h20 : (2 : ZMod r) = 0 := by linear_combination -h
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)))
    have huk1_ne1 : u ^ (2 ^ (k + 1)) ≠ 1 := by
      intro h; apply hneg1_ne1
      have := congrArg Units.val h; rw [huk1] at this; simpa using this
    have hord : orderOf u = 2 ^ (k + 2) := r44_order_pow_two u (k + 1) huk2 huk1_ne1
    have hdiv2 : 2 ^ (k + 2) ∣ r - 1 := by
      have hd := orderOf_dvd_card (x := u)
      rwa [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
    have hle : 2 ^ (k + 2) ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hdiv2
    exact ⟨hdiv2, by have := hr.two_le; omega⟩
  refine ⟨hpart1, hpart2, ?_⟩
  intro n hn ha hprod
  have hn0 : n ≠ 0 := hn.ne'
  set a := n.factorization 2
  set k := a.factorization 2
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (by simpa using Nat.pow_dvd_pow 2 ha : 2 ∣ 2 ^ a).trans (Nat.ordProj_dvd n 2)
  have hF_dvd_2n : 1 + 2 ^ (2 ^ k) ∣ 2 * n := by
    have h1 := (hpart1 a ha).2
    have h2 : 1 + 2 ^ a ∣ 2 * n := by rw [← hprod]; exact Finset.dvd_prod_of_mem _ h2mem
    exact h1.trans h2
  have hF_ge : 2 ≤ 1 + 2 ^ (2 ^ k) := by
    have : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_pow _ _ (by decide)
    omega
  let r := (1 + 2 ^ (2 ^ k)).minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrF : r ∣ 1 + 2 ^ (2 ^ k) := Nat.minFac_dvd _
  have hr2 : r ≠ 2 := by
    intro h2
    have h2p : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (pow_ne_zero k (by decide))
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left h2p).mp (h2 ▸ hrF))
  have hrmem : r ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hrp, ?_, hn0⟩
    have hcop2 : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdiv; exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp).mp hdiv).symm
    exact hcop2.dvd_of_dvd_mul_left (hrF.trans hF_dvd_2n)
  constructor
  · intro hk1
    have hdiv := (hpart2 k).1 2 r hrp hr2 hrF
    have hle := Nat.le_of_dvd (by have := hrp.two_le; omega) hdiv
    exact ⟨r, hrmem, hdiv, by have := hrp.two_le; omega, hrF⟩
  · intro hk2
    obtain ⟨hdiv, hle⟩ := (hpart2 k).2 hk2 r hrp hrF
    exact ⟨r, hrmem, hdiv, hle, hrF⟩
