import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

/-! Proof of `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1.H1`. -/

-- Credit: @Lexovian

private lemma prod_range_succ_eq_factorial_14 (m : ℕ) :
    ∏ i ∈ Finset.range m, (i + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdvd
  set v := (k + 1).factorial.factorization p
  have hv_pos : 1 ≤ v := by
    have hpdvd : p ^ 1 ∣ (k + 1).factorial := by
      simpa using hp.dvd_factorial.mpr hpk
    exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hpdvd
  have h2v_dvd : p ^ (2 * v) ∣ n + 1 := by
    have hv_dvd : p ^ v ∣ (k + 1).factorial := Nat.ordProj_dvd _ _
    have hsq : p ^ (2 * v) ∣ (k + 1).factorial ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd hv_dvd 2
    exact hsq.trans hdvd
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (n - i).factorization p ≤ (i + 1).factorization p := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    set u := (i + 1).factorization p
    have hu_le : u ≤ v := by
      have hidvd : i + 1 ∣ (k + 1).factorial :=
        Nat.dvd_factorial (Nat.succ_pos i) (by omega)
      exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
        ((Nat.ordProj_dvd (i + 1) p).trans hidvd)
    by_contra hlt
    push Not at hlt
    have hni : p ^ (u + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (Nat.succ_le_of_lt hlt)
    have hsum : p ^ (u + 1) ∣ n + 1 :=
      (pow_dvd_pow p (by omega : u + 1 ≤ 2 * v)).trans h2v_dvd
    have heq : (n + 1) - (n - i) = i + 1 := by omega
    have hi1 : p ^ (u + 1) ∣ i + 1 := heq ▸ Nat.dvd_sub hsum hni
    have hle : u + 1 ≤ u :=
      (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp hi1
    omega
  have hlhs : (Nat.descFactorial n (k + 1)).factorization p ≤ v := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by
        have := Finset.mem_range.mp hi
        omega),
      Finsupp.finsetSum_apply]
    calc
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p
          ≤ ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p :=
            Finset.sum_le_sum hterm
      _ = v := by
            show ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p =
              (k + 1).factorial.factorization p
            rw [← prod_range_succ_eq_factorial_14 (k + 1),
              Nat.factorization_prod (fun i _ => Nat.succ_ne_zero i),
              Finsupp.finsetSum_apply]
  have hsub : Finset.Ico 1 (v + 1) ⊆
      (Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hpr_dvd : p ^ r ∣ n + 1 :=
      (pow_dvd_pow p (by omega : r ≤ 2 * v)).trans h2v_dvd
    have hpr_ge2 : 2 ≤ p ^ r := by
      calc
        2 ≤ p ^ 1 := by simpa using hp.two_le
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr.1
    have hr_lt : r < 2 * n + 1 := by
      have h1 : r < 2 ^ r := Nat.lt_two_pow_self
      have h2 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
      have h3 : p ^ r ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpr_dvd
      omega
    have hmod : n % p ^ r = p ^ r - 1 := by
      rcases hpr_dvd with ⟨q, hq⟩
      rcases q with _ | q
      · omega
      · have hn_eq : n = p ^ r * q + (p ^ r - 1) := by
          have hmul : p ^ r * (q + 1) = p ^ r * q + p ^ r := by ring
          omega
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hr.1, hr_lt⟩, ?_⟩
    rw [hmod]
    omega
  have hrhs : v ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card := by
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  exact hlhs.trans hrhs
