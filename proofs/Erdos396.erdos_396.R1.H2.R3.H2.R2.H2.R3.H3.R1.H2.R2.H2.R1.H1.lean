import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

theorem OMAup_sum_val (p : ℕ) [Fact p.Prime] (K : ℕ) :
    ∑ i ∈ Finset.range K, padicValNat p (i + 1) = padicValNat p K.factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero K) (Nat.factorial_ne_zero K)]
    ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  have hk1 : 1 ≤ k := by have := hp.two_le; omega
  have hv1 : 1 ≤ padicValNat p (2 * k).factorial := by
    have h : p ∣ (2 * k).factorial := hp.dvd_factorial.2 hpk
    exact one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) h
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat p (2 * k).factorial := ⟨_, rfl⟩
  rw [← hv] at hv1
  have hpm : p ^ (2 * v) ∣ n + 1 := by
    have h1 : p ^ v ∣ (2 * k).factorial := by rw [hv]; exact pow_padicValNat_dvd
    have : p ^ (2 * v) ∣ (2 * k).factorial ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul h1 h1
    exact this.trans hdiv
  have hcard : 2 * v ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    have hsub : Finset.Icc 1 (2 * v) ⊆
        (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hpm
      have hle : p ^ (2 * v) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpm
      have hlt : 2 * v < p ^ (2 * v) := Nat.lt_pow_self hp.one_lt
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      have hp1 : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hmod : n % p ^ j = p ^ j - 1 := by
        obtain ⟨c, hc⟩ := hpj
        generalize p ^ j = q at *
        obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h] at hc; omega
          · exact ⟨c - 1, by omega⟩
        rw [Nat.mul_succ] at hc
        have hn : n = (q - 1) + q * d := by omega
        rw [hn, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    calc 2 * v = (Finset.Icc 1 (2 * v)).card := by simp
      _ ≤ _ := Finset.card_le_card hsub
  have hterm : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := by simp [Finset.mem_range] at hi; omega
    have hi1 : i + 1 ≤ 2 * k := by omega
    have he : padicValNat p (i + 1) ≤ v := by
      have h : (i + 1) ∣ (2 * k).factorial := Nat.dvd_factorial (Nat.succ_pos _) hi1
      rw [hv]
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1
        (pow_padicValNat_dvd.trans h)
    by_contra hcon
    push_neg at hcon
    have hne : n - i ≠ 0 := by omega
    have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
      (padicValNat_dvd_iff_le hne).2 hcon
    have h2 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
      (pow_dvd_pow p (by omega)).trans hpm
    have h3 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := by
      have := Nat.dvd_sub h2 h1
      have e : n + 1 - (n - i) = i + 1 := by omega
      rwa [e] at this
    have := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).1 h3
    omega
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := Finset.sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := OMAup_sum_val p (k + 1)
    _ ≤ v := by
      rw [hv]
      have h : (k + 1).factorial ∣ (2 * k).factorial := Nat.factorial_dvd_factorial (by omega)
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1 (pow_padicValNat_dvd.trans h)
    _ ≤ _ := by omega
