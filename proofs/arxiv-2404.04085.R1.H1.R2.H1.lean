import OMAReductions.R_arxiv_2404_04085_R1_H1_R2
import Mathlib

/-! Kummer's carry count. Fix a prime `p` and `1 ≤ i ≤ v_p (r + s + 1)`, and put `q = p ^ i`.
The residues `a = r % q` and `c = s % q` satisfy `a + c + 1 = q`, so `4 * a ≥ q` or `4 * c ≥ q`.
If `4 * a ≥ q`, adding `r + r` or adding `2 * r + 2 * r` in base `p` carries at position `i`,
so `p` divides `C(2r, r)` or `C(4r, 2r)` once more at that position; likewise for `s`. Hence
the four valuations add up to at least `v_p (r + s + 1)`. -/

namespace Shvets32

theorem two_mod (q r : ℕ) (hq : 0 < q) :
    (2 * r) % q = if 2 * (r % q) < q then 2 * (r % q) else 2 * (r % q) - q := by
  have e2r : 2 * r = 2 * (r % q) + q * (2 * (r / q)) := by
    conv_lhs => rw [← Nat.mod_add_div r q]
    ring
  rw [e2r, Nat.add_mul_mod_self_left]
  have ha := Nat.mod_lt r hq
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem carry (q r s : ℕ) (hq : 2 ≤ q) (hd : q ∣ r + s + 1) :
    q ≤ r % q + r % q ∨ q ≤ (2 * r) % q + (2 * r) % q ∨
      q ≤ s % q + s % q ∨ q ≤ (2 * s) % q + (2 * s) % q := by
  have hq0 : 0 < q := by omega
  have ha := Nat.mod_lt r hq0
  have hc := Nat.mod_lt s hq0
  have hsum : r % q + s % q + 1 = q := by
    have e : r + s + 1 = q * (r / q + s / q) + (r % q + s % q + 1) := by
      have h1 := Nat.mod_add_div r q
      have h2 := Nat.mod_add_div s q
      rw [mul_add]
      omega
    rw [e] at hd
    have hd' := (Nat.dvd_add_right (dvd_mul_right q _)).mp hd
    have hle := Nat.le_of_dvd (by omega) hd'
    have hd'' : q ∣ r % q + s % q + 1 - q := by
      have e' : r % q + s % q + 1 = q + (r % q + s % q + 1 - q) := by omega
      rw [e'] at hd'
      exact (Nat.dvd_add_right (dvd_refl q)).mp hd'
    have h0 := Nat.eq_zero_of_dvd_of_lt hd'' (by omega)
    omega
  rw [two_mod q r hq0, two_mod q s hq0]
  split_ifs <;> omega

end Shvets32

theorem OMA.solution : OMA.R_arxiv_2404_04085_R1_H1_R2.H1 := by
  intro r s
  have hA0 : (4 * r).choose (2 * r) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hB0 : (2 * r).choose r ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hC0 : (4 * s).choose (2 * s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hD0 : (2 * s).choose s ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm0 : (4 * r).choose (2 * r) * (2 * r).choose r * ((4 * s).choose (2 * s) * (2 * s).choose s)
      ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hB0) (mul_ne_zero hC0 hD0)
  refine (Nat.factorization_le_iff_dvd (by omega : r + s + 1 ≠ 0) hm0).mp ?_
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  swap
  · have h0 : (r + s + 1).factorization p = 0 := by simp [Nat.factorization_eq_zero_iff, hp]
    rw [h0]
    exact Nat.zero_le _
  rw [Nat.factorization_mul (mul_ne_zero hA0 hB0) (mul_ne_zero hC0 hD0),
    Nat.factorization_mul hA0 hB0, Nat.factorization_mul hC0 hD0]
  simp only [Finsupp.coe_add, Pi.add_apply]
  set b := 4 * r + 4 * s + 2 with hb
  have hF4 : ∀ n : ℕ, 4 * n < b →
      ((4 * n).choose (2 * n)).factorization p =
        (Finset.filter (fun i => p ^ i ≤ (2 * n) % p ^ i + (2 * n) % p ^ i) (Finset.Ico 1 b)).card := by
    intro n hn
    rw [show 4 * n = 2 * n + 2 * n by ring]
    exact Nat.factorization_choose' hp ((Nat.log_le_self p _).trans_lt (by omega))
  have hF2 : ∀ n : ℕ, 4 * n < b →
      ((2 * n).choose n).factorization p =
        (Finset.filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) (Finset.Ico 1 b)).card := by
    intro n hn
    rw [show 2 * n = n + n by ring]
    exact Nat.factorization_choose' hp ((Nat.log_le_self p _).trans_lt (by omega))
  rw [hF4 r (by omega), hF2 r (by omega), hF4 s (by omega), hF2 s (by omega)]
  set e := (r + s + 1).factorization p with he
  have heb : e < b := by
    have := Nat.factorization_lt p (by omega : r + s + 1 ≠ 0)
    omega
  have hsub : Finset.Icc 1 e ⊆
      Finset.filter (fun i => p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i) (Finset.Ico 1 b) ∪
        Finset.filter (fun i => p ^ i ≤ r % p ^ i + r % p ^ i) (Finset.Ico 1 b) ∪
        (Finset.filter (fun i => p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i) (Finset.Ico 1 b) ∪
          Finset.filter (fun i => p ^ i ≤ s % p ^ i + s % p ^ i) (Finset.Ico 1 b)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hib : i ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨hi.1, by omega⟩
    have hd : p ^ i ∣ r + s + 1 :=
      (pow_dvd_pow p hi.2).trans (Nat.ordProj_dvd (r + s + 1) p)
    have hq : 2 ≤ p ^ i := by
      have h1 : p ^ 1 ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
      have h2 := hp.two_le
      rw [pow_one] at h1
      omega
    rcases Shvets32.carry (p ^ i) r s hq hd with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hib, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hib, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hib, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hib, h⟩))
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hu1 := Finset.card_union_le
    (Finset.filter (fun i => p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i) (Finset.Ico 1 b) ∪
      Finset.filter (fun i => p ^ i ≤ r % p ^ i + r % p ^ i) (Finset.Ico 1 b))
    (Finset.filter (fun i => p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i) (Finset.Ico 1 b) ∪
      Finset.filter (fun i => p ^ i ≤ s % p ^ i + s % p ^ i) (Finset.Ico 1 b))
  have hu2 := Finset.card_union_le
    (Finset.filter (fun i => p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i) (Finset.Ico 1 b))
    (Finset.filter (fun i => p ^ i ≤ r % p ^ i + r % p ^ i) (Finset.Ico 1 b))
  have hu3 := Finset.card_union_le
    (Finset.filter (fun i => p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i) (Finset.Ico 1 b))
    (Finset.filter (fun i => p ^ i ≤ s % p ^ i + s % p ^ i) (Finset.Ico 1 b))
  omega
