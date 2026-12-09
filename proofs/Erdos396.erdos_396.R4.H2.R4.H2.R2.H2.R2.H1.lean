import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R4.H2.R4.H2.R2.H2.R2.H1

Using Legendre's recursion `padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial`,
strong induction gives `(p - 1) * padicValNat p n.factorial + (p.digits n).sum = n`.
Combining this for `2 * n` and `n` yields Kummer's identity
`(p - 1) * n.centralBinom.factorization p + (p.digits (2 * n)).sum = 2 * (p.digits n).sum`.
Finally, `m < p ^ ((v + 1) * u)` gives `Nat.log p m < (v + 1) * u`, hence `Nat.log p m / u ≤ v`.
-/

private lemma padicValNat_factorial_rec (p n : ℕ) [Fact p.Prime] :
    padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
  have hp : p.Prime := Fact.out
  let b : ℕ := Nat.log p n + 2
  have hb1 : Nat.log p n < b := by omega
  have hb2 : Nat.log p (n / p) < b - 1 := by
    by_cases hnp : n < p
    · rw [Nat.div_eq_of_lt hnp, Nat.log_zero_right]; omega
    · have hlog : Nat.log p (n / p) + 1 = Nat.log p n := by
        rw [Nat.log_div_base]
        have hpos : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using (show p ≤ n by omega))
        omega
      omega
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  have hbij : Finset.Ico 2 b = (Finset.Ico 1 (b - 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
  rw [hbij, Finset.sum_image (fun a _ c _ h => by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

private lemma legendre_digit_sum (p n : ℕ) [Fact p.Prime] :
    (p - 1) * padicValNat p n.factorial + (p.digits n).sum = n := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hdiv_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have hrec := padicValNat_factorial_rec p n
      have hdig : (p.digits n).sum = n % p + (p.digits (n / p)).sum := by
        rw [Nat.digits_def' hp.one_lt hn, List.sum_cons]
      have hih := ih (n / p) hdiv_lt
      have hmod := Nat.div_add_mod n p
      have hp1 : 1 ≤ p := hp.pos
      rw [hrec, hdig]
      zify [hp1] at hih ⊢
      linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2.H1 := by
  intro n m p u hp hm hu hm_lt
  have : Fact p.Prime := ⟨hp⟩
  have hcb_eq : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hval_eq : padicValNat p (2 * n).factorial =
      n.centralBinom.factorization p + 2 * padicValNat p n.factorial := by
    have hcb0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
    have hf0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
    rw [← hcb_eq, padicValNat.mul hcb0 (mul_ne_zero hf0 hf0), padicValNat.mul hf0 hf0,
      Nat.factorization_def _ hp]
    ring
  have h2n := legendre_digit_sum p (2 * n)
  have hn := legendre_digit_sum p n
  have hkummer : (p - 1) * n.centralBinom.factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
    rw [hval_eq] at h2n
    linarith
  have hlog_lt : Nat.log p m < (n.centralBinom.factorization p + 1) * u :=
    Nat.log_lt_of_lt_pow hm.ne' hm_lt
  have hdiv_lt : Nat.log p m / u < n.centralBinom.factorization p + 1 :=
    (Nat.div_lt_iff_lt_mul hu).mpr hlog_lt
  have hdiv_le : Nat.log p m / u ≤ n.centralBinom.factorization p := by omega
  have hmul_le : (p - 1) * (Nat.log p m / u) ≤ (p - 1) * n.centralBinom.factorization p :=
    Nat.mul_le_mul_left (p - 1) hdiv_le
  omega
