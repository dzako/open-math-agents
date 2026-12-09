import OMAReductions.R_oeis_a027699_R1

/-!
First proof of hypothesis H1 of reduction oeis-a027699.R1, by @perturbedmuffin
(PR137755), using the binary digit sum from the statement credited to
@bear20252026. Credit for this proof: @bouchetcyril-commits (Codex).

This proves only the signed excess on integers congruent to1 or5 modulo6;
it does not prove the prime-sampling hypothesis H2 or the root conjecture.
The setting is the classical Newman digit-sum phenomenon, discussed by
V. Shevelev, A Conjecture on Primes and a Step towards Justification,
arXiv:0706.0786v1 (2007), Theorems2-4:
https://arxiv.org/html/0706.0786

The elementary base-four recurrence used below is proved directly:
B(4N)=3B(N)-T(N), with |T(N)|<=1 and tail correction at most1.
Strong induction gives B(N)<=-1 for N>=2, hence the required T(N)-B(N)>=0.
-/

namespace A027699Ambient

open Finset

def T (t : ℕ → ℤ) (N : ℕ) : ℤ := ∑ n ∈ range N, t n

def B (t : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ n ∈ range N, if n % 3 = 1 then t n else 0

lemma T_succ (t : ℕ → ℤ) (n : ℕ) : T t (n + 1) = T t n + t n := by
  simp [T, sum_range_succ]

lemma B_succ (t : ℕ → ℤ) (n : ℕ) :
    B t (n + 1) = B t n + (if n % 3 = 1 then t n else 0) := by
  simp [B, sum_range_succ]

section Recurrence

variable (t : ℕ → ℤ)
variable (he : ∀ n, t (2 * n) = t n)
variable (ho : ∀ n, t (2 * n + 1) = -t n)
variable (hv : ∀ n, t n = 1 ∨ t n = -1)

include he in
lemma t_four_zero (n : ℕ) : t (4 * n) = t n := by
  rw [show 4 * n = 2 * (2 * n) by omega, he, he]

include he ho in
lemma t_four_one (n : ℕ) : t (4 * n + 1) = -t n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, ho, he]

include he ho in
lemma t_four_two (n : ℕ) : t (4 * n + 2) = -t n := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, he, ho]

include ho in
lemma t_four_three (n : ℕ) : t (4 * n + 3) = t n := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, ho, ho, neg_neg]

include he ho in
lemma T_double (n : ℕ) : T t (2 * n) = 0 := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, T_succ, T_succ, he, ho, ih]
    ring

include he ho hv in
lemma T_bounds (n : ℕ) : -1 ≤ T t n ∧ T t n ≤ 1 := by
  have hr : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  rcases hv (n / 2) with hp | hm
  · interval_cases h : n % 2
    · rw [Nat.add_zero] at hn
      rw [hn, T_double t he ho]
      norm_num
    · rw [hn, T_succ, T_double t he ho, he, hp]
      norm_num
  · interval_cases h : n % 2
    · rw [Nat.add_zero] at hn
      rw [hn, T_double t he ho]
      norm_num
    · rw [hn, T_succ, T_double t he ho, he, hm]
      norm_num

include he ho in
lemma B_four_block (n : ℕ) :
    (if (4*n) % 3 = 1 then t (4*n) else 0) +
    (if (4*n+1) % 3 = 1 then t (4*n+1) else 0) +
    (if (4*n+2) % 3 = 1 then t (4*n+2) else 0) +
    (if (4*n+3) % 3 = 1 then t (4*n+3) else 0) =
    3 * (if n % 3 = 1 then t n else 0) - t n := by
  rw [t_four_zero t he, t_four_one t he ho, t_four_two t he ho, t_four_three t ho]
  have hr : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3 <;> norm_num [Nat.add_mod, Nat.mul_mod, h]
  all_goals ring

include he ho in
lemma B_four (n : ℕ) : B t (4 * n) = 3 * B t n - T t n := by
  induction n with
  | zero => simp [B, T]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
    simp only [B_succ, T_succ]
    have hb := B_four_block t he ho n
    rw [ih]
    convert congrArg (fun z : ℤ => 3 * B t n - T t n + z) hb using 1 <;> ring

include he ho hv in
lemma B_tail_upper (n r : ℕ) (hr : r < 4) :
    B t (4 * n + r) ≤ B t (4 * n) + 1 := by
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  have h0 := t_four_zero t he n
  have h1 := t_four_one t he ho n
  have h2 := t_four_two t he ho n
  interval_cases r <;> simp only [Nat.add_zero, B_succ]
  all_goals
    interval_cases h : n % 3 <;> rcases hv n with ht | ht <;>
      norm_num [Nat.add_mod, Nat.mul_mod, h, h0, h1, h2, ht]

include he ho hv in
lemma B_negative (hzero : t 0 = 1) (n : ℕ) (hn : 2 ≤ n) : B t n ≤ -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 8
    · have h1 : t 1 = -1 := by simpa [hzero] using ho 0
      have h2 : t 2 = -1 := by simpa [h1] using he 1
      have h3 : t 3 = 1 := by simpa [h1] using ho 1
      have h4 : t 4 = -1 := by simpa [h2] using he 2
      have h5 : t 5 = 1 := by simpa [h2] using ho 2
      have h6 : t 6 = 1 := by simpa [h3] using he 3
      interval_cases n <;> norm_num [B, sum_range_succ, hzero, h1, h2, h3, h4, h5, h6]
    · have hq : 2 ≤ n / 4 := by omega
      have hqlt : n / 4 < n := by omega
      have hb := ih (n / 4) hqlt hq
      have ht := (T_bounds t he ho hv (n / 4)).1
      have htail := B_tail_upper t he ho hv (n / 4) (n % 4) (Nat.mod_lt _ (by decide))
      have hn' : 4 * (n / 4) + n % 4 = n := by omega
      rw [hn', B_four t he ho] at htail
      linarith

include he ho hv in
lemma excess_nonnegative (hzero : t 0 = 1) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ T t n - B t n := by
  have ht := (T_bounds t he ho hv n).1
  have hb := B_negative t he ho hv hzero n hn
  omega

end Recurrence
end A027699Ambient

namespace A027699Ambient

def t (n : ℕ) : ℤ :=
  if OMA.S_oeis_a027699.s2 n % 2 = 1 then -1 else 1

lemma t_values (n : ℕ) : t n = 1 ∨ t n = -1 := by
  unfold t
  split <;> simp

lemma ambient_s2_two_mul (n : ℕ) :
    OMA.S_oeis_a027699.s2 (2 * n) = OMA.S_oeis_a027699.s2 n := by
  by_cases hn : n = 0
  · subst n
    rfl
  · unfold OMA.S_oeis_a027699.s2
    rw [Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hn)]
    simp

lemma ambient_s2_two_mul_add_one (n : ℕ) :
    OMA.S_oeis_a027699.s2 (2 * n + 1) = 1 + OMA.S_oeis_a027699.s2 n := by
  unfold OMA.S_oeis_a027699.s2
  rw [show 2 * n + 1 = 1 + 2 * n by omega,
    Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  rfl

lemma t_two_mul (n : ℕ) : t (2 * n) = t n := by
  simp only [t, ambient_s2_two_mul]

lemma t_two_mul_add_one (n : ℕ) : t (2 * n + 1) = -t n := by
  simp only [t, ambient_s2_two_mul_add_one]
  have hr : OMA.S_oeis_a027699.s2 n % 2 = 0 ∨
      OMA.S_oeis_a027699.s2 n % 2 = 1 := by omega
  rcases hr with hr | hr <;> simp [Nat.add_mod, hr]

lemma ambient_sign_eq_neg_t (n : ℕ) :
    (if OMA.S_oeis_a027699.s2 n % 2 = 1 then (1 : ℤ) else -1) = -t n := by
  unfold t
  split <;> simp_all

end A027699Ambient

open scoped BigOperators

namespace A027699Ambient

private def ambient_term (n : ℕ) : ℤ :=
  if n % 6 = 1 ∨ n % 6 = 5 then -t n else 0

private def ambient_sum (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, ambient_term n

private lemma ambient_term_even (n : ℕ) : ambient_term (2 * n) = 0 := by
  have h : ¬ ((2 * n) % 6 = 1 ∨ (2 * n) % 6 = 5) := by omega
  simp [ambient_term, h]

private lemma ambient_term_odd (n : ℕ) :
    ambient_term (2 * n + 1) = t n - (if n % 3 = 1 then t n else 0) := by
  by_cases hn : n % 3 = 1
  · have h : ¬ ((2 * n + 1) % 6 = 1 ∨ (2 * n + 1) % 6 = 5) := by omega
    simp [ambient_term, h, hn]
  · have h : (2 * n + 1) % 6 = 1 ∨ (2 * n + 1) % 6 = 5 := by omega
    simp [ambient_term, h, hn, t_two_mul_add_one]

private lemma ambient_sum_succ (N : ℕ) :
    ambient_sum (N + 1) = ambient_sum N + ambient_term N := by
  simp only [ambient_sum, Finset.sum_range_succ]

private lemma ambient_sum_two_mul (N : ℕ) :
    ambient_sum (2 * N) = T t N - B t N := by
  induction N with
  | zero => simp [ambient_sum, T, B]
  | succ N ih =>
    have hT : T t (N + 1) = T t N + t N := by
      simp only [T, Finset.sum_range_succ]
    have hB : B t (N + 1) = B t N + (if N % 3 = 1 then t N else 0) := by
      simp only [B, Finset.sum_range_succ]
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      ambient_sum_succ, ambient_sum_succ, ambient_term_even, ambient_term_odd,
      ih, hT, hB]
    omega

private lemma ambient_sum_eq (N : ℕ) :
    ambient_sum N = T t (N / 2) - B t (N / 2) := by
  have hr : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hr with hr | hr
  · have hN : N = 2 * (N / 2) := by omega
    calc
      ambient_sum N = ambient_sum (2 * (N / 2)) := congrArg ambient_sum hN
      _ = T t (N / 2) - B t (N / 2) := ambient_sum_two_mul _
  · have hN : N = 2 * (N / 2) + 1 := by omega
    calc
      ambient_sum N = ambient_sum (2 * (N / 2) + 1) := congrArg ambient_sum hN
      _ = ambient_sum (2 * (N / 2)) := by
        rw [ambient_sum_succ, ambient_term_even, add_zero]
      _ = T t (N / 2) - B t (N / 2) := ambient_sum_two_mul _

lemma ambient_sum_eq_T_sub_B (m : ℕ) :
    (∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if OMA.S_oeis_a027699.s2 n % 2 = 1 then (1 : ℤ) else -1) =
        T t ((m + 1) / 2) - B t ((m + 1) / 2) := by
  rw [Finset.sum_filter]
  simp_rw [ambient_sign_eq_neg_t]
  exact ambient_sum_eq (m + 1)

end A027699Ambient

theorem OMA.solution : OMA.R_oeis_a027699_R1.H1 := by
  intro m hm
  rw [A027699Ambient.ambient_sum_eq_T_sub_B]
  exact A027699Ambient.excess_nonnegative A027699Ambient.t
    A027699Ambient.t_two_mul A027699Ambient.t_two_mul_add_one
    A027699Ambient.t_values
    (by simp [A027699Ambient.t, OMA.S_oeis_a027699.s2])
    ((m + 1) / 2) (by omega)
