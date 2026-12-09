import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3

/-!
# Proof of `Erdos396.erdos_396.R4.H2.R4.H2.R3.H2`

For any fixed `B, L, c : ℕ`, we show that as `N → ∞`, the fraction of `x < N` for which some
prime `p ≤ B` satisfies `v_p(binom(2x, x)) < 2 * v_p(∏_{j < L} (x + j + 1))` is at most `1 / c`.

The proof splits bad `x < N` into two elementary regimes for a fixed threshold `t` and fixed
base-`p` digit window `k` depending only on `B, L, c`:
1. Rising-factorial divisibility: some `p ≤ B` and `j < L` satisfy `p ^ t ∣ x + j + 1`.
   Choosing `t = 4 * c * (B + 1) * L + 1` gives `p ^ t ≥ 2 ^ t > 4 * c * (B + 1) * L`, bounding
   the total count by `N / (2 * c)` for `N > L`.
2. Central-binomial carry count: by Legendre's formula, `v_p(binom(2x, x))` is at least the
   number `S p k x` of positions `r < k` whose base-`p` digit `d` satisfies `p ≤ 2 * d`.
   On `range (p ^ k)`, an exact induction on `k` yields the integer variance identity
     `∑_{x < p^k} (p * S p k x - k * (p / 2))^2 = k * (p / 2) * (p - p / 2) * p^k`,
   so Chebyshev's inequality gives at most `12 * p^k / k` exceptions modulo `p^k`, and periodicity
   extends this to at most `24 * N / k` exceptions in `range N` whenever `p^k ≤ N`.
   Choosing `k = max (12 * L * t + 1) (48 * (B + 1) * c + 1)` and `A = max L (B ^ k)` completes
   the bound `c * bad.card ≤ N` for all `N > A`.
-/

namespace OMA.E396R4H2R4H2R3H2

open Finset
open scoped Classical

private lemma div_succ_eq (n d : ℕ) (hd : 0 < d) :
    (n + 1) / d = n / d + if d ∣ n + 1 then 1 else 0 := by
  by_cases hd1 : d = 1
  · subst hd1; simp
  have hdgt : 1 < d := by omega
  by_cases hdvd : d ∣ n + 1
  · rw [if_pos hdvd]
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq
      · exact hpos
    have h1 : (n + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
    have hmul : d * q = d * (q - 1) + d := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [mul_add, mul_one]
    have hn : n = d * (q - 1) + (d - 1) := by omega
    have h2 : n / d = q - 1 := by
      rw [hn, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
    omega
  · rw [if_neg hdvd, add_zero]
    have hmod_ne : (n + 1) % d ≠ 0 := fun hz => hdvd (Nat.dvd_of_mod_eq_zero hz)
    have hmod_lt : n % d < d := Nat.mod_lt n hd
    have hlt : n % d + 1 < d := by
      by_contra hge
      have heq : n % d + 1 = d := by omega
      have h1 : (n + 1) % d = (n % d + 1) % d := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hdgt]
      rw [heq, Nat.mod_self] at h1
      exact hmod_ne h1
    have hn1 : n + 1 = d * (n / d) + (n % d + 1) := by
      have := Nat.div_add_mod n d
      omega
    rw [hn1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]

private lemma factorization_factorial_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∀ n : ℕ, n < p ^ m →
      n.factorial.factorization p = ∑ j ∈ range m, n / p ^ (j + 1)
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := factorization_factorial_eq hp m n (by omega)
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih]
    have hstep : ∑ j ∈ range m, (n + 1) / p ^ (j + 1) =
        (∑ j ∈ range m, n / p ^ (j + 1)) +
        ∑ j ∈ range m, if p ^ (j + 1) ∣ n + 1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact div_succ_eq n (p ^ (j + 1)) (pow_pos hp.pos (j + 1))
    rw [hstep, add_comm]
    congr 1
    rw [← Finset.card_filter]
    have hv_lt : (n + 1).factorization p < m := by
      by_contra hge
      have hle : m ≤ (n + 1).factorization p := by omega
      have hdvd : p ^ m ∣ n + 1 :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr hle
      have hpm_le : p ^ m ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
    have hfilt : (range m).filter (fun j => p ^ (j + 1) ∣ n + 1) =
        range ((n + 1).factorization p) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range,
        hp.pow_dvd_iff_le_factorization (show n + 1 ≠ 0 by omega)]
      omega
    rw [hfilt, Finset.card_range]

private def ind0 (p d : ℕ) : ℕ :=
  if p ≤ 2 * d then 1 else 0

private def ind (p r x : ℕ) : ℕ :=
  ind0 p ((x / p ^ r) % p)

private def S (p k x : ℕ) : ℕ :=
  ∑ r ∈ range k, ind p r x

private lemma ind_le_div_sub (p r x : ℕ) (hp : 0 < p) :
    ind p r x + 2 * (x / p ^ (r + 1)) ≤ (2 * x) / p ^ (r + 1) := by
  have hd : 0 < p ^ (r + 1) := pow_pos hp (r + 1)
  rw [Nat.le_div_iff_mul_le hd]
  unfold ind ind0
  by_cases h : p ≤ 2 * ((x / p ^ r) % p)
  · rw [if_pos h]
    have h1 : x = p ^ r * (x / p ^ r) + x % p ^ r := (Nat.div_add_mod x (p ^ r)).symm
    have h2 : x / p ^ r = p * (x / p ^ (r + 1)) + (x / p ^ r) % p := by
      have hdiv : (x / p ^ r) / p = x / p ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      rw [← hdiv]
      exact (Nat.div_add_mod (x / p ^ r) p).symm
    have hx : x = p ^ (r + 1) * (x / p ^ (r + 1)) + p ^ r * ((x / p ^ r) % p) + x % p ^ r := by
      calc x = p ^ r * (p * (x / p ^ (r + 1)) + (x / p ^ r) % p) + x % p ^ r := by
            conv_lhs => rw [h1, h2]
        _ = (p ^ r * p) * (x / p ^ (r + 1)) + p ^ r * ((x / p ^ r) % p) + x % p ^ r := by ring
        _ = p ^ (r + 1) * (x / p ^ (r + 1)) + p ^ r * ((x / p ^ r) % p) + x % p ^ r := by
            rw [← pow_succ]
    have hmul : p ^ (r + 1) ≤ p ^ r * (2 * ((x / p ^ r) % p)) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left (p ^ r) h
    have hcalc : (1 + 2 * (x / p ^ (r + 1))) * p ^ (r + 1) =
        2 * (p ^ (r + 1) * (x / p ^ (r + 1))) + p ^ (r + 1) := by ring
    have h2x : 2 * x =
        2 * (p ^ (r + 1) * (x / p ^ (r + 1))) + p ^ r * (2 * ((x / p ^ r) % p)) + 2 * (x % p ^ r) := by
      calc 2 * x
          = 2 * (p ^ (r + 1) * (x / p ^ (r + 1)) + p ^ r * ((x / p ^ r) % p) + x % p ^ r) := by
              conv_lhs => rw [hx]
        _ = 2 * (p ^ (r + 1) * (x / p ^ (r + 1))) + p ^ r * (2 * ((x / p ^ r) % p)) + 2 * (x % p ^ r) := by
              ring
    omega
  · rw [if_neg h, zero_add]
    have hdm : p ^ (r + 1) * (x / p ^ (r + 1)) ≤ x := Nat.mul_div_le x (p ^ (r + 1))
    have : 2 * (x / p ^ (r + 1)) * p ^ (r + 1) = 2 * (p ^ (r + 1) * (x / p ^ (r + 1))) := by ring
    omega

private lemma S_le_centralBinom_factorization {p : ℕ} (hp : p.Prime) (k x : ℕ) :
    S p k x ≤ x.centralBinom.factorization p := by
  set m := max k (2 * x + 1)
  have h2x_lt : 2 * x < p ^ m := by
    have h1 : 2 * x < 2 * x + 1 := Nat.lt_succ_self _
    have h2 : 2 * x + 1 < 2 ^ (2 * x + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (2 * x + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have h4 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    omega
  have hx_lt : x < p ^ m := by omega
  have hcb_mul : x.centralBinom * (x.factorial * x.factorial) = (2 * x).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show x ≤ 2 * x by omega)
    rw [show 2 * x - x = x by omega, ← Nat.centralBinom_eq_two_mul_choose] at hc
    simpa [mul_assoc] using hc
  have hfact_eq : x.centralBinom.factorization p + 2 * x.factorial.factorization p =
      (2 * x).factorial.factorization p := by
    have h1 := congrArg (fun n : ℕ => n.factorization p) hcb_mul
    rw [Nat.factorization_mul (Nat.centralBinom_ne_zero x)
          (mul_ne_zero (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero x)),
        Nat.factorization_mul (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero x),
        Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  rw [factorization_factorial_eq hp m x hx_lt, factorization_factorial_eq hp m (2 * x) h2x_lt] at hfact_eq
  have hsum : S p m x + 2 * ∑ r ∈ range m, x / p ^ (r + 1) ≤
      ∑ r ∈ range m, (2 * x) / p ^ (r + 1) := by
    unfold S
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => ind_le_div_sub p r x hp.pos
  have hSkm : S p k x ≤ S p m x := by
    unfold S
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left k _))
  omega

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    ∑ x ∈ range (m * n), f x = ∑ q ∈ range m, ∑ d ∈ range n, f (q * n + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma S_mul_add {p : ℕ} (hp : 0 < p) (k q d : ℕ) (hd : d < p) :
    S p (k + 1) (q * p + d) = S p k q + ind0 p d := by
  unfold S
  rw [Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    unfold ind
    have hdiv : (q * p + d) / p ^ (r + 1) = q / p ^ r := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm q p,
        Nat.mul_add_div hp, Nat.div_eq_of_lt hd, add_zero]
    rw [hdiv]
  · unfold ind
    rw [pow_zero, Nat.div_one, mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

private lemma sum_ind0_eq (p : ℕ) (hp : 2 ≤ p) :
    ∑ d ∈ range p, ind0 p d = p / 2 := by
  unfold ind0
  rw [← Finset.card_filter]
  have hfilt : (range p).filter (fun d => p ≤ 2 * d) = Finset.Ico ((p + 1) / 2) p := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]
  omega

private lemma sum_B_eq_zero (p : ℕ) (hp : 2 ≤ p) :
    ∑ d ∈ range p, ((p : ℤ) * (ind0 p d : ℤ) - ((p / 2 : ℕ) : ℤ)) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs : (∑ d ∈ range p, (ind0 p d : ℤ)) = ((p / 2 : ℕ) : ℤ) := by
    exact_mod_cast sum_ind0_eq p hp
  rw [hs]
  ring

private lemma sum_B_sq_eq (p : ℕ) (hp : 2 ≤ p) :
    ∑ d ∈ range p, ((p : ℤ) * (ind0 p d : ℤ) - ((p / 2 : ℕ) : ℤ)) ^ 2 =
      (p : ℤ) * ((p / 2 : ℕ) : ℤ) * ((p : ℤ) - ((p / 2 : ℕ) : ℤ)) := by
  have hexp : ∀ d ∈ range p,
      ((p : ℤ) * (ind0 p d : ℤ) - ((p / 2 : ℕ) : ℤ)) ^ 2 =
      ((p : ℤ) ^ 2 - 2 * (p : ℤ) * ((p / 2 : ℕ) : ℤ)) * (ind0 p d : ℤ) +
        ((p / 2 : ℕ) : ℤ) ^ 2 := by
    intro d _
    have hsq : (ind0 p d : ℤ) ^ 2 = (ind0 p d : ℤ) := by
      unfold ind0
      split_ifs <;> norm_num
    nlinarith [hsq]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs : (∑ d ∈ range p, (ind0 p d : ℤ)) = ((p / 2 : ℕ) : ℤ) := by
    exact_mod_cast sum_ind0_eq p hp
  rw [hs]
  ring

private lemma variance_eq (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ∑ x ∈ range (p ^ k), ((p : ℤ) * (S p k x : ℤ) - (k : ℤ) * ((p / 2 : ℕ) : ℤ)) ^ 2 =
      (k : ℤ) * ((p / 2 : ℕ) : ℤ) * ((p : ℤ) - ((p / 2 : ℕ) : ℤ)) * (p : ℤ) ^ k := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [pow_succ, sum_range_mul_eq (p ^ k) p]
    have hinner : ∀ q ∈ range (p ^ k),
        ∑ d ∈ range p,
          ((p : ℤ) * (S p (k + 1) (q * p + d) : ℤ) - ((k + 1 : ℕ) : ℤ) * ((p / 2 : ℕ) : ℤ)) ^ 2 =
        (p : ℤ) * ((p : ℤ) * (S p k q : ℤ) - (k : ℤ) * ((p / 2 : ℕ) : ℤ)) ^ 2 +
          (p : ℤ) * ((p / 2 : ℕ) : ℤ) * ((p : ℤ) - ((p / 2 : ℕ) : ℤ)) := by
      intro q _
      set A : ℤ := (p : ℤ) * (S p k q : ℤ) - (k : ℤ) * ((p / 2 : ℕ) : ℤ)
      have hrew : ∀ d ∈ range p,
          ((p : ℤ) * (S p (k + 1) (q * p + d) : ℤ) - ((k + 1 : ℕ) : ℤ) * ((p / 2 : ℕ) : ℤ)) ^ 2 =
          A ^ 2 + 2 * A * ((p : ℤ) * (ind0 p d : ℤ) - ((p / 2 : ℕ) : ℤ)) +
            ((p : ℤ) * (ind0 p d : ℤ) - ((p / 2 : ℕ) : ℤ)) ^ 2 := by
        intro d hd
        have hSm := S_mul_add (by omega : 0 < p) k q d (Finset.mem_range.mp hd)
        rw [hSm]
        push_cast
        dsimp [A]
        ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
        sum_B_eq_zero p hp, mul_zero, add_zero, sum_B_sq_eq p hp]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma S_mod_pow {p : ℕ} (hp : 0 < p) (k x : ℕ) :
    S p k (x % p ^ k) = S p k x := by
  unfold S
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r < k := Finset.mem_range.mp hr
  unfold ind
  congr 1
  set u := k - r - 1
  have hk_eq : k = r + (u + 1) := by omega
  have hpk : p ^ k = p ^ r * (p * p ^ u) := by
    rw [hk_eq, pow_add, pow_succ']
  have hdiv_eq : x / p ^ r = p * (p ^ u * (x / p ^ k)) + (x % p ^ k) / p ^ r := by
    have hx : x = p ^ r * (p * (p ^ u * (x / p ^ k))) + x % p ^ k := by
      calc x = p ^ k * (x / p ^ k) + x % p ^ k := (Nat.div_add_mod x (p ^ k)).symm
        _ = p ^ r * (p * p ^ u) * (x / p ^ k) + x % p ^ k := by rw [hpk]
        _ = p ^ r * (p * (p ^ u * (x / p ^ k))) + x % p ^ k := by ring
    conv_lhs => rw [hx]
    rw [Nat.mul_add_div (pow_pos hp r)]
  rw [hdiv_eq, Nat.mul_add_mod]

private lemma bad_mod_card_le {p : ℕ} (hp : p.Prime) (k M : ℕ) (hk : 1 ≤ k) (hMk : 12 * M ≤ k) :
    ((range (p ^ k)).filter (fun x => S p k x < 2 * M)).card * k ≤ 12 * p ^ k := by
  set bad := (range (p ^ k)).filter (fun x => S p k x < 2 * M)
  set h : ℕ := p / 2
  have hp2 : 2 ≤ p := hp.two_le
  have hh_pos : 0 < h := by omega
  have hp_le_3h : p ≤ 3 * h := by omega
  have h4Mp : 4 * M * p ≤ k * h := by
    calc 4 * M * p ≤ 4 * M * (3 * h) := Nat.mul_le_mul_left (4 * M) hp_le_3h
      _ = 12 * M * h := by ring
      _ ≤ k * h := Nat.mul_le_mul_right h hMk
  have hterm : ∀ x ∈ bad,
      ((k : ℤ) * (h : ℤ)) ^ 2 ≤
        4 * ((p : ℤ) * (S p k x : ℤ) - (k : ℤ) * (h : ℤ)) ^ 2 := by
    intro x hx
    have hSlt : S p k x < 2 * M := (Finset.mem_filter.mp hx).2
    have hdiff : (k : ℤ) * (h : ℤ) ≤
        2 * ((k : ℤ) * (h : ℤ) - (p : ℤ) * (S p k x : ℤ)) := by
      have h1 : (p : ℤ) * (S p k x : ℤ) ≤ (p : ℤ) * (2 * (M : ℤ)) := by
        have : S p k x ≤ 2 * M := by omega
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)
      have h2 : 4 * (M : ℤ) * (p : ℤ) ≤ (k : ℤ) * (h : ℤ) := by exact_mod_cast h4Mp
      linarith
    have hkh_nn : (0 : ℤ) ≤ (k : ℤ) * (h : ℤ) := by positivity
    nlinarith [hdiff, hkh_nn]
  have hsum_bad :
      (bad.card : ℤ) * ((k : ℤ) * (h : ℤ)) ^ 2 ≤
        4 * ∑ x ∈ range (p ^ k), ((p : ℤ) * (S p k x : ℤ) - (k : ℤ) * (h : ℤ)) ^ 2 := by
    calc (bad.card : ℤ) * ((k : ℤ) * (h : ℤ)) ^ 2
        = ∑ _x ∈ bad, ((k : ℤ) * (h : ℤ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, 4 * ((p : ℤ) * (S p k x : ℤ) - (k : ℤ) * (h : ℤ)) ^ 2 :=
            Finset.sum_le_sum hterm
      _ = 4 * ∑ x ∈ bad, ((p : ℤ) * (S p k x : ℤ) - (k : ℤ) * (h : ℤ)) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ x ∈ range (p ^ k), ((p : ℤ) * (S p k x : ℤ) - (k : ℤ) * (h : ℤ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
  rw [variance_eq p hp2 k] at hsum_bad
  have hbound :
      (bad.card : ℤ) * (k : ℤ) * ((k : ℤ) * (h : ℤ) ^ 2) ≤
        12 * (p : ℤ) ^ k * ((k : ℤ) * (h : ℤ) ^ 2) := by
    have hph : (p : ℤ) - (h : ℤ) ≤ 3 * (h : ℤ) := by
      have : (p : ℤ) ≤ 3 * (h : ℤ) := by exact_mod_cast hp_le_3h
      linarith
    have hkhp_nn : (0 : ℤ) ≤ 4 * (k : ℤ) * (h : ℤ) * (p : ℤ) ^ k := by positivity
    have hstep1 :
        4 * (k : ℤ) * (h : ℤ) * (p : ℤ) ^ k * ((p : ℤ) - (h : ℤ)) ≤
          4 * (k : ℤ) * (h : ℤ) * (p : ℤ) ^ k * (3 * (h : ℤ)) :=
      mul_le_mul_of_nonneg_left hph hkhp_nn
    calc (bad.card : ℤ) * (k : ℤ) * ((k : ℤ) * (h : ℤ) ^ 2)
        = (bad.card : ℤ) * ((k : ℤ) * (h : ℤ)) ^ 2 := by ring
      _ ≤ 4 * ((k : ℤ) * (h : ℤ) * ((p : ℤ) - (h : ℤ)) * (p : ℤ) ^ k) := hsum_bad
      _ = 4 * (k : ℤ) * (h : ℤ) * (p : ℤ) ^ k * ((p : ℤ) - (h : ℤ)) := by ring
      _ ≤ 4 * (k : ℤ) * (h : ℤ) * (p : ℤ) ^ k * (3 * (h : ℤ)) := hstep1
      _ = 12 * (p : ℤ) ^ k * ((k : ℤ) * (h : ℤ) ^ 2) := by ring
  have hkh2_pos : (0 : ℤ) < (k : ℤ) * (h : ℤ) ^ 2 := by positivity
  have hfin : (bad.card : ℤ) * (k : ℤ) ≤ 12 * (p : ℤ) ^ k :=
    le_of_mul_le_mul_right hbound hkh2_pos
  exact_mod_cast hfin

private lemma bad_range_card_le {p : ℕ} (hp : p.Prime) (k M N : ℕ)
    (hk : 1 ≤ k) (hMk : 12 * M ≤ k) (hpkN : p ^ k ≤ N) :
    k * ((range N).filter (fun x => S p k x < 2 * M)).card ≤ 24 * N := by
  set badN := (range N).filter (fun x => S p k x < 2 * M)
  set badK := (range (p ^ k)).filter (fun x => S p k x < 2 * M)
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hcard_le : badN.card ≤ (N / p ^ k + 1) * badK.card := by
    have hprod_card : ((range (N / p ^ k + 1)) ×ˢ badK).card = (N / p ^ k + 1) * badK.card := by
      rw [Finset.card_product, Finset.card_range]
    rw [← hprod_card]
    refine Finset.card_le_card_of_injOn (fun x => (x / p ^ k, x % p ^ k)) ?_ ?_
    · intro x hx
      obtain ⟨hxN, hxS⟩ := Finset.mem_filter.mp hx
      have hxlt : x < N := Finset.mem_range.mp hxN
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hpk_pos), ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hxlt))
      · rwa [S_mod_pow hp.pos k x]
    · intro x _ y _ hxy
      have hq : x / p ^ k = y / p ^ k := congrArg Prod.fst hxy
      have hr : x % p ^ k = y % p ^ k := congrArg Prod.snd hxy
      rw [← Nat.div_add_mod x (p ^ k), ← Nat.div_add_mod y (p ^ k), hq, hr]
  have hmod := bad_mod_card_le hp k M hk hMk
  calc k * badN.card
      ≤ k * ((N / p ^ k + 1) * badK.card) := Nat.mul_le_mul_left k hcard_le
    _ = (N / p ^ k + 1) * (badK.card * k) := by ring
    _ ≤ (N / p ^ k + 1) * (12 * p ^ k) := Nat.mul_le_mul_left _ hmod
    _ = 12 * (p ^ k * (N / p ^ k) + p ^ k) := by ring
    _ ≤ 12 * (N + N) := by
          have := Nat.mul_div_le N (p ^ k)
          omega
    _ = 24 * N := by ring

private lemma dvd_shift_card_le (d j L N : ℕ) (hd : 0 < d) (hj : j < L) :
    ((range N).filter (fun x => d ∣ x + j + 1)).card ≤ (N + L) / d := by
  rw [← Finset.card_range ((N + L) / d)]
  refine Finset.card_le_card_of_injOn (fun x => (x + j + 1) / d - 1) ?_ ?_
  · intro x hx
    obtain ⟨hxN, hdvd⟩ := Finset.mem_filter.mp hx
    have hxlt : x < N := Finset.mem_range.mp hxN
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq
      · exact hpos
    have hq_eq : (x + j + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
    have hq_le : q ≤ (N + L) / d := by
      rw [Nat.le_div_iff_mul_le hd]
      have : q * d = d * q := mul_comm q d
      omega
    dsimp only
    rw [Finset.mem_coe, Finset.mem_range, hq_eq]
    omega
  · intro x hx y hy hxy
    have hdx : d ∣ x + j + 1 := (Finset.mem_filter.mp hx).2
    have hdy : d ∣ y + j + 1 := (Finset.mem_filter.mp hy).2
    obtain ⟨qx, hqx⟩ := hdx
    obtain ⟨qy, hqy⟩ := hdy
    have hqxpos : 0 < qx := by
      rcases Nat.eq_zero_or_pos qx with rfl | hpos
      · simp at hqx
      · exact hpos
    have hqypos : 0 < qy := by
      rcases Nat.eq_zero_or_pos qy with rfl | hpos
      · simp at hqy
      · exact hpos
    have h1 : (x + j + 1) / d = qx := by rw [hqx, Nat.mul_div_cancel_left qx hd]
    have h2 : (y + j + 1) / d = qy := by rw [hqy, Nat.mul_div_cancel_left qy hd]
    dsimp only at hxy
    rw [h1, h2] at hxy
    have hqeq : qx = qy := by omega
    rw [hqeq] at hqx
    omega

end OMA.E396R4H2R4H2R3H2

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3.H2 := by
  intro B L c
  by_cases hc0 : c = 0
  · exact ⟨0, fun N _ => by simp [hc0]⟩
  by_cases hL0 : L = 0
  · refine ⟨0, fun N _ => ?_⟩
    have hempty : ((range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
        x.centralBinom.factorization p < 2 * (∏ j ∈ range L, (x + j + 1)).factorization p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rintro ⟨p, _, _, hlt⟩
      simp [hL0] at hlt
    simp [hempty]
  by_cases hB2 : B < 2
  · refine ⟨0, fun N _ => ?_⟩
    have hempty : ((range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
        x.centralBinom.factorization p < 2 * (∏ j ∈ range L, (x + j + 1)).factorization p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rintro ⟨p, hpB, hp, _⟩
      have := hp.two_le
      omega
    simp [hempty]
  set P := (range (B + 1)).filter Nat.Prime
  have hP_card : P.card ≤ B + 1 := by
    calc P.card ≤ (range (B + 1)).card := Finset.card_filter_le _ _
      _ = B + 1 := Finset.card_range (B + 1)
  set C0 := 4 * c * (B + 1) * L + 1
  have hC0_pos : 0 < C0 := by positivity
  set t := C0
  set M := L * t
  set k := max (12 * M + 1) (48 * (B + 1) * c + 1)
  have hk1 : 1 ≤ k := by omega
  have hMk : 12 * M ≤ k := by omega
  have hk_big : 48 * (B + 1) * c ≤ k := by omega
  refine ⟨max L (B ^ k), fun N hN => ?_⟩
  have hLN : L < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hBkN : B ^ k < N := lt_of_le_of_lt (le_max_right _ _) hN
  set bad := (range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
    x.centralBinom.factorization p < 2 * (∏ j ∈ range L, (x + j + 1)).factorization p)
  set bad1 := P.biUnion (fun p => (range L).biUnion (fun j => (range N).filter (fun x => p ^ t ∣ x + j + 1)))
  set bad2 := P.biUnion (fun p => (range N).filter (fun x => OMA.E396R4H2R4H2R3H2.S p k x < 2 * M))
  have hsub : bad ⊆ bad1 ∪ bad2 := by
    intro x hx
    obtain ⟨hxN, p, hpB, hp, hlt⟩ := Finset.mem_filter.mp hx
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    by_cases hS : OMA.E396R4H2R4H2R3H2.S p k x < 2 * M
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hxN, hS⟩⟩)
    · apply Finset.mem_union_left
      have hScb := OMA.E396R4H2R4H2R3H2.S_le_centralBinom_factorization hp k x
      have hMlt : M < (∏ j ∈ range L, (x + j + 1)).factorization p := by omega
      rw [Nat.factorization_prod_apply (fun j _ => by omega)] at hMlt
      have hex : ∃ j ∈ range L, t < (x + j + 1).factorization p := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ j ∈ range L, (x + j + 1).factorization p ≤ ∑ _j ∈ range L, t :=
          Finset.sum_le_sum hall
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
        omega
      obtain ⟨j, hjL, hjgt⟩ := hex
      have hdvd : p ^ t ∣ x + j + 1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨p, hpP,
        Finset.mem_biUnion.mpr ⟨j, hjL, Finset.mem_filter.mpr ⟨hxN, hdvd⟩⟩⟩
  have hbad1_le : 2 * c * bad1.card ≤ N := by
    have h1 : bad1.card ≤ ∑ p ∈ P, ∑ j ∈ range L, ((range N).filter (fun x => p ^ t ∣ x + j + 1)).card := by
      calc bad1.card
          ≤ ∑ p ∈ P, ((range L).biUnion (fun j => (range N).filter (fun x => p ^ t ∣ x + j + 1))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, ∑ j ∈ range L, ((range N).filter (fun x => p ^ t ∣ x + j + 1)).card :=
            Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
    have h2 : ∑ p ∈ P, ∑ j ∈ range L, ((range N).filter (fun x => p ^ t ∣ x + j + 1)).card ≤
        (B + 1) * L * ((N + L) / C0) := by
      have hterm : ∀ p ∈ P,
          ∑ j ∈ range L, ((range N).filter (fun x => p ^ t ∣ x + j + 1)).card ≤
            L * ((N + L) / C0) := by
        intro p hpP
        have hp : p.Prime := (Finset.mem_filter.mp hpP).2
        have hC0_le_pt : C0 ≤ p ^ t := by
          have hlt2 : t < 2 ^ t := Nat.lt_two_pow_self
          have h2p : 2 ^ t ≤ p ^ t := Nat.pow_le_pow_left hp.two_le t
          exact (le_of_lt hlt2).trans h2p
        calc ∑ j ∈ range L, ((range N).filter (fun x => p ^ t ∣ x + j + 1)).card
            ≤ ∑ _j ∈ range L, ((N + L) / C0) := by
              refine Finset.sum_le_sum fun j hj => ?_
              exact (OMA.E396R4H2R4H2R3H2.dvd_shift_card_le (p ^ t) j L N (pow_pos hp.pos t)
                (Finset.mem_range.mp hj)).trans (Nat.div_le_div_left hC0_le_pt hC0_pos)
          _ = L * ((N + L) / C0) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      calc ∑ p ∈ P, ∑ j ∈ range L, ((range N).filter (fun x => p ^ t ∣ x + j + 1)).card
          ≤ ∑ _p ∈ P, (L * ((N + L) / C0)) := Finset.sum_le_sum hterm
        _ = P.card * (L * ((N + L) / C0)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (B + 1) * (L * ((N + L) / C0)) := Nat.mul_le_mul_right _ hP_card
        _ = (B + 1) * L * ((N + L) / C0) := by ring
    have h3 : 4 * c * bad1.card ≤ 2 * N := by
      calc 4 * c * bad1.card
          ≤ 4 * c * ((B + 1) * L * ((N + L) / C0)) := Nat.mul_le_mul_left _ (h1.trans h2)
        _ = (4 * c * (B + 1) * L) * ((N + L) / C0) := by ring
        _ ≤ C0 * ((N + L) / C0) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ N + L := Nat.mul_div_le (N + L) C0
        _ ≤ 2 * N := by omega
    have h3' : 2 * (2 * c * bad1.card) ≤ 2 * N := by
      calc 2 * (2 * c * bad1.card) = 4 * c * bad1.card := by ring
        _ ≤ 2 * N := h3
    exact Nat.le_of_mul_le_mul_left h3' (by decide : 0 < 2)
  have hbad2_le : 2 * c * bad2.card ≤ N := by
    have h1 : bad2.card ≤ ∑ p ∈ P, ((range N).filter (fun x => OMA.E396R4H2R4H2R3H2.S p k x < 2 * M)).card :=
      Finset.card_biUnion_le
    have h2 : k * bad2.card ≤ (B + 1) * (24 * N) := by
      calc k * bad2.card
          ≤ k * ∑ p ∈ P, ((range N).filter (fun x => OMA.E396R4H2R4H2R3H2.S p k x < 2 * M)).card :=
            Nat.mul_le_mul_left k h1
        _ = ∑ p ∈ P, k * ((range N).filter (fun x => OMA.E396R4H2R4H2R3H2.S p k x < 2 * M)).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _p ∈ P, (24 * N) := by
            refine Finset.sum_le_sum fun p hpP => ?_
            have hp : p.Prime := (Finset.mem_filter.mp hpP).2
            have hpB : p ≤ B := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
              omega
            have hpkN : p ^ k ≤ N := (Nat.pow_le_pow_left hpB k).trans (le_of_lt hBkN)
            exact OMA.E396R4H2R4H2R3H2.bad_range_card_le hp k M N hk1 hMk hpkN
        _ = P.card * (24 * N) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (B + 1) * (24 * N) := Nat.mul_le_mul_right _ hP_card
    have h3 : 2 * c * (24 * (B + 1)) * bad2.card ≤ N * (24 * (B + 1)) := by
      calc 2 * c * (24 * (B + 1)) * bad2.card
          = (48 * (B + 1) * c) * bad2.card := by ring
        _ ≤ k * bad2.card := Nat.mul_le_mul_right _ hk_big
        _ ≤ (B + 1) * (24 * N) := h2
        _ = N * (24 * (B + 1)) := by ring
    have hpos : 0 < 24 * (B + 1) := by positivity
    have h4 : (2 * c * bad2.card) * (24 * (B + 1)) ≤ N * (24 * (B + 1)) := by
      calc (2 * c * bad2.card) * (24 * (B + 1))
          = 2 * c * (24 * (B + 1)) * bad2.card := by ring
        _ ≤ N * (24 * (B + 1)) := h3
    exact Nat.le_of_mul_le_mul_right h4 hpos
  have hbad_le : bad.card ≤ bad1.card + bad2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le bad1 bad2)
  have h2c : 2 * c * bad.card ≤ 2 * N := by
    calc 2 * c * bad.card
        ≤ 2 * c * (bad1.card + bad2.card) := Nat.mul_le_mul_left _ hbad_le
      _ = 2 * c * bad1.card + 2 * c * bad2.card := by ring
      _ ≤ N + N := Nat.add_le_add hbad1_le hbad2_le
      _ = 2 * N := by ring
  have h2c' : 2 * (c * bad.card) ≤ 2 * N := by
    calc 2 * (c * bad.card) = 2 * c * bad.card := by ring
      _ ≤ 2 * N := h2c
  exact Nat.le_of_mul_le_mul_left h2c' (by decide : 0 < 2)
