import OMAReductions.R_oeis_a281622_R1_H2_R1

-- Step oeis-a281622.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a281622.R1.H2.R1
-- Credit: @go6602
-- H1 := ∀ p m : ℕ, p.Prime → Odd p → ArithmeticFunction.sigma 1 (p ^ 2) = 2 ^ m - 1 → p = 5

namespace OeisA281622RN

/-- The ring of integers `ℤ[(1 + √(-7))/2]`, represented as `a + b * ω` with `ω^2 = ω - 2`. -/
private structure O7 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace O7

private lemma mk_eq {x y : O7} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

private def zero : O7 := ⟨0, 0⟩
private def one : O7 := ⟨1, 0⟩
private def omega : O7 := ⟨0, 1⟩
private def omegabar : O7 := ⟨1, -1⟩
private def delta : O7 := ⟨-1, 2⟩

private def add (x y : O7) : O7 := ⟨x.a + y.a, x.b + y.b⟩
private def neg (x : O7) : O7 := ⟨-x.a, -x.b⟩
private def sub (x y : O7) : O7 := ⟨x.a - y.a, x.b - y.b⟩
private def mul (x y : O7) : O7 :=
  ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
private def conj (x : O7) : O7 := ⟨x.a + x.b, -x.b⟩
private def norm (x : O7) : ℤ := x.a ^ 2 + x.a * x.b + 2 * x.b ^ 2

private instance : Zero O7 := ⟨zero⟩
private instance : One O7 := ⟨one⟩
private instance : Add O7 := ⟨add⟩
private instance : Neg O7 := ⟨neg⟩
private instance : Sub O7 := ⟨sub⟩
private instance : Mul O7 := ⟨mul⟩

@[simp] private lemma zero_a : (0 : O7).a = 0 := rfl
@[simp] private lemma zero_b : (0 : O7).b = 0 := rfl
@[simp] private lemma one_a : (1 : O7).a = 1 := rfl
@[simp] private lemma one_b : (1 : O7).b = 0 := rfl
@[simp] private lemma add_a (x y : O7) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : O7) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma neg_a (x : O7) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : O7) : (-x).b = -x.b := rfl
@[simp] private lemma sub_a (x y : O7) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : O7) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma mul_a (x y : O7) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
@[simp] private lemma mul_b (x y : O7) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private instance : CommRing O7 where
  add := (· + ·)
  add_assoc := by intro x y z; apply mk_eq <;> simp <;> ring
  zero := 0
  zero_add := by intro x; apply mk_eq <;> simp
  add_zero := by intro x; apply mk_eq <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := by intro x y; apply mk_eq <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel := by intro x; apply mk_eq <;> simp
  add_comm := by intro x y; apply mk_eq <;> simp <;> ring
  mul := (· * ·)
  left_distrib := by intro x y z; apply mk_eq <;> simp <;> ring
  right_distrib := by intro x y z; apply mk_eq <;> simp <;> ring
  zero_mul := by intro x; apply mk_eq <;> simp
  mul_zero := by intro x; apply mk_eq <;> simp
  mul_assoc := by intro x y z; apply mk_eq <;> simp <;> ring
  one := 1
  one_mul := by intro x; apply mk_eq <;> simp
  mul_one := by intro x; apply mk_eq <;> simp
  mul_comm := by intro x y; apply mk_eq <;> simp <;> ring

@[simp] private lemma natCast_a (n : ℕ) : (n : O7).a = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] private lemma natCast_b (n : ℕ) : (n : O7).b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] private lemma intCast_a (n : ℤ) : (n : O7).a = n := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.negSucc_eq]

@[simp] private lemma intCast_b (n : ℤ) : (n : O7).b = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp

@[simp] private lemma two_a : (2 : O7).a = 2 := rfl
@[simp] private lemma two_b : (2 : O7).b = 0 := rfl

private lemma sum_b {ι : Type*} (s : Finset ι) (f : ι → O7) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma norm_mul (x y : O7) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; ring

private lemma norm_omega : norm omega = 2 := by
  unfold norm omega; norm_num

private lemma norm_omegabar : norm omegabar = 2 := by
  unfold norm omegabar; norm_num

private lemma omega_mul_omegabar : omega * omegabar = (2 : O7) := by
  apply mk_eq <;> decide

private lemma conj_mul (x y : O7) : conj (x * y) = conj x * conj y := by
  apply mk_eq <;> unfold conj <;> simp <;> ring

private lemma conj_one : conj 1 = 1 := by
  apply mk_eq <;> decide

private lemma conj_omega : conj omega = omegabar := by
  apply mk_eq <;> decide

private lemma conj_pow (x : O7) (k : ℕ) : conj (x ^ k) = (conj x) ^ k := by
  induction k with
  | zero => simpa using conj_one
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]

private lemma omegabar_pow_b (k : ℕ) : (omegabar ^ k).b = -(omega ^ k).b := by
  rw [← conj_omega, ← conj_pow]
  rfl

private lemma eq_pm_one_of_norm_one (x : O7) (hx : norm x = 1) : x = 1 ∨ x = -1 := by
  unfold norm at hx
  have h4 : (2 * x.a + x.b) ^ 2 + 7 * x.b ^ 2 = 4 := by linarith
  have hb0 : x.b = 0 := by nlinarith
  have ha2 : x.a ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp ha2 with ha | ha
  · left; apply mk_eq <;> simp [ha, hb0]
  · right; apply mk_eq <;> simp [ha, hb0]

private def Prim (x : O7) : Prop := ¬ (2 ∣ x.a ∧ 2 ∣ x.b)

private lemma prim_of_mul {x y : O7} (h : Prim (x * y)) : Prim x := by
  intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  apply h
  refine ⟨⟨u * y.a - 2 * v * y.b, ?_⟩, ⟨u * y.b + v * y.a + v * y.b, ?_⟩⟩
  · simp [hu, hv]; ring
  · simp [hu, hv]; ring

private lemma not_prim_two_mul (x : O7) : ¬ Prim ((2 : O7) * x) := by
  intro h
  apply h
  exact ⟨⟨x.a, by simp⟩, ⟨x.b, by simp⟩⟩

private lemma div_omega {x : O7} (ha : 2 ∣ x.a) : ∃ y : O7, x = y * omega := by
  rcases ha with ⟨k, hk⟩
  refine ⟨⟨x.b + k, -k⟩, ?_⟩
  apply mk_eq
  · simp [omega, hk]
  · simp [omega]

private lemma div_omegabar {x : O7} (hab : 2 ∣ x.a + x.b) : ∃ y : O7, x = y * omegabar := by
  rcases hab with ⟨k, hk⟩
  refine ⟨⟨-x.b, k⟩, ?_⟩
  apply mk_eq
  · simp [omegabar]; linarith
  · simp [omegabar]

/-- Any primitive element of `O7` with norm `2^k` equals `±ω^k` or `±ω̄^k`. -/
private lemma norm_pow_two_classify :
    ∀ k : ℕ, ∀ x : O7, Prim x → norm x = 2 ^ k →
      x = omega ^ k ∨ x = -omega ^ k ∨ x = omegabar ^ k ∨ x = -omegabar ^ k := by
  intro k
  induction k with
  | zero =>
    intro x _ hx
    simp only [pow_zero] at hx ⊢
    rcases eq_pm_one_of_norm_one x hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | succ k ih =>
    intro x hprim hx
    have heven : 2 ∣ x.a ∨ 2 ∣ x.a + x.b := by
      have h2 : 2 ∣ norm x := by
        rw [hx, pow_succ]
        exact ⟨2 ^ k, by ring⟩
      unfold norm at h2
      rcases h2 with ⟨t, ht⟩
      rcases Int.even_or_odd x.a with ⟨u, hu⟩ | ⟨u, hu⟩
      · left; exact ⟨u, by omega⟩
      · rcases Int.even_or_odd x.b with ⟨v, hv⟩ | ⟨v, hv⟩
        · exfalso
          have : 2 * t = 2 * (2 * u ^ 2 + 2 * u + 2 * u * v + v + 4 * v ^ 2) + 1 := by
            rw [← ht, hu, hv]; ring
          omega
        · right; exact ⟨u + v + 1, by omega⟩
    rcases heven with ha | hab
    · obtain ⟨y, rfl⟩ := div_omega ha
      have hy_norm : norm y = 2 ^ k := by
        rw [norm_mul, norm_omega, pow_succ] at hx
        linarith
      have hy_prim : Prim y := prim_of_mul hprim
      rcases ih y hy_prim hy_norm with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [pow_succ])
      · exact Or.inr (Or.inl (by rw [pow_succ]; ring))
      · cases k with
        | zero => exact Or.inl (by simp)
        | succ k' =>
          exfalso
          apply not_prim_two_mul (omegabar ^ k')
          have heq : omegabar ^ (k' + 1) * omega = (2 : O7) * omegabar ^ k' := by
            rw [pow_succ, mul_assoc, mul_comm omegabar omega, omega_mul_omegabar, mul_comm]
          rwa [← heq]
      · cases k with
        | zero => exact Or.inr (Or.inl (by simp))
        | succ k' =>
          exfalso
          apply not_prim_two_mul (-omegabar ^ k')
          have heq : -omegabar ^ (k' + 1) * omega = (2 : O7) * (-omegabar ^ k') := by
            rw [pow_succ]
            calc
              -(omegabar ^ k' * omegabar) * omega = -(omegabar ^ k' * (omega * omegabar)) := by ring
              _ = -(omegabar ^ k' * (2 : O7)) := by rw [omega_mul_omegabar]
              _ = (2 : O7) * (-omegabar ^ k') := by ring
          rwa [← heq]
    · obtain ⟨y, rfl⟩ := div_omegabar hab
      have hy_norm : norm y = 2 ^ k := by
        rw [norm_mul, norm_omegabar, pow_succ] at hx
        linarith
      have hy_prim : Prim y := prim_of_mul hprim
      rcases ih y hy_prim hy_norm with rfl | rfl | rfl | rfl
      · cases k with
        | zero => exact Or.inr (Or.inr (Or.inl (by simp)))
        | succ k' =>
          exfalso
          apply not_prim_two_mul (omega ^ k')
          have heq : omega ^ (k' + 1) * omegabar = (2 : O7) * omega ^ k' := by
            rw [pow_succ, mul_assoc, omega_mul_omegabar, mul_comm]
          rwa [← heq]
      · cases k with
        | zero => exact Or.inr (Or.inr (Or.inr (by simp)))
        | succ k' =>
          exfalso
          apply not_prim_two_mul (-omega ^ k')
          have heq : -omega ^ (k' + 1) * omegabar = (2 : O7) * (-omega ^ k') := by
            rw [pow_succ]
            calc
              -(omega ^ k' * omega) * omegabar = -(omega ^ k' * (omega * omegabar)) := by ring
              _ = -(omega ^ k' * (2 : O7)) := by rw [omega_mul_omegabar]
              _ = (2 : O7) * (-omega ^ k') := by ring
          rwa [← heq]
      · exact Or.inr (Or.inr (Or.inl (by rw [pow_succ])))
      · exact Or.inr (Or.inr (Or.inr (by rw [pow_succ]; ring)))

private lemma omega_sq : omega ^ 2 = omega - (2 : O7) := by
  apply mk_eq <;> decide

private lemma omega_pow_b_rec (k : ℕ) :
    (omega ^ (k + 2)).b = (omega ^ (k + 1)).b - 2 * (omega ^ k).b := by
  have h : omega ^ (k + 2) = omega ^ (k + 1) - (2 : O7) * omega ^ k := by
    calc
      omega ^ (k + 2) = omega ^ k * omega ^ 2 := by rw [pow_add]
      _ = omega ^ k * (omega - (2 : O7)) := by rw [omega_sq]
      _ = omega ^ (k + 1) - (2 : O7) * omega ^ k := by rw [pow_succ]; ring
  rw [h]
  simp

private lemma omega_pow_b_mod_four (t : ℕ) :
    (omega ^ (2 * t + 2)).b % 4 = 1 ∧ (omega ^ (2 * t + 3)).b % 4 = 3 := by
  induction t with
  | zero =>
    constructor <;> decide
  | succ t ih =>
    have h1 : (omega ^ (2 * (t + 1) + 2)).b =
        (omega ^ (2 * t + 3)).b - 2 * (omega ^ (2 * t + 2)).b := by
      simpa [show 2 * (t + 1) + 2 = (2 * t + 2) + 2 by omega,
        show 2 * t + 3 = (2 * t + 2) + 1 by omega] using omega_pow_b_rec (2 * t + 2)
    have h2 : (omega ^ (2 * (t + 1) + 3)).b =
        (omega ^ (2 * (t + 1) + 2)).b - 2 * (omega ^ (2 * t + 3)).b := by
      simpa [show 2 * (t + 1) + 3 = (2 * t + 3) + 2 by omega,
        show 2 * (t + 1) + 2 = (2 * t + 3) + 1 by omega] using omega_pow_b_rec (2 * t + 3)
    omega

private lemma omega_pow_b_odd_ne_one {k : ℕ} (hk3 : 3 ≤ k) (hodd : Odd k) :
    (omega ^ k).b ≠ 1 := by
  obtain ⟨t, rfl⟩ := hodd
  have ht : 1 ≤ t := by omega
  have hmod := (omega_pow_b_mod_four (t - 1)).2
  have heq : 2 * (t - 1) + 3 = 2 * t + 1 := by omega
  rw [heq] at hmod
  omega

private lemma two_mul_omega : (2 : O7) * omega = 1 + delta := by
  apply mk_eq <;> decide

private lemma delta_sq : delta ^ 2 = ((-7 : ℤ) : O7) := by
  apply mk_eq <;> decide

private lemma delta_pow_even (j : ℕ) : delta ^ (2 * j) = (((-7 : ℤ) ^ j : ℤ) : O7) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, ih, delta_sq, pow_succ]
    simp

private lemma delta_pow_odd (j : ℕ) :
    delta ^ (2 * j + 1) = (((-7 : ℤ) ^ j : ℤ) : O7) * delta := by
  rw [pow_succ, delta_pow_even]

private lemma delta_pow_b (i : ℕ) :
    (delta ^ i).b = if i % 2 = 1 then 2 * (-7 : ℤ) ^ (i / 2) else 0 := by
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, delta_pow_even, intCast_b]
    rw [if_neg (by omega)]
  · rw [delta_pow_odd, mul_b, intCast_a, intCast_b, if_pos (by omega)]
    rw [show (2 * j + 1) / 2 = j by omega]
    simp [delta]
    ring

private lemma binom_identity (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ (m - 1) * (omega ^ m).b =
      ∑ j ∈ Finset.range m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
  have hpow : ((2 : O7) * omega) ^ m = (1 + delta) ^ m := by rw [two_mul_omega]
  have hlhs : (((2 : O7) * omega) ^ m).b = (2 : ℤ) ^ m * (omega ^ m).b := by
    rw [mul_pow]
    have h2 : ((2 : O7) ^ m) = (((2 : ℤ) ^ m : ℤ) : O7) := by norm_cast
    rw [h2, mul_b, intCast_a, intCast_b]
    ring
  have hrhs : ((1 + delta) ^ m).b =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℤ) * (delta ^ i).b := by
    rw [add_comm, add_pow, sum_b]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  have hsum_eq :
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℤ) * (delta ^ i).b =
        2 * ∑ j ∈ Finset.range m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
    rw [Finset.mul_sum]
    have hfilt :
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℤ) * (delta ^ i).b =
          ∑ i ∈ (Finset.range (m + 1)).filter (fun i => i % 2 = 1),
            (m.choose i : ℤ) * (2 * (-7 : ℤ) ^ (i / 2)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [delta_pow_b]
      split_ifs <;> ring
    rw [hfilt]
    have hfilt2 :
        ∑ j ∈ Finset.range m, 2 * ((m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j) =
          ∑ j ∈ (Finset.range m).filter (fun j => 2 * j + 1 < m + 1),
            2 * ((m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · have hgt : m < 2 * j + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hfilt2]
    symm
    refine Finset.sum_nbij (fun j => 2 * j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hj.2, by omega⟩
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i / 2, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        omega
      · dsimp only
        omega
    · intro j _
      rw [show (2 * j + 1) / 2 = j by omega]
      ring
  have h2m : (2 : ℤ) ^ m * (omega ^ m).b =
      2 * ∑ j ∈ Finset.range m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
    rw [← hlhs, hpow, hrhs, hsum_eq]
  have hpow_split : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow_split, mul_assoc] at h2m
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2m

private lemma b_val_3 : (omega ^ 3).b = -1 := by decide
private lemma b_val_5 : (omega ^ 5).b = -1 := by decide
private lemma b_val_13 : (omega ^ 13).b = -1 := by decide

end O7

/-- 7-adic valuation recurrence for factorials: `v_7(n!) = n / 7 + v_7((n / 7)!)`. -/
private lemma fact_val7_rec (n : ℕ) :
    n.factorial.factorization 7 = n / 7 + (n / 7).factorial.factorization 7 := by
  have hp7 : Nat.Prime 7 := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.coe_add, Pi.add_apply, ih, Nat.succ_eq_add_one]
    by_cases h7 : 7 ∣ n + 1
    · obtain ⟨q, hq⟩ := h7
      have hqpos : 1 ≤ q := by omega
      have hdiv1 : (n + 1) / 7 = q := by omega
      have hdiv0 : n / 7 = q - 1 := by omega
      rw [hdiv1, hdiv0, hq]
      rw [Nat.factorization_mul (by decide : (7 : ℕ) ≠ 0) (by omega : q ≠ 0),
        Finsupp.coe_add, Pi.add_apply, hp7.factorization_self]
      have hqfact : q.factorial = q * (q - 1).factorial := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ, show q - 1 + 1 = q by omega]
      rw [hqfact, Nat.factorization_mul (by omega : q ≠ 0) (Nat.factorial_ne_zero _),
        Finsupp.coe_add, Pi.add_apply]
      omega
    · have hzero : (n + 1).factorization 7 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd h7
      have hdiv : (n + 1) / 7 = n / 7 := by omega
      rw [hzero, hdiv, zero_add]

/-- Elementary Legendre bound: `6 * v_7(n!) ≤ n` for every `n`. -/
private lemma six_mul_fact_val7_le (n : ℕ) : 6 * n.factorial.factorization 7 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h7 : n < 7
    · have h0 : n.factorial.factorization 7 = 0 := by
        rw [fact_val7_rec, Nat.div_eq_of_lt h7]
        simp
      omega
    · rw [fact_val7_rec]
      have hlt : n / 7 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (n / 7) hlt
      omega

private lemma fact_val7_lt_of_odd {j : ℕ} (hj : 1 ≤ j) :
    (2 * j + 1).factorial.factorization 7 < j := by
  have h := six_mul_fact_val7_le (2 * j + 1)
  omega

/-- Falling factorial as an integer polynomial. -/
private def descZ (x : ℤ) (t : ℕ) : ℤ :=
  ∏ i ∈ Finset.range t, (x - (i : ℤ))

private lemma descZ_nat (n t : ℕ) :
    (t.factorial : ℤ) * (n.choose t : ℤ) = descZ (n : ℤ) t := by
  have hnat : t.factorial * n.choose t = n.descFactorial t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hcast : (t.factorial : ℤ) * (n.choose t : ℤ) = (n.descFactorial t : ℤ) := by
    exact_mod_cast hnat
  rw [hcast]
  unfold descZ
  by_cases hlt : n < t
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self (n : ℤ))
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    exact Nat.cast_sub hi_le

private lemma descZ_sub_dvd {x y d : ℤ} (hxy : d ∣ x - y) (t : ℕ) :
    d ∣ descZ x t - descZ y t := by
  unfold descZ
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep :
        (∏ i ∈ Finset.range t, (x - ↑i)) * (x - ↑t) -
          (∏ i ∈ Finset.range t, (y - ↑i)) * (y - ↑t) =
        ((∏ i ∈ Finset.range t, (x - ↑i)) - (∏ i ∈ Finset.range t, (y - ↑i))) * (x - ↑t) +
          (∏ i ∈ Finset.range t, (y - ↑i)) * (x - y) := by ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hxy _)

/-- Termwise 7-adic congruence for `j ≥ 1`. -/
private lemma term_congr {m m₀ r j : ℕ} (hj : 1 ≤ j)
    (hdiv : (7 : ℤ) ^ r ∣ (m : ℤ) - (m₀ : ℤ)) :
    (7 : ℤ) ^ (r + 1) ∣
      ((m.choose (2 * j + 1) : ℤ) - (m₀.choose (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
  set t := 2 * j + 1
  set e := t.factorial.factorization 7
  have hp7 : Nat.Prime 7 := by decide
  have he_lt : e < j := fact_val7_lt_of_odd hj
  have hpow_dvd : 7 ^ e ∣ t.factorial := Nat.ordProj_dvd t.factorial 7
  obtain ⟨u, hu⟩ := hpow_dvd
  have hu_not_dvd : ¬ 7 ∣ u := by
    intro h7u
    have h1 : 7 ^ (e + 1) ∣ t.factorial := by
      rcases h7u with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [hu, hv, pow_succ]
      ring
    have hle := (hp7.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero t)).mp h1
    omega
  have hcop : IsCoprime ((7 : ℤ) ^ (r + 1)) (u : ℤ) := by
    have hnat : Nat.Coprime (7 ^ (r + 1)) u :=
      (hp7.coprime_iff_not_dvd.mpr hu_not_dvd).pow_left (r + 1)
    exact_mod_cast hnat.isCoprime
  have hdesc : (7 : ℤ) ^ r ∣ descZ (m : ℤ) t - descZ (m₀ : ℤ) t :=
    descZ_sub_dvd hdiv t
  have hmul :
      (u : ℤ) * (((m.choose t : ℤ) - (m₀.choose t : ℤ)) * (-7 : ℤ) ^ j) =
        (-1 : ℤ) ^ j * (7 : ℤ) ^ (j - e) * (descZ (m : ℤ) t - descZ (m₀ : ℤ) t) := by
    have hfact : (t.factorial : ℤ) = (7 : ℤ) ^ e * (u : ℤ) := by exact_mod_cast hu
    have h7split : (-7 : ℤ) ^ j = (-1 : ℤ) ^ j * (7 : ℤ) ^ (j - e) * (7 : ℤ) ^ e := by
      rw [show (-7 : ℤ) = (-1 : ℤ) * 7 by ring, mul_pow, mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_of_lt he_lt)]
    rw [h7split, ← descZ_nat m t, ← descZ_nat m₀ t, hfact]
    ring
  have hdvd_mul : (7 : ℤ) ^ (r + 1) ∣
      (u : ℤ) * (((m.choose t : ℤ) - (m₀.choose t : ℤ)) * (-7 : ℤ) ^ j) := by
    rw [hmul]
    obtain ⟨c, hc⟩ := hdesc
    refine ⟨(-1 : ℤ) ^ j * (7 : ℤ) ^ (j - e - 1) * c, ?_⟩
    rw [hc]
    have hje : (7 : ℤ) ^ (j - e) = (7 : ℤ) ^ (j - e - 1) * 7 := by
      conv_lhs => rw [show j - e = (j - e - 1) + 1 by omega, pow_succ]
    rw [hje, pow_succ]
    ring
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-- Lifting the exponent for `8 = 2^3`: `7^(r + 1) ∣ 8^(7^r) - 1`. -/
private lemma eight_pow_seven_pow_sub_one (r : ℕ) :
    (7 : ℤ) ^ (r + 1) ∣ (8 : ℤ) ^ (7 ^ r) - 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    have ha : (8 : ℤ) ^ (7 ^ r) = 1 + (7 : ℤ) ^ (r + 1) * c := by linarith
    have hpow7 : (8 : ℤ) ^ (7 ^ (r + 1)) = ((8 : ℤ) ^ (7 ^ r)) ^ 7 := by
      rw [← pow_mul, pow_succ]
    rw [hpow7, ha]
    set d : ℤ := (7 : ℤ) ^ (r + 1) * c
    have hexp :
        (1 + d) ^ 7 - 1 =
          7 * d + d ^ 2 * (21 + 35 * d + 35 * d ^ 2 + 21 * d ^ 3 + 7 * d ^ 4 + d ^ 5) := by
      ring
    rw [hexp]
    apply dvd_add
    · refine ⟨c, ?_⟩
      dsimp [d]
      rw [pow_succ]
      ring
    · apply dvd_mul_of_dvd_left
      refine ⟨(7 : ℤ) ^ r * c ^ 2, ?_⟩
      dsimp [d]
      rw [mul_pow, ← pow_mul, show (r + 1) * 2 = (r + 1 + 1) + r by omega, pow_add]
      ring

private lemma pow_two_diff_dvd {m m₀ r : ℕ} (hle : m₀ ≤ m) (hm₀ : 1 ≤ m₀)
    (h3 : 3 ∣ m - m₀) (h7 : 7 ^ r ∣ m - m₀) :
    (7 : ℤ) ^ (r + 1) ∣ (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1) := by
  have hcop : Nat.Coprime 3 (7 ^ r) :=
    (by decide : Nat.Coprime 3 7).pow_right r
  have hmul_dvd : 3 * 7 ^ r ∣ m - m₀ := hcop.mul_dvd_of_dvd_of_dvd h3 h7
  obtain ⟨t, ht⟩ := hmul_dvd
  have hsplit :
      (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1) =
        (2 : ℤ) ^ (m₀ - 1) * (((8 : ℤ) ^ (7 ^ r)) ^ t - 1) := by
    have hm_eq : m - 1 = (m₀ - 1) + 3 * (7 ^ r * t) := by
      have : 3 * 7 ^ r * t = 3 * (7 ^ r * t) := by ring
      omega
    have h8 : (2 : ℤ) ^ (3 * (7 ^ r * t)) = ((8 : ℤ) ^ (7 ^ r)) ^ t := by
      rw [pow_mul, show (2 : ℤ) ^ 3 = 8 by norm_num, pow_mul]
    rw [hm_eq, pow_add, h8]
    ring
  rw [hsplit]
  apply dvd_mul_of_dvd_right
  exact dvd_trans (eight_pow_seven_pow_sub_one r) (sub_one_dvd_pow_sub_one _ t)

/-- If `m ≥ 3` is odd and `(ω^m).b = -1`, then `m ∈ {3, 5, 13}`. -/
private lemma odd_solution_classify {m : ℕ} (hm3 : 3 ≤ m) (_hodd : Odd m)
    (hb : (O7.omega ^ m).b = -1) : m = 3 ∨ m = 5 ∨ m = 13 := by
  -- Step 1: Reduce modulo 7 to find m₀ ∈ {3, 5, 13} with m ≡ m₀ (mod 21).
  have hmod7 : (7 : ℤ) ∣ (m : ℤ) + (2 : ℤ) ^ (m - 1) := by
    have hid := O7.binom_identity m (by omega)
    rw [hb, mul_neg_one] at hid
    have hsplit :
        ∑ j ∈ Finset.range m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j =
          (m : ℤ) + ∑ j ∈ Finset.Ico 1 m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
      rw [show Finset.range m = insert 0 (Finset.Ico 1 m) from by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp)]
      simp
    have htail : (7 : ℤ) ∣
        ∑ j ∈ Finset.Ico 1 m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
      apply Finset.dvd_sum
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      apply dvd_mul_of_dvd_right
      refine ⟨-((-7 : ℤ) ^ (j - 1)), ?_⟩
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      ring
    have heq : (m : ℤ) + (2 : ℤ) ^ (m - 1) =
        -(∑ j ∈ Finset.Ico 1 m, (m.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j) := by
      linarith
    rw [heq]
    exact dvd_neg.mpr htail
  have h2pow_mod7 : ∀ k : ℕ, (2 : ℤ) ^ k % 7 =
      if k % 3 = 0 then 1 else if k % 3 = 1 then 2 else 4 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Int.mul_emod, ih]
      have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases h : k % 3
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp [h1]
      · have h2 : (k + 1) % 3 = 2 := by omega
        simp [h2]
      · have h0 : (k + 1) % 3 = 0 := by omega
        simp [h0]
  have h2m := h2pow_mod7 (m - 1)
  have hm7_zero : ((m : ℤ) + (2 : ℤ) ^ (m - 1)) % 7 = 0 := Int.emod_eq_zero_of_dvd hmod7
  -- Determine the unique base solution m₀ ∈ {3, 5, 13} in the same mod-21 class as m.
  have hex_base : ∃ m₀ : ℕ, (m₀ = 3 ∨ m₀ = 5 ∨ m₀ = 13) ∧
      m₀ ≤ m ∧ 3 ∣ m - m₀ ∧ 7 ∣ m - m₀ := by
    have hrem3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hrem3 with h0 | h1 | h2
    · have hm1_3 : (m - 1) % 3 = 2 := by omega
      rw [hm1_3] at h2m
      norm_num at h2m
      have hm7 : m % 7 = 3 := by omega
      exact ⟨3, Or.inl rfl, hm3, by omega, by omega⟩
    · have hm1_3 : (m - 1) % 3 = 0 := by omega
      rw [hm1_3] at h2m
      norm_num at h2m
      have hm7 : m % 7 = 6 := by omega
      have hge13 : 13 ≤ m := by omega
      exact ⟨13, Or.inr (Or.inr rfl), hge13, by omega, by omega⟩
    · have hm1_3 : (m - 1) % 3 = 1 := by omega
      rw [hm1_3] at h2m
      norm_num at h2m
      have hm7 : m % 7 = 5 := by omega
      have hge5 : 5 ≤ m := by omega
      exact ⟨5, Or.inr (Or.inl rfl), hge5, by omega, by omega⟩
  obtain ⟨m₀, hm₀_mem, hm₀_le, h3_dvd, h7_dvd⟩ := hex_base
  by_cases heq : m = m₀
  · simpa [heq] using hm₀_mem
  · exfalso
    have hne : m - m₀ ≠ 0 := by omega
    have hp7 : Nat.Prime 7 := by decide
    set r := (m - m₀).factorization 7
    have hr1 : 1 ≤ r := (hp7.dvd_iff_one_le_factorization hne).mp h7_dvd
    have h7r_nat : 7 ^ r ∣ m - m₀ := Nat.ordProj_dvd (m - m₀) 7
    have h7r_not : ¬ 7 ^ (r + 1) ∣ m - m₀ := by
      intro hd
      have := (hp7.pow_dvd_iff_le_factorization hne).mp hd
      omega
    have h7r_int : (7 : ℤ) ^ r ∣ (m : ℤ) - (m₀ : ℤ) := by
      have : ((7 ^ r : ℕ) : ℤ) ∣ ((m - m₀ : ℕ) : ℤ) := Int.ofNat_dvd.mpr h7r_nat
      rwa [Nat.cast_pow, Nat.cast_sub hm₀_le] at this
    have hb₀ : (O7.omega ^ m₀).b = -1 := by
      rcases hm₀_mem with rfl | rfl | rfl
      · exact O7.b_val_3
      · exact O7.b_val_5
      · exact O7.b_val_13
    have hm₀_pos : 1 ≤ m₀ := by rcases hm₀_mem with rfl | rfl | rfl <;> omega
    have hid_m := O7.binom_identity m (by omega)
    have hid_m₀ := O7.binom_identity m₀ hm₀_pos
    rw [hb, mul_neg_one] at hid_m
    rw [hb₀, mul_neg_one] at hid_m₀
    -- Extend the sum for m₀ from `range m₀` to `range m`.
    have hid_m₀_ext :
        -(2 : ℤ) ^ (m₀ - 1) =
          ∑ j ∈ Finset.range m, (m₀.choose (2 * j + 1) : ℤ) * (-7 : ℤ) ^ j := by
      rw [hid_m₀]
      refine Finset.sum_subset (Finset.range_mono hm₀_le) ?_
      intro j _ hj_not
      have hj_ge : m₀ ≤ j := by
        simp only [Finset.mem_range] at hj_not
        omega
      have hgt : m₀ < 2 * j + 1 := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    -- Subtract the two identities.
    have hdiff_eq :
        -((2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1)) =
          ((m : ℤ) - (m₀ : ℤ)) +
            ∑ j ∈ Finset.Ico 1 m,
              ((m.choose (2 * j + 1) : ℤ) - (m₀.choose (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
      have hsub :
          -((2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1)) =
            ∑ j ∈ Finset.range m,
              ((m.choose (2 * j + 1) : ℤ) - (m₀.choose (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
        have : -((2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1)) =
            (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m₀ - 1)) := by ring
        rw [this, hid_m, hid_m₀_ext, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      rw [show Finset.range m = insert 0 (Finset.Ico 1 m) from by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp)]
      simp
    have hlhs_dvd : (7 : ℤ) ^ (r + 1) ∣ -((2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1)) :=
      dvd_neg.mpr (pow_two_diff_dvd hm₀_le hm₀_pos h3_dvd h7r_nat)
    have htail_dvd :
        (7 : ℤ) ^ (r + 1) ∣
          ∑ j ∈ Finset.Ico 1 m,
            ((m.choose (2 * j + 1) : ℤ) - (m₀.choose (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
      apply Finset.dvd_sum
      intro j hj
      exact term_congr (Finset.mem_Ico.mp hj).1 h7r_int
    have hmain_dvd : (7 : ℤ) ^ (r + 1) ∣ (m : ℤ) - (m₀ : ℤ) := by
      have : (m : ℤ) - (m₀ : ℤ) =
          (-((2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ (m₀ - 1))) -
            ∑ j ∈ Finset.Ico 1 m,
              ((m.choose (2 * j + 1) : ℤ) - (m₀.choose (2 * j + 1) : ℤ)) * (-7 : ℤ) ^ j := by
        linarith
      rw [this]
      exact dvd_sub hlhs_dvd htail_dvd
    have hnat_dvd : 7 ^ (r + 1) ∣ m - m₀ := by
      rw [← Nat.cast_sub hm₀_le] at hmain_dvd
      have hcast : ((7 ^ (r + 1) : ℕ) : ℤ) ∣ ((m - m₀ : ℕ) : ℤ) := by
        simpa [Nat.cast_pow] using hmain_dvd
      exact Int.ofNat_dvd.mp hcast
    exact h7r_not hnat_dvd

end OeisA281622RN

theorem OMA.solution : OMA.R_oeis_a281622_R1_H2_R1.H1 := by
  intro p m hp hodd hsig
  -- Expand σ(p^2) = 1 + p + p^2.
  have hsig_val : ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  have hm_ge4 : 4 ≤ m := by
    by_contra hlt
    have hlt' : m < 4 := by omega
    have hpow : 2 ^ m ≤ 8 := by
      interval_cases m <;> norm_num
    have hp2 : 9 ≤ p ^ 2 := by nlinarith
    omega
  have heq_nat : p ^ 2 + p + 2 = 2 ^ m := by
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  -- Exclude even m: if m = 2*t, then (2p + 1)^2 + 7 = (2^(t+1))^2 is impossible for t ≥ 2.
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | h
    · exfalso
      have ht2 : 2 ≤ t := by omega
      have h2t : 8 ≤ 2 ^ (t + 1) := by
        have : 2 ^ 3 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hsq : (2 * p + 1) ^ 2 + 7 = (2 ^ (t + 1)) ^ 2 := by
        have hmul : 4 * (p ^ 2 + p + 2) = 4 * 2 ^ (t + t) := by rw [heq_nat]
        have hpow : 4 * 2 ^ (t + t) = (2 ^ (t + 1)) ^ 2 := by
          rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul]
          congr 1
          omega
        nlinarith
      have hlt : 2 * p + 1 < 2 ^ (t + 1) := by nlinarith
      have hle : 2 * p + 1 ≤ 2 ^ (t + 1) - 1 := by omega
      have hsq_le : (2 * p + 1) ^ 2 ≤ (2 ^ (t + 1) - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      have hsub : (2 ^ (t + 1) - 1) ^ 2 + 2 * 2 ^ (t + 1) = (2 ^ (t + 1)) ^ 2 + 1 := by
        zify [show 1 ≤ 2 ^ (t + 1) by omega]
        ring
      omega
    · exact h
  have hm5 : 5 ≤ m := by
    obtain ⟨t, ht⟩ := hm_odd
    omega
  -- Factor z = p + ω in O7.
  let z : OeisA281622RN.O7 := ⟨(p : ℤ), 1⟩
  have hz_norm : OeisA281622RN.O7.norm z = 2 ^ m := by
    change (p : ℤ) ^ 2 + (p : ℤ) * 1 + 2 * 1 ^ 2 = 2 ^ m
    have : ((p ^ 2 + p + 2 : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast heq_nat
    push_cast at this
    linarith
  have hz_prim : OeisA281622RN.O7.Prim z := by
    intro ⟨_, h1⟩
    norm_num [z] at h1
  have hclass := OeisA281622RN.O7.norm_pow_two_classify m z hz_prim hz_norm
  have hb_pm : (OeisA281622RN.O7.omega ^ m).b = 1 ∨ (OeisA281622RN.O7.omega ^ m).b = -1 := by
    rcases hclass with h | h | h | h
    · left
      have := congrArg OeisA281622RN.O7.b h
      simpa [z] using this.symm
    · right
      have := congrArg OeisA281622RN.O7.b h
      simp [z] at this
      omega
    · right
      have := congrArg OeisA281622RN.O7.b h
      rw [OeisA281622RN.O7.omegabar_pow_b] at this
      simp [z] at this
      omega
    · left
      have := congrArg OeisA281622RN.O7.b h
      simp only [z, OeisA281622RN.O7.neg_b] at this
      rw [OeisA281622RN.O7.omegabar_pow_b] at this
      omega
  have hb_neg : (OeisA281622RN.O7.omega ^ m).b = -1 := by
    rcases hb_pm with h1 | hneg
    · exact absurd h1 (OeisA281622RN.O7.omega_pow_b_odd_ne_one (by omega) hm_odd)
    · exact hneg
  rcases OeisA281622RN.odd_solution_classify (by omega) hm_odd hb_neg with rfl | rfl | rfl
  · omega
  · norm_num at heq_nat
    nlinarith
  · exfalso
    norm_num at heq_nat
    have hp90 : p = 90 := by nlinarith
    rw [hp90] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
