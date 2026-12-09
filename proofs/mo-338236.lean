import OMAStatements.S_mo_338236

open OMA.S_mo_338236

lemma oma_nth_prime_prime (j : ℕ) : (Nat.nth Nat.Prime j).Prime := by
  exact Nat.nth_mem j (fun hf => (Nat.infinite_setOfPred_prime hf).elim)

lemma oma_nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) := by
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma oma_nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hp : (Nat.nth Nat.Prime 0).Prime := oma_nth_prime_prime 0
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    let k := Nat.count Nat.Prime 2
    have hk : Nat.nth Nat.Prime k = 2 := Nat.nth_count Nat.prime_two
    have hk0 : k = 0 := by
      by_contra hk0
      have hpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hlt := oma_nth_prime_strictMono hpos
      rw [hk] at hlt
      have htwo := hp.two_le
      omega
    rw [hk0] at hk
    exact hk.le
  exact le_antisymm hle hp.two_le

lemma oma_nth_prime_succ_le {j q : ℕ} (hq : q.Prime)
    (h : Nat.nth Nat.Prime j < q) : Nat.nth Nat.Prime (j + 1) ≤ q := by
  let k := Nat.count Nat.Prime q
  have hk : Nat.nth Nat.Prime k = q := Nat.nth_count hq
  have hjk : j < k := by
    by_contra hn
    have hkj : k ≤ j := by omega
    have hle := oma_nth_prime_strictMono.monotone hkj
    rw [hk] at hle
    omega
  calc
    Nat.nth Nat.Prime (j + 1) ≤ Nat.nth Nat.Prime k := by
      apply oma_nth_prime_strictMono.monotone
      omega
    _ = q := hk

lemma oma_nth_prime_le_two_pow (j : ℕ) : Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) := by
  induction j with
  | zero =>
      calc
        Nat.nth Nat.Prime 0 = 2 := oma_nth_prime_zero
        _ ≤ 2 ^ (0 + 1) := by norm_num
  | succ j ih =>
      have hp : (Nat.nth Nat.Prime j).Prime := oma_nth_prime_prime j
      obtain ⟨q, hq⟩ := Nat.exists_prime_lt_and_le_two_mul
        (Nat.nth Nat.Prime j) (by
          have := hp.two_le
          omega)
      have hqdata : q.Prime ∧ Nat.nth Nat.Prime j < q ∧
          q ≤ 2 * Nat.nth Nat.Prime j := by
        simpa only [and_assoc, and_left_comm, and_comm] using hq
      obtain ⟨hqprime, hlt, hle⟩ := hqdata
      calc
        Nat.nth Nat.Prime (Nat.succ j) ≤ q := by
          simpa [Nat.succ_eq_add_one] using
            (oma_nth_prime_succ_le (j := j) (q := q) hqprime hlt)
        _ ≤ 2 * Nat.nth Nat.Prime j := hle
        _ ≤ 2 * 2 ^ (j + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (Nat.succ j + 1) := by
          rw [Nat.succ_eq_add_one]
          calc
            2 * 2 ^ (j + 1) = 2 ^ (j + 1) * 2 := mul_comm _ _
            _ = 2 ^ (j + 1 + 1) := (pow_succ _ _).symm

lemma oma_nth_prime_rpow_ge (j : ℕ) :
    1 / (2 * (Nat.nth Nat.Prime j : ℝ)) ≤
      (Nat.nth Nat.Prime j : ℝ) ^
        (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ))) := by
  let p : ℕ := Nat.nth Nat.Prime j
  have hp : p.Prime := by
    exact oma_nth_prime_prime j
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp.pos
  have hpleNat : p ≤ 2 ^ (j + 1) := by
    exact oma_nth_prime_le_two_pow j
  have hple : (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    exact_mod_cast hpleNat
  change 1 / (2 * (p : ℝ)) ≤
    (p : ℝ) ^ (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ)))
  have hpow : (p : ℝ) ^ (1 / (((j + 1 : ℕ) : ℝ))) ≤ 2 := by
    calc
      (p : ℝ) ^ (1 / (((j + 1 : ℕ) : ℝ))) ≤
          ((2 : ℝ) ^ (j + 1)) ^ (1 / (((j + 1 : ℕ) : ℝ))) := by
        apply Real.rpow_le_rpow (le_of_lt hp0) hple
        positivity
      _ = 2 := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        rw [mul_one_div, div_self hne, Real.rpow_one]
  have hcast : (((j + 2 : ℕ) : ℝ)) = (((j + 1 : ℕ) : ℝ)) + 1 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  have hexp :
      -(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ)) =
        (-1 : ℝ) + -(1 / (((j + 1 : ℕ) : ℝ))) := by
    rw [hcast]
    have hne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hexp, Real.rpow_add hp0]
  simp only [Real.rpow_neg (le_of_lt hp0), Real.rpow_one]
  have hmul :
      (p : ℝ)⁻¹ * (2 : ℝ)⁻¹ ≤
        (p : ℝ)⁻¹ * ((p : ℝ) ^ (1 / (((j + 1 : ℕ) : ℝ))))⁻¹ := by
    gcongr
  calc
    1 / (2 * (p : ℝ)) = (p : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
      simp [one_div, mul_comm]
    _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) ^ (1 / (((j + 1 : ℕ) : ℝ))))⁻¹ := hmul

lemma oma_inv_nth_prime_le_abs_term (j : ℕ) :
    (Nat.nth Nat.Prime j : ℝ)⁻¹ ≤
      |(-1 : ℝ) ^ (j + 2) * (((j + 2 : ℕ) : ℝ)) *
        (Nat.nth Nat.Prime j : ℝ) ^
          (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ)))| := by
  have hp : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by
    exact_mod_cast (oma_nth_prime_prime j).pos
  have hrpow := oma_nth_prime_rpow_ge j
  have hrpow0 :
      0 ≤ (Nat.nth Nat.Prime j : ℝ) ^
        (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ))) := by
    exact Real.rpow_nonneg (by positivity) _
  have hn0 : (0 : ℝ) ≤ (((j + 2 : ℕ) : ℝ)) := by positivity
  have habs :
      |(-1 : ℝ) ^ (j + 2) * (((j + 2 : ℕ) : ℝ)) *
          (Nat.nth Nat.Prime j : ℝ) ^
            (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ)))| =
        (((j + 2 : ℕ) : ℝ)) *
          (Nat.nth Nat.Prime j : ℝ) ^
            (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hrpow0, abs_of_nonneg hn0]
    simp
  rw [habs]
  have htwo : (2 : ℝ) ≤ (((j + 2 : ℕ) : ℝ)) := by
    exact_mod_cast (show 2 ≤ j + 2 by omega)
  have hfrac :
      (Nat.nth Nat.Prime j : ℝ)⁻¹ ≤
        (((j + 2 : ℕ) : ℝ)) * (1 / (2 * (Nat.nth Nat.Prime j : ℝ))) := by
    rw [inv_eq_one_div]
    calc
      1 / (Nat.nth Nat.Prime j : ℝ) =
          2 / (2 * (Nat.nth Nat.Prime j : ℝ)) := by
        field_simp [ne_of_gt hp]
      _ ≤ (((j + 2 : ℕ) : ℝ)) / (2 * (Nat.nth Nat.Prime j : ℝ)) := by
        gcongr
      _ = (((j + 2 : ℕ) : ℝ)) *
          (1 / (2 * (Nat.nth Nat.Prime j : ℝ))) := by
        ring
  exact hfrac.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))

lemma oma_not_summable_inv_nth_prime :
    ¬ Summable (fun j : ℕ => (Nat.nth Nat.Prime j : ℝ)⁻¹) := by
  intro h
  apply Nat.Primes.not_summable_one_div
  let e : Nat.Primes → ℕ := fun p => Nat.count Nat.Prime p
  have he : Function.Injective e := by
    intro p q hpq
    apply Subtype.ext
    have hp : Nat.nth Nat.Prime (e p) = (p : ℕ) := by
      exact Nat.nth_count p.property
    have hq : Nat.nth Nat.Prime (e q) = (q : ℕ) := by
      exact Nat.nth_count q.property
    exact calc
      (p : ℕ) = Nat.nth Nat.Prime (e p) := hp.symm
      _ = Nat.nth Nat.Prime (e q) := by rw [hpq]
      _ = (q : ℕ) := hq
  have hc := h.comp_injective he
  have heq :
      ((fun j : ℕ => (Nat.nth Nat.Prime j : ℝ)⁻¹) ∘ e) =
        (fun p : Nat.Primes => 1 / (p : ℝ)) := by
    funext p
    change (Nat.nth Nat.Prime (e p) : ℝ)⁻¹ = 1 / (p : ℝ)
    rw [Nat.nth_count p.property, inv_eq_one_div]
  rw [heq] at hc
  simpa [one_div] using hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338236.main) := by
  rintro ⟨-, hs⟩
  change Summable (fun j : ℕ =>
    (-1 : ℝ) ^ (j + 2) * (((j + 2 : ℕ) : ℝ)) *
      (Nat.nth Nat.Prime j : ℝ) ^
        (-(((j + 2 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ)))) at hs
  have hs_abs := hs.abs
  have hinv : Summable (fun j : ℕ => (Nat.nth Nat.Prime j : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le
      (fun _ => by positivity)
      (fun j => oma_inv_nth_prime_le_abs_term j)
      hs_abs
  exact oma_not_summable_inv_nth_prime hinv
