import OMAReductions.R_mo_306499_R1

-- Step mo-306499.R1.H3: hypothesis H3 of reduction mo-306499.R1
-- Credit: @StefanSpengler
-- H3 := ∀ f : ℕ → ℕ, (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) → f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) → ∀ n : ℕ, 1 < n → (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ a g : ℕ, g ≤ 17 ∧ (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-!
# Orbits of the exp-divisor game with small powers are eventually periodic

Suppose the orbit of `n` never repeats and from some point on every member is `a ^ g` with `a`
not a perfect power and `g ≤ 17`. The members tend to infinity, so eventually `17 < a`, `2 ≤ g`
and the one-step formula reads `a' ^ g' = P(g) * a ^ s(g)` with `P(g) = ∏ d ∣ g, d ≤ 1728` and
`s(g) = σ(g) - g`. In logarithms, with `L = log (a ^ g)`,

  `L' = log P(g) + (s(g) / g) * L`.

The factor `s(g) / g` is at most `15 / 16` except for `g = 6` (factor `1`) and `g = 12` (factor
`4 / 3`). Two facts control these:

* after `g = 6` the next power is not divisible by `3`, because `36 * a ^ 6` is not a cube;
* after `g = 12` the next power is odd, because `1728 * a ^ 16` is not a square.

With the weights `w 6 = 103`, `w 12 = 100`, `w g = 70` for odd `g` and `w g = 100` otherwise,
every allowed step satisfies `100 * s(g) * w g' ≤ 99 * g * w g` (a finite check), so
`V = w g * L` obeys `V' ≤ 103 * log 1728 + (99 / 100) * V` and stays bounded. A bounded orbit
without repetition is impossible.
-/

namespace OMA.Aux_mo_306499_R1_H3

open Finset

theorem nonpow_two : ∀ b k : ℕ, b ^ k = 2 → k = 1 := fun _ _ h =>
  (Nat.prime_two.pow_eq_iff.mp h).2

/-- Without overlap the product over the union splits. -/
theorem prod_formula {a g : ℕ} (ha : 2 ≤ a) (h : g < a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have h1 : a ^ e ≤ g := Nat.divisor_le hx
    have h2 : 0 < e := Nat.pos_of_mem_properDivisors he
    have h3 : a ≤ a ^ e := Nat.le_self_pow h2.ne' a
    omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
    Finset.prod_pow_eq_pow_sum]

/-- The weight of a power. -/
def wt (g : ℕ) : ℕ :=
  if g = 6 then 103 else if g = 12 then 100 else if g % 2 = 1 then 70 else 100

theorem wt_le (g : ℕ) : wt g ≤ 103 := by
  unfold wt
  split_ifs <;> norm_num

theorem wt_ge (g : ℕ) : 70 ≤ wt g := by
  unfold wt
  split_ifs <;> norm_num

/-- Every allowed step contracts the weighted size. -/
theorem weight_step : ∀ g ∈ Finset.Icc 2 17, ∀ g' ∈ Finset.Icc 2 17,
    (g = 6 → ¬ 3 ∣ g') → (g = 12 → ¬ 2 ∣ g') →
    100 * (∑ e ∈ g.properDivisors, e) * wt g' ≤ 99 * g * wt g := by
  decide

theorem prod_divisors_le : ∀ g ∈ Finset.Icc 2 17, ∏ d ∈ g.divisors, d ≤ 1728 := by
  decide

theorem prod_divisors_six : ∏ d ∈ Nat.divisors 6, d = 36 := by decide

theorem sum_properDivisors_six : ∑ e ∈ Nat.properDivisors 6, e = 6 := by decide

theorem prod_divisors_twelve : ∏ d ∈ Nat.divisors 12, d = 1728 := by decide

theorem sum_properDivisors_twelve : ∑ e ∈ Nat.properDivisors 12, e = 16 := by decide

theorem factorization_36 : (36 : ℕ).factorization 2 = 2 := by
  have h : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

theorem factorization_1728 : (1728 : ℕ).factorization 3 = 3 := by
  have h : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

/-- If `c ^ k = P * b ^ k` then `k` divides every exponent of `P`. -/
theorem dvd_factorization_of_pow_eq {c b P k : ℕ} (q : ℕ) (hP : P ≠ 0) (hb : b ≠ 0)
    (h : c ^ k = P * b ^ k) : k ∣ P.factorization q := by
  have h1 := congrArg (fun x => x.factorization q) h
  simp only [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero _ hb),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h1
  have h2 : k ∣ P.factorization q + k * b.factorization q := ⟨_, h1.symm⟩
  have h3 := Nat.dvd_sub h2 (Dvd.intro _ rfl : k ∣ k * b.factorization q)
  rwa [Nat.add_sub_cancel] at h3

/-- `36 * a ^ 6` is not a perfect power with exponent divisible by `3`. -/
theorem not_three_dvd_after_six {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 36 * a ^ 6) :
    ¬ 3 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 3 = 36 * (a ^ 2) ^ 3 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 3]
    exact h
  have h3 := dvd_factorization_of_pow_eq 2 (by norm_num) (pow_ne_zero 2 ha) h'
  rw [factorization_36] at h3
  omega

/-- `1728 * a ^ 16` is not a perfect power with even exponent. -/
theorem not_two_dvd_after_twelve {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 1728 * a ^ 16) :
    ¬ 2 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 2 = 1728 * (a ^ 8) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 2]
    exact h
  have h3 := dvd_factorization_of_pow_eq 3 (by norm_num) (pow_ne_zero 8 ha) h'
  rw [factorization_1728] at h3
  omega

/-- One step of the weighted size. -/
theorem step_bound (w w' s g : ℕ) (logP C L L' : ℝ) (hg : 0 < g) (hw' : w' ≤ 103)
    (hlogP0 : 0 ≤ logP) (hlogP : logP ≤ C) (hL : 0 ≤ L)
    (hstep : 100 * s * w' ≤ 99 * g * w) (hrec : L' = logP + ((s : ℝ) / (g : ℝ)) * L) :
    (w' : ℝ) * L' ≤ 103 * C + 99 / 100 * ((w : ℝ) * L) := by
  have hw'R : (w' : ℝ) ≤ 103 := by exact_mod_cast hw'
  have hw'0 : (0 : ℝ) ≤ (w' : ℝ) := Nat.cast_nonneg w'
  have h1 : (w' : ℝ) * logP ≤ 103 * C := by nlinarith
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hst : (100 : ℝ) * (s : ℝ) * (w' : ℝ) ≤ 99 * (g : ℝ) * (w : ℝ) := by exact_mod_cast hstep
  have h2 : (w' : ℝ) * ((s : ℝ) / (g : ℝ)) ≤ 99 / 100 * (w : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hgR]
    nlinarith
  calc (w' : ℝ) * L' = (w' : ℝ) * logP + ((w' : ℝ) * ((s : ℝ) / (g : ℝ))) * L := by
        rw [hrec]
        ring
    _ ≤ 103 * C + (99 / 100 * (w : ℝ)) * L :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 hL)
    _ = 103 * C + 99 / 100 * ((w : ℝ) * L) := by ring

end OMA.Aux_mo_306499_R1_H3

open OMA.Aux_mo_306499_R1_H3

theorem OMA.solution : OMA.R_mo_306499_R1.H3 := by
  intro f hF n _ hK
  obtain ⟨K, hK⟩ := hK
  have hf1 : f 1 = 1 := by
    have h := hF 2 0 nonpow_two
    simpa using h
  by_contra hcon
  have hne : ∀ k p : ℕ, 0 < p → f^[k + p] n ≠ f^[k] n := fun k p hp h => hcon ⟨k, p, hp, h⟩
  have hne1 : ∀ k, f^[k] n ≠ 1 := by
    intro k h
    apply hne k 1 one_pos
    rw [Function.iterate_succ_apply', h, hf1]
  have hinj : Function.Injective (fun k => f^[k] n) := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · refine hne i (j - i) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij.symm
    · refine hne j (i - j) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij
  have hfinite : ∀ N : ℕ, ∃ M : ℕ, ∀ k : ℕ, f^[k] n ≤ N → k ≤ M := by
    intro N
    have hfin : {k | f^[k] n ≤ N}.Finite := (Set.finite_Iic N).preimage hinj.injOn
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M, fun k hk => hM hk⟩
  obtain ⟨M, hM⟩ := hfinite (17 ^ 17)
  have hroot : ∀ i, ∃ a g : ℕ, g ≤ 17 ∧ (∀ b j : ℕ, b ^ j = a → j = 1) ∧
      f^[max K (M + 1) + i] n = a ^ g :=
    fun i => hK _ (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  choose b g hg17 hbnp hbeq using hroot
  have hbig : ∀ i, 17 < b i := by
    intro i
    by_contra hle
    have h1 : f^[max K (M + 1) + i] n ≤ 17 ^ 17 := by
      rw [hbeq]
      calc b i ^ g i ≤ 17 ^ g i := Nat.pow_le_pow_left (not_lt.mp hle) _
        _ ≤ 17 ^ 17 := Nat.pow_le_pow_right (by norm_num) (hg17 i)
    have h2 : max K (M + 1) + i ≤ M := hM _ h1
    have h3 : M + 1 ≤ max K (M + 1) := le_max_right _ _
    omega
  have hg2 : ∀ i, 2 ≤ g i := by
    intro i
    by_contra h
    have h01 : g i = 0 ∨ g i = 1 := by omega
    rcases h01 with h0 | h1
    · apply hne1 (max K (M + 1) + i)
      rw [hbeq, h0, pow_zero]
    · apply hne1 (max K (M + 1) + i + 1)
      rw [Function.iterate_succ_apply', hbeq, h1, hF (b i) 1 (hbnp i)]
      simp
  have hrec : ∀ i, b (i + 1) ^ g (i + 1)
      = (∏ d ∈ (g i).divisors, d) * b i ^ (∑ e ∈ (g i).properDivisors, e) := by
    intro i
    rw [← hbeq (i + 1), ← add_assoc, Function.iterate_succ_apply', hbeq i,
      hF (b i) (g i) (hbnp i)]
    exact prod_formula (by have := hbig i; omega) (lt_of_le_of_lt (hg17 i) (hbig i))
  have hb0 : ∀ i, b i ≠ 0 := fun i => by
    have := hbig i
    omega
  -- the two forbidden transitions
  have ht6 : ∀ i, g i = 6 → ¬ 3 ∣ g (i + 1) := by
    intro i h6
    have h := hrec i
    rw [h6, prod_divisors_six, sum_properDivisors_six] at h
    exact not_three_dvd_after_six (hb0 i) h
  have ht12 : ∀ i, g i = 12 → ¬ 2 ∣ g (i + 1) := by
    intro i h12
    have h := hrec i
    rw [h12, prod_divisors_twelve, sum_properDivisors_twelve] at h
    exact not_two_dvd_after_twelve (hb0 i) h
  -- logarithmic sizes
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, ∀ i, L i = (g i : ℝ) * Real.log (b i : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hbR : ∀ i, (1 : ℝ) ≤ (b i : ℝ) := fun i => by
    have := hbig i
    exact_mod_cast (by omega : 1 ≤ b i)
  have hL0 : ∀ i, 0 ≤ L i := by
    intro i
    rw [hLdef]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hbR i))
  have hP0 : ∀ i, (∏ d ∈ (g i).divisors, d) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  have hLrec : ∀ i, L (i + 1) = Real.log ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)
      + ((∑ e ∈ (g i).properDivisors, e : ℕ) : ℝ) / (g i : ℝ) * L i := by
    intro i
    have h : ((b (i + 1) : ℝ)) ^ g (i + 1)
        = ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) * (b i : ℝ) ^ (∑ e ∈ (g i).properDivisors, e) := by
      exact_mod_cast hrec i
    have hlog := congrArg Real.log h
    have hPR : ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hP0 i
    have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast hb0 i
    rw [Real.log_pow, Real.log_mul hPR (pow_ne_zero _ hbi), Real.log_pow] at hlog
    have hgi : (g i : ℝ) ≠ 0 := by
      have := hg2 i
      exact_mod_cast (by omega : g i ≠ 0)
    rw [hLdef (i + 1), hLdef i, hlog]
    field_simp
  -- the weighted size stays bounded
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.log 1728 := ⟨_, rfl⟩
  have hstep : ∀ i, (wt (g (i + 1)) : ℝ) * L (i + 1)
      ≤ 103 * C + 99 / 100 * ((wt (g i) : ℝ) * L i) := by
    intro i
    have hmem : g i ∈ Finset.Icc 2 17 := Finset.mem_Icc.mpr ⟨hg2 i, hg17 i⟩
    have hmem' : g (i + 1) ∈ Finset.Icc 2 17 := Finset.mem_Icc.mpr ⟨hg2 (i + 1), hg17 (i + 1)⟩
    have hPpos : 1 ≤ ∏ d ∈ (g i).divisors, d := Nat.pos_of_ne_zero (hP0 i)
    have hPle : ∏ d ∈ (g i).divisors, d ≤ 1728 := prod_divisors_le (g i) hmem
    have hP1 : (1 : ℝ) ≤ ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) := by exact_mod_cast hPpos
    have hP2 : ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ) ≤ 1728 := by exact_mod_cast hPle
    refine step_bound (wt (g i)) (wt (g (i + 1))) (∑ e ∈ (g i).properDivisors, e) (g i)
      (Real.log ((∏ d ∈ (g i).divisors, d : ℕ) : ℝ)) C (L i) (L (i + 1))
      (by have := hg2 i; omega) (wt_le _) (Real.log_nonneg hP1) ?_ (hL0 i)
      (weight_step (g i) hmem (g (i + 1)) hmem' (ht6 i) (ht12 i)) (hLrec i)
    rw [hC]
    exact Real.log_le_log (by linarith) hP2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max ((wt (g 0) : ℝ) * L 0) (10300 * C) := ⟨_, rfl⟩
  have hB1 : (wt (g 0) : ℝ) * L 0 ≤ B := by
    rw [hB]
    exact le_max_left _ _
  have hB2 : 10300 * C ≤ B := by
    rw [hB]
    exact le_max_right _ _
  have hV : ∀ i, (wt (g i) : ℝ) * L i ≤ B := by
    intro i
    induction i with
    | zero => exact hB1
    | succ i ih =>
      have := hstep i
      linarith
  -- so the orbit is bounded
  have hbound : ∀ i, f^[max K (M + 1) + i] n ≤ ⌊Real.exp (B / 70)⌋₊ := by
    intro i
    apply Nat.le_floor
    rw [hbeq i]
    push_cast
    have hpos : (0 : ℝ) < (b i : ℝ) ^ g i := pow_pos (by linarith [hbR i]) _
    rw [← Real.log_le_iff_le_exp hpos, Real.log_pow, ← hLdef i, le_div_iff₀ (by norm_num)]
    have h70 : (70 : ℝ) ≤ (wt (g i) : ℝ) := by exact_mod_cast wt_ge (g i)
    have h1 := hV i
    have h2 := hL0 i
    nlinarith
  obtain ⟨M2, hM2⟩ := hfinite ⌊Real.exp (B / 70)⌋₊
  have h3 := hM2 _ (hbound (M2 + 1))
  omega
