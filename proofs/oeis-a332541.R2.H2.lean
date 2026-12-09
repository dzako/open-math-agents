-- Credit: @longvvy
import OMAReductions.R_oeis_a332541_R2

/-!
# Proof of `oeis-a332541.R2.H2`

For every positive integer `n` and every odd prime `q ∣ a n`, we show:
1. Every prime divisor `q` of `a n` satisfies `q ≤ n + 2`, since `a n` is the denominator of
   `2 * (∑ k ∈ Icc 1 n, g k * g (n + 2 - k)) / (n + 1)` and each `g k` (`k ≤ n + 1`) only involves
   denominators dividing `(j + 1)` (`j ≤ k`) and `k!`.
2. From the falling-factorial polynomial `P_n(X) = ∑ j, s n j * X^j`, the Gregory coefficients `g k`
   satisfy the convolution identity `∑ j ∈ Icc 1 k, g j / (k + 1 - j) = 1 / (k + 1)` for all `k ≥ 1`.
3. Differentiating the truncated generating-function identity `(1 - G) * L ≡ 1 (mod X^(N+1))`
   yields the exact closed form
   `∑ k ∈ Icc 1 n, g k * g (n + 2 - k) = (n + 3) * g (n + 2) - ((2 * n + 1 : ℚ) / 2) * g (n + 1)`.
4. Writing `u k = 2^k * g k` (with `u 0 = -1`) and `r k = u k - u (k - 1)`, the identity
   `(1 - t) * Q(t) = L(2 t)` where `Q(t) = ∑ r ≥ 0, (4^r / (r + 1)) * (t * (1 - t))^r`
   implies `v_2(q_m) ≥ ⌈m / 2⌉` and by induction `v_2(r_k) ≥ ⌈k / 2⌉` for all `k ≥ 1`.
   Hence every `u_k` is a 2-adic unit and for all `n ≥ 3`,
   `2^(n+2) * S_n = (n + 3) * r (n + 2) - (n - 2) * u (n + 1)` has exact 2-adic valuation
   `v_2(n - 2) < ⌈(n + 2) / 2⌉`. Thus `padicValNat 2 (a n) ≥ n + 1 + v_2(n + 1) - v_2(n - 2)`,
   which gives `q ≤ n + 2 ≤ 2 ^ (padicValNat 2 (a n) + 1) - 1`.
-/

namespace OMA.Sol_oeis_a332541_R2_H2

open Finset Polynomial OMA.S_oeis_a332541

/-! ## Section 1: Prime-free denominators and upper bound `q ≤ n + 2` -/

private def PrimeFree (q : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 0 < b ∧ ¬ q ∣ b ∧ x = (a : ℚ) / (b : ℚ)

private lemma primeFree_zero (q : ℕ) (hq : q.Prime) : PrimeFree q 0 :=
  ⟨0, 1, Nat.one_pos, hq.not_dvd_one, by simp⟩

private lemma primeFree_int (q : ℕ) (hq : q.Prime) (a : ℤ) : PrimeFree q (a : ℚ) :=
  ⟨a, 1, Nat.one_pos, hq.not_dvd_one, by simp⟩

private lemma primeFree_add {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : PrimeFree q x) (hy : PrimeFree q y) : PrimeFree q (x + y) := by
  obtain ⟨a₁, b₁, hb₁, hq₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hq₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, Nat.mul_pos hb₁ hb₂, ?_, ?_⟩
  · intro h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact hq₁ h1
    · exact hq₂ h2
  · have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
    have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
    push_cast
    field_simp

private lemma primeFree_mul {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : PrimeFree q x) (hy : PrimeFree q y) : PrimeFree q (x * y) := by
  obtain ⟨a₁, b₁, hb₁, hq₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hq₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, Nat.mul_pos hb₁ hb₂, ?_, ?_⟩
  · intro h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact hq₁ h1
    · exact hq₂ h2
  · push_cast; ring

private lemma primeFree_div_nat {q : ℕ} (hq : q.Prime) {x : ℚ} {d : ℕ}
    (hx : PrimeFree q x) (hd : 0 < d) (hqd : ¬ q ∣ d) : PrimeFree q (x / (d : ℚ)) := by
  obtain ⟨a, b, hb, hqb, rfl⟩ := hx
  refine ⟨a, b * d, Nat.mul_pos hb hd, ?_, ?_⟩
  · intro h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact hqb h1
    · exact hqd h2
  · push_cast; ring

private lemma primeFree_sum {ι : Type*} {q : ℕ} (hq : q.Prime) (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, PrimeFree q (f i)) : PrimeFree q (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using primeFree_zero q hq
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact primeFree_add hq (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma not_dvd_den_of_primeFree {q : ℕ} (hq : q.Prime) {x : ℚ}
    (hx : PrimeFree q x) : ¬ q ∣ x.den := by
  obtain ⟨a, b, hb, hqb, hxeq⟩ := hx
  intro hqd
  have hmul : x.num * (b : ℤ) = a * (x.den : ℤ) := by
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hd' : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have h1 : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den]; exact hxeq
    have h2 : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
      rwa [div_eq_div_iff hd' hb'] at h1
    exact_mod_cast h2
  have hcop : Nat.Coprime q x.num.natAbs := by
    refine hq.coprime_iff_not_dvd.mpr fun hqn => ?_
    have hg := Nat.dvd_gcd hqn hqd
    rw [x.reduced] at hg
    exact hq.not_dvd_one hg
  have hdvd_nat : q ∣ x.num.natAbs * b := by
    have habs : (x.num * (b : ℤ)).natAbs = (a * (x.den : ℤ)).natAbs := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
    rw [habs]
    exact dvd_mul_of_dvd_right hqd a.natAbs
  exact hqb (hcop.dvd_of_dvd_mul_left hdvd_nat)

private lemma primeFree_g {q k : ℕ} (hq : q.Prime) (hk : k + 1 < q) : PrimeFree q (g k) := by
  unfold g
  have h1 : PrimeFree q (∑ j ∈ Finset.Icc 1 k, (s k j : ℚ) / (j + 1)) := by
    refine primeFree_sum hq _ _ fun j hj => ?_
    have hjle : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hnd : ¬ q ∣ (j + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)
    have hpf := primeFree_div_nat hq (primeFree_int q hq (s k j)) (Nat.succ_pos j) hnd
    simpa [Nat.cast_add, Nat.cast_one] using hpf
  have h2 : PrimeFree q (-(-1 : ℚ) ^ k * ∑ j ∈ Finset.Icc 1 k, (s k j : ℚ) / (j + 1)) := by
    have hsign : (-(-1 : ℚ) ^ k) = ((-((-1 : ℤ) ^ k) : ℤ) : ℚ) := by push_cast; ring
    rw [hsign]
    exact primeFree_mul hq (primeFree_int q hq _) h1
  have hfac : ¬ q ∣ k.factorial := by
    rw [hq.dvd_factorial]; omega
  exact primeFree_div_nat hq h2 (Nat.factorial_pos k) hfac

private lemma prime_dvd_a_le {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hdvd : q ∣ a n) :
    q ≤ n + 2 := by
  by_contra hgt
  push Not at hgt
  have hsum : PrimeFree q (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) := by
    refine primeFree_sum hq _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact primeFree_mul hq (primeFree_g hq (by omega)) (primeFree_g hq (by omega))
  have hmul : PrimeFree q (2 * ∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) := by
    simpa using primeFree_mul hq (primeFree_int q hq 2) hsum
  have hnd : ¬ q ∣ (n + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (by omega)
  have hdiv : PrimeFree q ((2 * ∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) / ((n + 1 : ℕ) : ℚ)) :=
    primeFree_div_nat hq hmul (Nat.succ_pos n) hnd
  have ha : a n = (2 * (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) / (n + 1)).den := by
    unfold a; simp [hn.ne']
  rw [ha] at hdvd
  exact not_dvd_den_of_primeFree hq (by simpa [Nat.cast_add, Nat.cast_one] using hdiv) hdvd

/-! ## Section 2: Stirling polynomials and the Gregory recurrence -/

private lemma s_zero_right (n : ℕ) (hn : 0 < n) : s n 0 = 0 := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma s_eq_zero_of_lt {n k : ℕ} (h : n < k) : s n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [s, ih (by omega : n < k), ih (by omega : n < k + 1), mul_zero, sub_zero]

private noncomputable def stirlingPoly (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (s n j : ℚ) * X ^ j

private lemma stirlingPoly_coeff (n k : ℕ) : (stirlingPoly n).coeff k = (s n k : ℚ) := by
  simp only [stirlingPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [s_eq_zero_of_lt (by omega : n < k), Int.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hblt := Finset.mem_range.mp hb
    simp [show k ≠ b by omega]

private lemma stirlingPoly_zero : stirlingPoly 0 = 1 := by
  simp [stirlingPoly, s]

private lemma stirlingPoly_succ (n : ℕ) :
    stirlingPoly (n + 1) = (X - C (n : ℚ)) * stirlingPoly n := by
  ext k
  rw [sub_mul, coeff_sub, coeff_C_mul, stirlingPoly_coeff, stirlingPoly_coeff]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, s_zero_right (n + 1) (Nat.succ_pos n)]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [s_zero_right n (Nat.pos_of_ne_zero hn)]; simp
  | succ k =>
    rw [coeff_X_mul, stirlingPoly_coeff]
    simp [s]

private lemma stirlingPoly_eval_zero (n : ℕ) (hn : 0 < n) : (stirlingPoly n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simp [stirlingPoly_succ, stirlingPoly_zero]
  | succ m ih =>
    rw [stirlingPoly_succ, eval_mul, ih, mul_zero]

private lemma stirlingPoly_eval_one (n : ℕ) (hn : 2 ≤ n) : (stirlingPoly n).eval 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m with
  | zero => simp [stirlingPoly_succ, stirlingPoly_zero]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, stirlingPoly_succ, eval_mul, ih, mul_zero]

private lemma stirlingPoly_comp_add_one (n : ℕ) :
    (stirlingPoly (n + 1)).comp (X + 1) - stirlingPoly (n + 1) =
      C ((n + 1 : ℕ) : ℚ) * stirlingPoly n := by
  induction n with
  | zero =>
    simp [stirlingPoly_succ, stirlingPoly_zero]
  | succ n ih =>
    have h1 : (stirlingPoly (n + 2)).comp (X + 1) =
        (X - C (n : ℚ)) * (stirlingPoly (n + 1)).comp (X + 1) := by
      rw [stirlingPoly_succ, mul_comp, sub_comp, X_comp, C_comp]
      have hsub : (X + 1 : ℚ[X]) - C ((n + 1 : ℕ) : ℚ) = X - C (n : ℚ) := by
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
      rw [hsub]
    have h2 : stirlingPoly (n + 2) = (X - C ((n + 1 : ℕ) : ℚ)) * stirlingPoly (n + 1) :=
      stirlingPoly_succ (n + 1)
    have h3 : (stirlingPoly (n + 1)).comp (X + 1) =
        stirlingPoly (n + 1) + C ((n + 1 : ℕ) : ℚ) * stirlingPoly n := by
      linear_combination ih
    rw [h1, h2, h3, stirlingPoly_succ n]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma poly_eq_zero_of_shift_eq {P : ℚ[X]}
    (hshift : P.comp (X + 1) = P) (h0 : P.eval 0 = 0) : P = 0 := by
  have hnat : ∀ m : ℕ, P.eval (m : ℚ) = 0 := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have := congrArg (fun Q : ℚ[X] => Q.eval (m : ℚ)) hshift
      simp only [eval_comp, eval_add, eval_X, eval_one] at this
      rw [Nat.cast_succ, this, ih]
  by_contra hne
  let S : Finset ℚ := (Finset.range (P.natDegree + 1)).image (fun m : ℕ => (m : ℚ))
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨m, _, rfl⟩ := hx
    exact (mem_roots hne).mpr (hnat m)
  have hcard : P.natDegree + 1 ≤ P.roots.card := by
    calc P.natDegree + 1 = S.card := by
          dsimp [S]
          rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      _ = S.val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card hsub
  have hbound := Polynomial.card_roots' P
  omega

private lemma stirlingPoly_deriv_eval_zero (n : ℕ) (hn : 1 ≤ n) :
    (stirlingPoly n).derivative.eval 0 = (-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [stirlingPoly_succ, stirlingPoly_zero]
  | succ m ih =>
    rw [stirlingPoly_succ (m + 1), derivative_mul, eval_add, eval_mul, eval_mul,
      stirlingPoly_eval_zero (m + 1) (Nat.succ_pos m), mul_zero, zero_add]
    simp only [eval_sub, eval_X, eval_C, zero_sub, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma stirlingPoly_deriv_scaled (n : ℕ) :
    C ((n.factorial : ℚ)⁻¹) * (stirlingPoly n).derivative =
      ∑ m ∈ Finset.Icc 1 n,
        C ((-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((n - m).factorial : ℚ)⁻¹) * stirlingPoly (n - m) := by
  induction n with
  | zero =>
    simp [stirlingPoly_zero]
  | succ n ih =>
    let LHS : ℚ[X] := C (((n + 1).factorial : ℚ)⁻¹) * (stirlingPoly (n + 1)).derivative
    let RHS : ℚ[X] := ∑ m ∈ Finset.Icc 1 (n + 1),
      C ((-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((n + 1 - m).factorial : ℚ)⁻¹) * stirlingPoly (n + 1 - m)
    change LHS = RHS
    suffices hdiff : LHS - RHS = 0 by exact sub_eq_zero.mp hdiff
    apply poly_eq_zero_of_shift_eq
    · rw [sub_comp]
      have hderiv_comp : ∀ P : ℚ[X], P.derivative.comp (X + 1) = (P.comp (X + 1)).derivative := by
        intro P
        rw [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul]
      have hL : LHS.comp (X + 1) - LHS = C ((n.factorial : ℚ)⁻¹) * (stirlingPoly n).derivative := by
        dsimp [LHS]
        rw [mul_comp, C_comp, hderiv_comp, ← mul_sub, ← derivative_sub,
          stirlingPoly_comp_add_one n, derivative_C_mul, ← mul_assoc, ← C_mul]
        congr 1
        apply congrArg C
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp
      have hR : RHS.comp (X + 1) - RHS =
          ∑ m ∈ Finset.Icc 1 n,
            C ((-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((n - m).factorial : ℚ)⁻¹) * stirlingPoly (n - m) := by
        dsimp [RHS]
        rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have htop : (C ((-1 : ℚ) ^ (n + 1 - 1) / ((n + 1 : ℕ) : ℚ) * ((n + 1 - (n + 1)).factorial : ℚ)⁻¹) *
            stirlingPoly (n + 1 - (n + 1))).comp (X + 1) -
            C ((-1 : ℚ) ^ (n + 1 - 1) / ((n + 1 : ℕ) : ℚ) * ((n + 1 - (n + 1)).factorial : ℚ)⁻¹) *
            stirlingPoly (n + 1 - (n + 1)) = 0 := by
          simp [stirlingPoly_zero]
        rw [htop, zero_add]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        have hsub : n + 1 - m = (n - m) + 1 := by omega
        rw [hsub, mul_comp, C_comp, ← mul_sub, stirlingPoly_comp_add_one (n - m), ← mul_assoc, ← C_mul]
        congr 1
        apply congrArg C
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : (((n - m) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp
      have heq : LHS.comp (X + 1) - LHS = RHS.comp (X + 1) - RHS := by
        rw [hL, hR, ih]
      linear_combination heq
    · rw [eval_sub]
      dsimp [LHS, RHS]
      rw [eval_mul, eval_C, stirlingPoly_deriv_eval_zero (n + 1) (Nat.succ_pos n)]
      simp only [Nat.add_sub_cancel]
      rw [eval_finsetSum, Finset.sum_eq_single (n + 1)]
      · simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
          stirlingPoly_zero, eval_C, Nat.add_sub_cancel]
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp
        ring
      · intro m hm hmn
        have hmlt : m < n + 1 := lt_of_le_of_ne (Finset.mem_Icc.mp hm).2 hmn
        rw [eval_mul, stirlingPoly_eval_zero (n + 1 - m) (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) hnot

private noncomputable def intZeroOne (P : ℚ[X]) : ℚ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j / (j + 1 : ℚ)

private lemma intZeroOne_eq_sum_of_le {P : ℚ[X]} {N : ℕ} (hN : P.natDegree ≤ N) :
    intZeroOne P = ∑ j ∈ Finset.range (N + 1), P.coeff j / (j + 1 : ℚ) := by
  unfold intZeroOne
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  have hgt : P.natDegree < j := by simp only [Finset.mem_range] at hj; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div]

private lemma intZeroOne_C_mul (c : ℚ) (P : ℚ[X]) :
    intZeroOne (C c * P) = c * intZeroOne P := by
  have hdeg : (C c * P).natDegree ≤ P.natDegree := by
    calc (C c * P).natDegree ≤ (C c).natDegree + P.natDegree := Polynomial.natDegree_mul_le
      _ = P.natDegree := by simp
  rw [intZeroOne_eq_sum_of_le hdeg, intZeroOne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul]; ring

private lemma intZeroOne_add (P Q : ℚ[X]) :
    intZeroOne (P + Q) = intZeroOne P + intZeroOne Q := by
  let N := max P.natDegree Q.natDegree
  have hPQ : (P + Q).natDegree ≤ N := Polynomial.natDegree_add_le_of_degree_le
    (by exact_mod_cast le_max_left _ _) (by exact_mod_cast le_max_right _ _)
  rw [intZeroOne_eq_sum_of_le hPQ, intZeroOne_eq_sum_of_le (le_max_left _ _),
    intZeroOne_eq_sum_of_le (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_add, add_div]

private lemma intZeroOne_sum {ι : Type*} (S : Finset ι) (f : ι → ℚ[X]) :
    intZeroOne (∑ i ∈ S, f i) = ∑ i ∈ S, intZeroOne (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [intZeroOne]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, intZeroOne_add, ih, Finset.sum_insert hi]

private lemma intZeroOne_deriv (P : ℚ[X]) :
    intZeroOne P.derivative = P.eval 1 - P.eval 0 := by
  have hdeg : P.derivative.natDegree ≤ P.natDegree :=
    (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
  rw [intZeroOne_eq_sum_of_le hdeg]
  have hterm : ∀ j, P.derivative.coeff j / (j + 1 : ℚ) = P.coeff (j + 1) := by
    intro j
    rw [coeff_derivative]
    have hne : (j : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  simp_rw [hterm]
  have htop : P.coeff (P.natDegree + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  conv_lhs => rw [Finset.sum_range_succ, htop, add_zero]
  rw [Polynomial.eval_eq_sum_range, ← Polynomial.coeff_zero_eq_eval_zero, Finset.sum_range_succ']
  simp only [one_pow, mul_one, add_sub_cancel_right]

private lemma intZeroOne_stirlingPoly_zero : intZeroOne (stirlingPoly 0) = 1 := by
  simp [stirlingPoly_zero, intZeroOne]

private lemma intZeroOne_stirlingPoly_eq_g (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℚ) ^ (k - 1) * intZeroOne (stirlingPoly k) / (k.factorial : ℚ) = g k := by
  have hdeg : (stirlingPoly k).natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (C (s k j : ℚ) * X ^ j).natDegree ≤ (C (s k j : ℚ)).natDegree + (X ^ j : ℚ[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j := by simp
      _ ≤ k := by omega
  rw [intZeroOne_eq_sum_of_le hdeg]
  have hsum : (∑ j ∈ Finset.range (k + 1), (stirlingPoly k).coeff j / (j + 1 : ℚ)) =
      ∑ j ∈ Finset.Icc 1 k, (s k j : ℚ) / (j + 1 : ℚ) := by
    simp_rw [stirlingPoly_coeff]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), s_zero_right k (by omega)]
    simp
  rw [hsum]
  unfold g
  have hsign : (-1 : ℚ) ^ (k - 1) = -(-1 : ℚ) ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]
  rw [hsign]

/-- The fundamental Gregory recurrence: `∑_{j=1}^k g j / (k + 1 - j) = 1 / (k + 1)`. -/
private lemma gregory_recurrence (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, g j / ((k + 1 - j : ℕ) : ℚ) = 1 / ((k + 1 : ℕ) : ℚ) := by
  have h := congrArg intZeroOne (stirlingPoly_deriv_scaled (k + 1))
  rw [intZeroOne_C_mul, intZeroOne_deriv, stirlingPoly_eval_one (k + 1) (by omega),
    stirlingPoly_eval_zero (k + 1) (by omega), sub_self, mul_zero, intZeroOne_sum] at h
  simp_rw [intZeroOne_C_mul] at h
  have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at h
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    intZeroOne_stirlingPoly_zero, Nat.add_sub_cancel] at h
  have hreindex : (∑ m ∈ Finset.Icc 1 k,
      (-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((k + 1 - m).factorial : ℚ)⁻¹ *
        intZeroOne (stirlingPoly (k + 1 - m))) =
      (-1 : ℚ) ^ (k + 1) * ∑ j ∈ Finset.Icc 1 k, g j / ((k + 1 - j : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => k + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj
      refine ⟨k + 1 - j, ?_, by simp only [Finset.mem_Icc] at hj; omega⟩
      simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      have hsub : k + 1 - (k + 1 - m) = m := by omega
      rw [hsub, ← intZeroOne_stirlingPoly_eq_g (k + 1 - m) (by omega)]
      have hsign : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1 - m - 1) = (-1 : ℚ) ^ (m - 1) := by
        have h1 : (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ (k + 1 - m - 1) = (-1 : ℚ) ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
          rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
        have hsq : ((-1 : ℚ) ^ (k + 1 - m - 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h2, ← h1]
        calc (-1 : ℚ) ^ (m - 1) * (-1) ^ (k + 1 - m - 1) * (-1) ^ (k + 1 - m - 1)
            = (-1 : ℚ) ^ (m - 1) * ((-1) ^ (k + 1 - m - 1)) ^ 2 := by ring
          _ = (-1 : ℚ) ^ (m - 1) := by rw [hsq, mul_one]
      calc (-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((k + 1 - m).factorial : ℚ)⁻¹ *
              intZeroOne (stirlingPoly (k + 1 - m))
          = ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1 - m - 1)) / (m : ℚ) *
              ((k + 1 - m).factorial : ℚ)⁻¹ * intZeroOne (stirlingPoly (k + 1 - m)) := by
            rw [hsign]
        _ = (-1 : ℚ) ^ (k + 1) *
              ((-1 : ℚ) ^ (k + 1 - m - 1) * intZeroOne (stirlingPoly (k + 1 - m)) /
                ((k + 1 - m).factorial : ℚ) / (m : ℚ)) := by ring
  rw [hreindex] at h
  have hne : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hneg : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k + 1)) := by rw [pow_succ]; ring
  rw [hneg] at h
  have hmul : (-1 : ℚ) ^ (k + 1) *
      ((∑ j ∈ Finset.Icc 1 k, g j / ((k + 1 - j : ℕ) : ℚ)) - 1 / ((k + 1 : ℕ) : ℚ)) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp hmul with hz | hres
  · exact absurd hz hne
  · exact sub_eq_zero.mp hres

/-! ## Section 3: Closed form for `S_n = ∑ k ∈ Icc 1 n, g k * g (n + 2 - k)` -/

private lemma g_one : g 1 = 1 / 2 := by
  have := gregory_recurrence 1 le_rfl
  simpa using this

private lemma g_two : g 2 = 1 / 12 := by
  have h := gregory_recurrence 2 (by decide)
  have hsplit : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hsplit] at h
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), g_one] at h
  norm_num at h
  linarith

private lemma g_three : g 3 = 1 / 24 := by
  have h := gregory_recurrence 3 (by decide)
  have hsplit : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hsplit] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), g_one, g_two] at h
  norm_num at h
  linarith

private lemma X_pow_dvd_of_coeff_zero {P : ℚ[X]} {M : ℕ}
    (h : ∀ k < M, P.coeff k = 0) : X ^ M ∣ P := by
  rw [Polynomial.X_pow_dvd_iff]
  exact h

private lemma sum_gregory_prod (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k) =
      ((n + 3 : ℕ) : ℚ) * g (n + 2) - ((2 * n + 1 : ℕ) : ℚ) / 2 * g (n + 1) := by
  let N := n + 2
  let G : ℚ[X] := ∑ k ∈ Finset.Icc 1 N, C (g k) * X ^ k
  let L : ℚ[X] := ∑ m ∈ Finset.range (N + 1), C (1 / ((m + 1 : ℕ) : ℚ)) * X ^ m
  have hG_coeff : ∀ k ≤ N, G.coeff k = if k = 0 then 0 else g k := by
    intro k hk
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      simp [show 0 ≠ j by omega]
    · simp only [hk0, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) hnot
  have hL_coeff : ∀ m ≤ N, L.coeff m = 1 / ((m + 1 : ℕ) : ℚ) := by
    intro m hm
    simp only [L, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [Ne.symm hbm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hE1 : X ^ (N + 1) ∣ (1 - G) * L - 1 := by
    apply X_pow_dvd_of_coeff_zero
    intro k hk
    rw [coeff_sub]
    cases k with
    | zero =>
      rw [Polynomial.mul_coeff_zero, coeff_sub, coeff_one_zero, hG_coeff 0 (Nat.zero_le _),
        if_pos rfl, sub_zero, hL_coeff 0 (Nat.zero_le _)]
      norm_num
    | succ k =>
      rw [coeff_one, if_neg (Nat.succ_ne_zero k), sub_zero, Polynomial.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (1 - G).coeff i * L.coeff j)]
      rw [Finset.sum_range_succ']
      simp only [coeff_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.sub_zero,
        hG_coeff 0 (Nat.zero_le _), hL_coeff (k + 1) (by omega), zero_sub, one_mul, neg_mul]
      have hrest : (∑ x ∈ Finset.range (k + 1),
          -((G.coeff (x + 1)) * L.coeff (k + 1 - (x + 1)))) =
          -(∑ j ∈ Finset.Icc 1 (k + 1), g j / ((k + 1 + 1 - j : ℕ) : ℚ)) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Icc]; omega
        · intro x₁ _ x₂ _ h; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x hx
          have hxlt : x < k + 1 := Finset.mem_range.mp hx
          have hxle : x + 1 ≤ N := by omega
          rw [hG_coeff (x + 1) hxle, if_neg (Nat.succ_ne_zero x),
            hL_coeff (k + 1 - (x + 1)) (by omega)]
          have hidx : k + 1 - (x + 1) + 1 = k + 1 + 1 - (x + 1) := by omega
          rw [hidx]; ring
      rw [hrest, gregory_recurrence (k + 1) (Nat.succ_pos k)]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
  have hE2 : X ^ (N + 1) ∣ (1 - X) * (L + X * L.derivative) - 1 := by
    have hXL : (X * L).derivative = ∑ m ∈ Finset.range (N + 1), X ^ m := by
      have hmul : X * L = ∑ m ∈ Finset.range (N + 1), C (1 / ((m + 1 : ℕ) : ℚ)) * X ^ (m + 1) := by
        simp only [L, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hmul, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
      have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have h1 : (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ) = 1 := by field_simp
      rw [h1, map_one, one_mul]
    have hgeom : (1 - X : ℚ[X]) * (∑ m ∈ Finset.range (N + 1), X ^ m) = 1 - X ^ (N + 1) := by
      have := geom_sum_mul (X : ℚ[X]) (N + 1)
      linear_combination -this
    have hder : L + X * L.derivative = (X * L).derivative := by
      rw [derivative_mul, derivative_X, one_mul]
    rw [hder, hXL, hgeom]
    exact ⟨-1, by ring⟩
  have hE3 : X ^ (N + 1) ∣ X * ((1 - G) * L.derivative - G.derivative * L) := by
    obtain ⟨A, hA⟩ := hE1
    have hA' : (1 - G) * L = 1 + X ^ (N + 1) * A := by linear_combination hA
    have hd := congrArg Polynomial.derivative hA'
    simp only [derivative_mul, derivative_sub, derivative_one, zero_sub, derivative_add,
      zero_add, derivative_X_pow, Nat.add_sub_cancel] at hd
    refine ⟨C ((N + 1 : ℕ) : ℚ) * A + X * A.derivative, ?_⟩
    calc X * ((1 - G) * L.derivative - G.derivative * L)
        = X * (-G.derivative * L + (1 - G) * L.derivative) := by ring
      _ = X * (C ((N + 1 : ℕ) : ℚ) * X ^ N * A + X ^ (N + 1) * A.derivative) := by rw [hd]
      _ = X ^ (N + 1) * (C ((N + 1 : ℕ) : ℚ) * A + X * A.derivative) := by
          rw [pow_succ]; ring
  have hmain : X ^ (N + 1) ∣ (1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative) := by
    have hcomb : (1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative) =
        -(1 - G) ^ 2 * ((1 - X) * (L + X * L.derivative) - 1) +
        (1 - X) * (1 - G) * ((1 - G) * L - 1) +
        (1 - X) * X * G.derivative * ((1 - G) * L - 1) +
        (1 - X) * (1 - G) * (X * ((1 - G) * L.derivative - G.derivative * L)) := by ring
    rw [hcomb]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_right hE2 _)
      (dvd_mul_of_dvd_right hE1 _))
      (dvd_mul_of_dvd_right hE1 _))
      (dvd_mul_of_dvd_right hE3 _)
  have hcoeff0 : ((1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative)).coeff N = 0 :=
    (Polynomial.X_pow_dvd_iff.mp hmain) N (Nat.lt_succ_self N)
  have hrewrite : (1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative) =
      G ^ 2 - (X * (1 - X) * G.derivative + (1 + X) * G - X) := by ring
  rw [hrewrite, coeff_sub] at hcoeff0
  have heq : (G ^ 2).coeff N = (X * (1 - X) * G.derivative + (1 + X) * G - X).coeff N :=
    sub_eq_zero.mp hcoeff0
  have hlhs : (G ^ 2).coeff N = (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) + g (n + 1) * (1 / 2) := by
    rw [sq, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => G.coeff i * G.coeff j)]
    have hsplit : Finset.range (N + 1) = insert 0 (insert N (insert (n + 1) (Finset.Icc 1 n))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc, N]; omega
    rw [hsplit, Finset.sum_insert (by simp [N]), Finset.sum_insert (by simp [N]),
      Finset.sum_insert (by simp)]
    simp only [hG_coeff 0 (Nat.zero_le _), ↓reduceIte, zero_mul, zero_add,
      Nat.sub_self, mul_zero]
    rw [hG_coeff (n + 1) (by omega), if_neg (Nat.succ_ne_zero n),
      show N - (n + 1) = 1 by omega, hG_coeff 1 (by omega), if_neg one_ne_zero, g_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    rw [hG_coeff k (by omega), if_neg (by omega),
      hG_coeff (N - k) (by omega), if_neg (by omega)]
  have hrhs : (X * (1 - X) * G.derivative + (1 + X) * G - X).coeff N =
      ((n + 3 : ℕ) : ℚ) * g (n + 2) - (n : ℚ) * g (n + 1) := by
    have hrew : X * (1 - X) * G.derivative + (1 + X) * G - X =
        X * G.derivative - X ^ 2 * G.derivative + G + X * G - X := by ring
    rw [hrew]
    dsimp only [N]
    rw [coeff_sub, coeff_add, coeff_add, coeff_sub, coeff_X_mul, coeff_X_pow_mul',
      if_pos (by omega : 2 ≤ n + 2), show n + 2 - 2 = n by omega, coeff_X_mul, coeff_X,
      if_neg (by omega : 1 ≠ n + 2), sub_zero, coeff_derivative, coeff_derivative,
      hG_coeff (n + 2) (by omega), if_neg (by omega),
      hG_coeff (n + 1) (by omega), if_neg (by omega)]
    push_cast
    ring
  rw [hlhs, hrhs] at heq
  push_cast at heq ⊢
  linarith

/-! ## Section 4: Elementary 2-adic divisibility `TwoDiv` -/

private def TwoDiv (k : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd b ∧ x = ((2 : ℤ) ^ k * a : ℚ) / (b : ℚ)

private lemma twoDiv_zero (k : ℕ) : TwoDiv k 0 :=
  ⟨0, 1, odd_one, by simp⟩

private lemma twoDiv_mono {j k : ℕ} (hjk : j ≤ k) {x : ℚ} (hx : TwoDiv k x) : TwoDiv j x := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  refine ⟨(2 : ℤ) ^ (k - j) * a, b, hb, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]

private lemma twoDiv_add {k : ℕ} {x y : ℚ} (hx : TwoDiv k x) (hy : TwoDiv k y) :
    TwoDiv k (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  have h1 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.pos.ne'
  have h2 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.pos.ne'
  push_cast
  field_simp

private lemma twoDiv_neg {k : ℕ} {x : ℚ} (hx : TwoDiv k x) : TwoDiv k (-x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma twoDiv_sub {k : ℕ} {x y : ℚ} (hx : TwoDiv k x) (hy : TwoDiv k y) :
    TwoDiv k (x - y) := by
  rw [sub_eq_add_neg]; exact twoDiv_add hx (twoDiv_neg hy)

private lemma twoDiv_mul {j k : ℕ} {x y : ℚ} (hx : TwoDiv j x) (hy : TwoDiv k y) :
    TwoDiv (j + k) (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma twoDiv_mul_int {k : ℕ} (c : ℤ) {x : ℚ} (hx : TwoDiv k x) :
    TwoDiv k ((c : ℚ) * x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨c * a, b, hb, by push_cast; ring⟩

private lemma twoDiv_sum {ι : Type*} {k : ℕ} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, TwoDiv k (f i)) : TwoDiv k (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using twoDiv_zero k
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact twoDiv_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma exists_pow_two_mul_odd {m : ℕ} (hm : 0 < m) :
    ∃ b : ℕ, Odd b ∧ m = 2 ^ padicValNat 2 m * b := by
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  refine ⟨m / 2 ^ padicValNat 2 m, ?_, (Nat.mul_div_cancel' hdvd).symm⟩
  rw [Nat.odd_iff]
  by_contra hev
  have h2 : 2 ∣ m / 2 ^ padicValNat 2 m := by omega
  have hpow : 2 ^ (padicValNat 2 m + 1) ∣ m := by
    rw [pow_succ]
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, ?_⟩
    have := Nat.mul_div_cancel' hdvd
    rw [hc] at this
    linarith
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le hm.ne').mp hpow
  omega

private lemma padicValNat_two_le_pred {m : ℕ} (hm : 0 < m) : padicValNat 2 m < m := by
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  have hle : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd hm hdvd
  have hlt : padicValNat 2 m < 2 ^ padicValNat 2 m := Nat.lt_two_pow_self
  omega

private lemma twoDiv_two_pow_div_nat {r k m : ℕ} (hm : 0 < m)
    (hle : padicValNat 2 m + k ≤ r) : TwoDiv k ((2 : ℚ) ^ r / (m : ℚ)) := by
  set v := padicValNat 2 m
  obtain ⟨b, hb, hm_eq⟩ := exists_pow_two_mul_odd hm
  change m = 2 ^ v * b at hm_eq
  refine ⟨(2 : ℤ) ^ (r - (v + k)), b, hb, ?_⟩
  have h2ne : (2 : ℚ) ^ v ≠ 0 := by positivity
  have hbne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.pos.ne'
  rw [hm_eq]
  push_cast
  rw [div_eq_div_iff (mul_ne_zero h2ne hbne) hbne]
  have hexp : r = v + k + (r - (v + k)) := by omega
  conv_lhs => rw [hexp, pow_add, pow_add]
  ring

/-! ## Section 5: The `Q(t)` identity and `v_2(r_k) ≥ ⌈k / 2⌉` -/

private def qCoeff (m : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (m + 1),
    ((4 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) * (-1 : ℚ) ^ (m - r) * ((r.choose (m - r) : ℕ) : ℚ)

private lemma qCoeff_zero : qCoeff 0 = 1 := by
  simp [qCoeff]

private lemma neg_X_pow (j : ℕ) : (-X : ℚ[X]) ^ j = C ((-1 : ℚ) ^ j) * X ^ j := by
  rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, map_pow]

private lemma coeff_X_mul_one_sub_X_pow (r m : ℕ) :
    ((X * (1 - X) : ℚ[X]) ^ (r + 1)).coeff (m + 1) =
      if r ≤ m then (-1 : ℚ) ^ (m - r) * (((r + 1).choose (m - r) : ℕ) : ℚ) else 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  by_cases hrm : r ≤ m
  · rw [if_pos hrm, if_pos (by omega : r + 1 ≤ m + 1), show m + 1 - (r + 1) = m - r by omega]
    rw [sub_eq_add_neg, add_comm (1 : ℚ[X]) (-X), add_pow, finsetSum_coeff]
    have hterm : ∀ j, ((-X : ℚ[X]) ^ j * 1 ^ (r + 1 - j) * ((r + 1).choose j : ℚ[X])).coeff (m - r) =
        (-1 : ℚ) ^ j * (((r + 1).choose j : ℕ) : ℚ) * (if m - r = j then 1 else 0) := by
      intro j
      rw [one_pow, mul_one, neg_X_pow, ← Polynomial.C_eq_natCast,
        show C ((-1 : ℚ) ^ j) * X ^ j * C (((r + 1).choose j : ℕ) : ℚ) =
          C ((-1 : ℚ) ^ j * (((r + 1).choose j : ℕ) : ℚ)) * X ^ j by rw [map_mul]; ring,
        coeff_C_mul, coeff_X_pow]
    simp_rw [hterm]
    by_cases hle : m - r ≤ r + 1
    · rw [Finset.sum_eq_single (m - r)]
      · simp
      · intro j _ hjm; simp [Ne.symm hjm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < r + 2 := Finset.mem_range.mp hj
      simp [show m - r ≠ j by omega]
  · rw [if_neg hrm, if_neg (by omega)]

private lemma qCoeff_sub_prev (m : ℕ) :
    (if m = 0 then qCoeff 0 else qCoeff m - qCoeff (m - 1)) = (2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ) := by
  let P : ℚ[X] := ∑ r ∈ Finset.range (m + 1),
    C ((4 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) * (X * (1 - X)) ^ (r + 1)
  have hP_deriv : P.derivative =
      (1 - 2 * X) * ∑ r ∈ Finset.range (m + 1), C ((4 : ℚ) ^ r) * (X * (1 - X)) ^ r := by
    simp only [P, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [derivative_C_mul, derivative_pow, Nat.add_sub_cancel]
    have hd : (X * (1 - X) : ℚ[X]).derivative = 1 - 2 * X := by
      rw [derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_X]
      ring
    rw [hd]
    have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hmul : C ((4 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) * C (((r + 1 : ℕ) : ℚ)) = C ((4 : ℚ) ^ r) := by
      rw [← C_mul]; congr 1; field_simp
    calc C ((4 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) *
            (C ((r + 1 : ℕ) : ℚ) * (X * (1 - X)) ^ r * (1 - 2 * X))
        = (C ((4 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) * C ((r + 1 : ℕ) : ℚ)) *
            (X * (1 - X)) ^ r * (1 - 2 * X) := by ring
      _ = (1 - 2 * X) * (C ((4 : ℚ) ^ r) * (X * (1 - X)) ^ r) := by rw [hmul]; ring
  have hgeom : (1 - 2 * X) * P.derivative = 1 - (C (4 : ℚ) * (X * (1 - X))) ^ (m + 1) := by
    rw [hP_deriv, ← mul_assoc]
    have hsq : (1 - 2 * X : ℚ[X]) * (1 - 2 * X) = 1 - C (4 : ℚ) * (X * (1 - X)) := by
      rw [map_ofNat]; ring
    rw [hsq]
    have hsum : (∑ r ∈ Finset.range (m + 1), C ((4 : ℚ) ^ r) * (X * (1 - X)) ^ r) =
        ∑ r ∈ Finset.range (m + 1), (C (4 : ℚ) * (X * (1 - X))) ^ r := by
      refine Finset.sum_congr rfl fun r _ => by rw [map_pow, ← mul_pow]
    rw [hsum]
    have hg := geom_sum_mul (C (4 : ℚ) * (X * (1 - X))) (m + 1)
    linear_combination -hg
  have hcoeff_deriv : ∀ j ≤ m, P.derivative.coeff j = (2 : ℚ) ^ j := by
    intro j hj
    induction j with
    | zero =>
      have hc := congrArg (fun f : ℚ[X] => f.coeff 0) hgeom
      have hpow0 : ((C (4 : ℚ) * (X * (1 - X))) ^ (m + 1)).coeff 0 = 0 := by
        have hdvd : X ^ (m + 1) ∣ (C (4 : ℚ) * (X * (1 - X))) ^ (m + 1) := by
          rw [mul_pow, mul_pow]
          exact ⟨C (4 : ℚ) ^ (m + 1) * (1 - X) ^ (m + 1), by ring⟩
        exact (Polynomial.X_pow_dvd_iff.mp hdvd) 0 (Nat.succ_pos m)
      rw [sub_mul, one_mul, coeff_sub, coeff_sub, coeff_one_zero, hpow0, sub_zero,
        show (2 * X * P.derivative : ℚ[X]) = X * (2 * P.derivative) by ring,
        coeff_X_mul_zero, sub_zero] at hc
      simpa using hc
    | succ j ih =>
      have hc := congrArg (fun f : ℚ[X] => f.coeff (j + 1)) hgeom
      have hpow0 : ((C (4 : ℚ) * (X * (1 - X))) ^ (m + 1)).coeff (j + 1) = 0 := by
        have hdvd : X ^ (m + 1) ∣ (C (4 : ℚ) * (X * (1 - X))) ^ (m + 1) := by
          rw [mul_pow, mul_pow]
          exact ⟨C (4 : ℚ) ^ (m + 1) * (1 - X) ^ (m + 1), by ring⟩
        exact (Polynomial.X_pow_dvd_iff.mp hdvd) (j + 1) (by omega)
      rw [sub_mul, one_mul, coeff_sub, coeff_sub, coeff_one, if_neg (Nat.succ_ne_zero j),
        hpow0, sub_zero,
        show (2 * X * P.derivative : ℚ[X]) = C (2 : ℚ) * (X * P.derivative) by
          rw [map_ofNat]; ring,
        coeff_C_mul, coeff_X_mul, ih (by omega)] at hc
      rw [pow_succ']
      linarith
  have hP_coeff : P.coeff (m + 1) = (2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ) := by
    have h1 := hcoeff_deriv m le_rfl
    rw [coeff_derivative] at h1
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [eq_div_iff hm1]
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hP_expand : P.coeff (m + 1) = if m = 0 then qCoeff 0 else qCoeff m - qCoeff (m - 1) := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_mul_one_sub_X_pow]
    cases m with
    | zero =>
      simp [qCoeff_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, qCoeff]
      rw [Finset.sum_range_succ (n := m + 1), if_pos le_rfl]
      rw [Finset.sum_range_succ (n := m + 1), add_sub_right_comm]
      have htop : (4 : ℚ) ^ (m + 1) / ((m + 1 + 1 : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (m + 1 - (m + 1)) * (((m + 1 + 1).choose (m + 1 - (m + 1)) : ℕ) : ℚ)) =
          (4 : ℚ) ^ (m + 1) / ((m + 1 + 1 : ℕ) : ℚ) * (-1 : ℚ) ^ (m + 1 - (m + 1)) *
            (((m + 1).choose (m + 1 - (m + 1)) : ℕ) : ℚ) := by simp
      rw [htop]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [if_pos (by omega : r ≤ m + 1)]
      have hsub : m + 1 - r = (m - r) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ]
      push_cast
      rw [pow_succ]
      ring
  rw [← hP_expand, hP_coeff]

private lemma qCoeff_twoDiv (m : ℕ) (_hm : 1 ≤ m) : TwoDiv ((m + 1) / 2) (qCoeff m) := by
  unfold qCoeff
  refine twoDiv_sum _ _ fun r hr => ?_
  by_cases hle : m - r ≤ r
  · have hrm : (m + 1) / 2 ≤ r := by omega
    have h4 : (4 : ℚ) ^ r = (2 : ℚ) ^ (2 * r) := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hv : padicValNat 2 (r + 1) ≤ r := by
      have := padicValNat_two_le_pred (show 0 < r + 1 by omega); omega
    have hbound : padicValNat 2 (r + 1) + (m + 1) / 2 ≤ 2 * r := by omega
    have hbase : TwoDiv ((m + 1) / 2) ((2 : ℚ) ^ (2 * r) / ((r + 1 : ℕ) : ℚ)) :=
      twoDiv_two_pow_div_nat (show 0 < r + 1 by omega) hbound
    have hmul := twoDiv_mul_int ((-1 : ℤ) ^ (m - r) * (r.choose (m - r) : ℤ)) hbase
    convert hmul using 1
    push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    exact twoDiv_zero _

private def uSeq (k : ℕ) : ℚ :=
  if k = 0 then -1 else (2 : ℚ) ^ k * g k

private def rSeq (k : ℕ) : ℚ :=
  if k = 0 then 0 else uSeq k - uSeq (k - 1)

private lemma uSeq_zero : uSeq 0 = -1 := rfl

private lemma uSeq_conv (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range k, ((2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) * uSeq (k - m) =
      (2 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) := by
  have hrec := gregory_recurrence k hk
  have hmul := congrArg (fun x : ℚ => (2 : ℚ) ^ k * x) hrec
  rw [Finset.mul_sum] at hmul
  rw [show (2 : ℚ) ^ k * (1 / ((k + 1 : ℕ) : ℚ)) = (2 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) by ring] at hmul
  rw [← hmul]
  refine Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
  · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_range] at hm₁ hm₂; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    have hpos : k - m ≠ 0 := by omega
    simp only [uSeq, hpos, ↓reduceIte, show k + 1 - (k - m) = m + 1 by omega]
    have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ m * (2 : ℚ) ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow]; ring

private lemma rSeq_recurrence (k : ℕ) (hk : 1 ≤ k) :
    rSeq k = qCoeff k - ∑ m ∈ Finset.Ico 1 k, qCoeff m * rSeq (k - m) := by
  have hzero : ∑ m ∈ Finset.range (k + 1), ((2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) * (-uSeq (k - m)) = 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self, uSeq_zero, neg_neg, mul_one]
    have hneg : (∑ m ∈ Finset.range k, ((2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) * (-uSeq (k - m))) =
        -(∑ m ∈ Finset.range k, ((2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) * uSeq (k - m)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hneg, uSeq_conv k hk, neg_add_cancel]
  have hsum : (∑ m ∈ Finset.range (k + 1), ((2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) * (-uSeq (k - m))) =
      qCoeff k - (∑ m ∈ Finset.range k, qCoeff m * rSeq (k - m)) := by
    have h1 : ∀ m ∈ Finset.range (k + 1),
        ((2 : ℚ) ^ m / ((m + 1 : ℕ) : ℚ)) * (-uSeq (k - m)) =
        qCoeff m * (-uSeq (k - m)) - (if m = 0 then 0 else qCoeff (m - 1) * (-uSeq (k - m))) := by
      intro m _
      rw [← qCoeff_sub_prev m]
      split_ifs with h0
      · subst h0; ring
      · ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have h2 : (∑ m ∈ Finset.range (k + 1), if m = 0 then (0 : ℚ) else qCoeff (m - 1) * (-uSeq (k - m))) =
        ∑ m ∈ Finset.range k, qCoeff m * (-uSeq (k - (m + 1))) := by
      rw [Finset.sum_range_succ']
      simp
    rw [h2, Finset.sum_range_succ, Nat.sub_self, uSeq_zero, neg_neg, mul_one]
    have h3 : (∑ m ∈ Finset.range k, qCoeff m * (-uSeq (k - m))) -
        (∑ m ∈ Finset.range k, qCoeff m * (-uSeq (k - (m + 1)))) =
        -(∑ m ∈ Finset.range k, qCoeff m * rSeq (k - m)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hr : rSeq (k - m) = uSeq (k - m) - uSeq (k - (m + 1)) := by
        simp only [rSeq, show k - m ≠ 0 by omega, ↓reduceIte, show k - m - 1 = k - (m + 1) by omega]
      rw [hr]; ring
    linarith
  rw [hsum] at hzero
  have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), qCoeff_zero, one_mul, Nat.sub_zero] at hzero
  linarith

private lemma rSeq_twoDiv (k : ℕ) (hk : 1 ≤ k) : TwoDiv ((k + 1) / 2) (rSeq k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [rSeq_recurrence k hk]
    refine twoDiv_sub (qCoeff_twoDiv k hk) (twoDiv_sum _ _ fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hq := qCoeff_twoDiv m hm1
    have hr := ih (k - m) (by omega) (by omega)
    exact twoDiv_mono (by omega : (k + 1) / 2 ≤ (m + 1) / 2 + (k - m + 1) / 2) (twoDiv_mul hq hr)

private lemma uSeq_eq_neg_one_add_sum (k : ℕ) :
    uSeq k = -1 + ∑ j ∈ Finset.Icc 1 k, rSeq j := by
  induction k with
  | zero => simp [uSeq_zero]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hr : rSeq (k + 1) = uSeq (k + 1) - uSeq k := by
      simp [rSeq]
    rw [hsplit, Finset.sum_insert (by simp), hr]
    linarith

private lemma uSeq_two_unit (k : ℕ) :
    ∃ (a : ℤ) (b : ℕ), Odd a.natAbs ∧ Odd b ∧ uSeq k = (a : ℚ) / (b : ℚ) := by
  have hsum : TwoDiv 1 (∑ j ∈ Finset.Icc 1 k, rSeq j) := by
    refine twoDiv_sum _ _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact twoDiv_mono (by omega : 1 ≤ (j + 1) / 2) (rSeq_twoDiv j hj1)
  obtain ⟨a, b, hb, hbeq⟩ := hsum
  refine ⟨2 * a - (b : ℤ), b, ?_, hb, ?_⟩
  · rw [Nat.odd_iff]
    have hbo := Nat.odd_iff.mp hb
    have hmod : (2 * a - (b : ℤ)) % 2 = 1 := by omega
    have habs : ((2 * a - (b : ℤ)).natAbs : ℤ) % 2 = 1 := by
      rcases Int.natAbs_eq (2 * a - (b : ℤ)) with h | h <;> omega
    omega
  · rw [uSeq_eq_neg_one_add_sum, hbeq]
    have hbne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.pos.ne'
    push_cast
    field_simp
    ring

/-! ## Section 6: Exact 2-adic valuation lower bound for `a n` and final assembly -/

private lemma le_padicValNat_den_of_repr {x : ℚ} {a : ℤ} {b j m : ℕ}
    (ha : Odd a.natAbs) (hb : Odd b) (hjm : j < m)
    (hx : x = ((2 : ℤ) ^ j * a : ℚ) / ((2 : ℤ) ^ m * (b : ℤ) : ℚ)) :
    m - j ≤ padicValNat 2 x.den := by
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.pos.ne'
  have hd' : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hcross : (x.num : ℚ) * ((2 : ℚ) ^ m * (b : ℚ)) = ((2 : ℚ) ^ j * (a : ℚ)) * (x.den : ℚ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = ((2 : ℚ) ^ j * (a : ℚ)) / ((2 : ℚ) ^ m * (b : ℚ)) := by
      rw [Rat.num_div_den]; simpa using hx
    rwa [div_eq_div_iff hd' (mul_ne_zero h2m hb')] at h1
  have hcross_int : x.num * ((2 : ℤ) ^ m * (b : ℤ)) = ((2 : ℤ) ^ j * a) * (x.den : ℤ) := by
    exact_mod_cast hcross
  have hcancel : x.num * (2 : ℤ) ^ (m - j) * (b : ℤ) = a * (x.den : ℤ) := by
    have h2j : (2 : ℤ) ^ j ≠ 0 := by positivity
    apply mul_left_cancel₀ h2j
    calc (2 : ℤ) ^ j * (x.num * (2 : ℤ) ^ (m - j) * (b : ℤ))
        = x.num * ((2 : ℤ) ^ (j + (m - j)) * (b : ℤ)) := by rw [pow_add]; ring
      _ = x.num * ((2 : ℤ) ^ m * (b : ℤ)) := by rw [Nat.add_sub_cancel' (by omega)]
      _ = ((2 : ℤ) ^ j * a) * (x.den : ℤ) := hcross_int
      _ = (2 : ℤ) ^ j * (a * (x.den : ℤ)) := by ring
  have habs := congrArg Int.natAbs hcancel
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 from rfl] at habs
  have hdvd : 2 ^ (m - j) ∣ a.natAbs * x.den := by
    rw [← habs]
    exact ⟨x.num.natAbs * b, by ring⟩
  have hcop : Nat.Coprime (2 ^ (m - j)) a.natAbs :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.odd_iff.mp ha; omega).pow_left _
  have hdvd_den : 2 ^ (m - j) ∣ x.den := hcop.dvd_of_dvd_mul_left hdvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le x.den_nz).mp hdvd_den

private lemma mul_lt_two_pow_add_two (n : ℕ) (hn : 3 ≤ n) :
    (n + 3) * (n - 2) < 2 ^ (n + 2) := by
  by_cases h3 : n = 3
  · subst h3; decide
  have hn4 : 4 ≤ n := by omega
  clear hn h3
  induction n, hn4 using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have hstep : (j + 4 + 1 + 3) * (j + 4 + 1 - 2) ≤ 2 * ((j + 4 + 3) * (j + 4 - 2)) := by
      have h1 : j + 4 + 1 - 2 = j + 3 := by omega
      have h2 : j + 4 - 2 = j + 2 := by omega
      rw [h1, h2]
      nlinarith
    omega

private lemma padicValNat_sub_two_lt_half (n : ℕ) (hn : 3 ≤ n) :
    padicValNat 2 (n - 2) + 1 ≤ (n + 3) / 2 := by
  have hdvd : 2 ^ padicValNat 2 (n - 2) ∣ n - 2 := pow_padicValNat_dvd
  have hle : 2 ^ padicValNat 2 (n - 2) ≤ n - 2 := Nat.le_of_dvd (by omega) hdvd
  suffices hlt : n - 2 < 2 ^ ((n + 3) / 2) by
    by_contra hge
    push Not at hge
    have hpow : 2 ^ ((n + 3) / 2) ≤ 2 ^ padicValNat 2 (n - 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have haux : ∀ k : ℕ, 1 ≤ k → k < 2 ^ ((k + 5) / 2) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk4 : k < 6
      · interval_cases k <;> decide
      · have hk2 : k - 2 < 2 ^ ((k - 2 + 5) / 2) := ih (k - 2) (by omega) (by omega)
        have hdiv : (k + 5) / 2 = (k - 2 + 5) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        omega
  have := haux (n - 2) (by omega)
  rwa [show n - 2 + 5 = n + 3 by omega] at this

private lemma a_one : a 1 = 24 := by
  unfold a
  simp only [one_ne_zero, ↓reduceIte, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
  rw [show 1 + 2 - 1 = 2 by rfl, g_one, g_two]
  norm_num

private lemma a_two : a 2 = 54 := by
  unfold a
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [show 2 + 2 - 1 = 3 by rfl, show 2 + 2 - 2 = 2 by rfl, g_one, g_two, g_three]
  norm_num

private lemma odd_natAbs_sub_two_mul {rA uB m uA rB : ℤ}
    (hm : Odd m.natAbs) (hu : Odd uA.natAbs) (hr : Odd rB.natAbs) :
    Odd (2 * rA * uB - m * uA * rB).natAbs := by
  set z : ℤ := m * uA * rB
  have hodd_prod : Odd z.natAbs := by
    dsimp [z]
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact (hm.mul hu).mul hr
  have hmod1 : z % 2 = 1 := by
    have hp : (z.natAbs : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hodd_prod
    rcases Int.natAbs_eq z with h | h <;> omega
  set w : ℤ := 2 * rA * uB - z
  have hmod2 : w % 2 = 1 := by
    have hw : w = 2 * (rA * uB) - z := by dsimp [w]; ring
    omega
  rw [Nat.odd_iff]
  have habs : (w.natAbs : ℤ) % 2 = 1 := by
    rcases Int.natAbs_eq w with h | h <;> omega
  exact_mod_cast habs

private lemma bound_ge_three {n : ℕ} (hn : 3 ≤ n) :
    n + 2 ≤ 2 ^ (padicValNat 2 (a n) + 1) - 1 := by
  set v := padicValNat 2 (n - 2)
  obtain ⟨m, hm_odd, hm_eq⟩ := exists_pow_two_mul_odd (show 0 < n - 2 by omega)
  change n - 2 = 2 ^ v * m at hm_eq
  obtain ⟨uA, uB, huA, huB, hu_eq⟩ := uSeq_two_unit (n + 1)
  have hr_div : TwoDiv (v + 1) (((n + 3 : ℕ) : ℚ) * rSeq (n + 2)) := by
    have hr := twoDiv_mono (padicValNat_sub_two_lt_half n hn) (rSeq_twoDiv (n + 2) (by omega))
    simpa using twoDiv_mul_int ((n + 3 : ℕ) : ℤ) hr
  obtain ⟨rA, rB, hrB, hr_eq⟩ := hr_div
  have hSn_scaled : (2 : ℚ) ^ (n + 2) * (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) =
      ((n + 3 : ℕ) : ℚ) * rSeq (n + 2) - ((n - 2 : ℕ) : ℚ) * uSeq (n + 1) := by
    rw [sum_gregory_prod n (by omega)]
    simp only [rSeq, Nat.succ_ne_zero, ↓reduceIte, uSeq]
    have hpow : (2 : ℚ) ^ (n + 2) = 2 * (2 : ℚ) ^ (n + 1) := by rw [pow_succ']
    have hsub : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub]
    push_cast
    rw [hpow]
    ring
  set A : ℤ := 2 * rA * (uB : ℤ) - (m : ℤ) * uA * (rB : ℤ)
  set B : ℕ := rB * uB
  have hB_odd : Odd B := hrB.mul huB
  have hA_odd : Odd A.natAbs := odd_natAbs_sub_two_mul
    (by simpa using hm_odd) huA (by simpa using hrB)
  have hSn_repr : (2 : ℚ) ^ (n + 2) * (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) =
      ((2 : ℤ) ^ v * A : ℚ) / (B : ℚ) := by
    rw [hSn_scaled, hr_eq, hu_eq, hm_eq]
    have hrB' : (rB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hrB.pos.ne'
    have huB' : (uB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr huB.pos.ne'
    dsimp [A, B]
    push_cast
    rw [pow_succ]
    field_simp
  obtain ⟨w, hw_odd, hw_eq⟩ := exists_pow_two_mul_odd (show 0 < n + 1 by omega)
  let c : ℚ := 2 * (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) / ((n + 1 : ℕ) : ℚ)
  have hc_repr : c = ((2 : ℤ) ^ v * A : ℚ) /
      ((2 : ℤ) ^ (n + 1 + padicValNat 2 (n + 1)) * ((w * B : ℕ) : ℤ) : ℚ) := by
    dsimp [c]
    have hS : (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) =
        (((2 : ℤ) ^ v * A : ℚ) / (B : ℚ)) / (2 : ℚ) ^ (n + 2) := by
      rw [← hSn_repr]
      have h2ne : (2 : ℚ) ^ (n + 2) ≠ 0 := by positivity
      field_simp
    conv_lhs => rw [hS, hw_eq]
    have hB' : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_odd.pos.ne'
    have hw' : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw_odd.pos.ne'
    push_cast
    rw [pow_add (2 : ℚ) (n + 1), pow_add (2 : ℚ) n 2, pow_succ (2 : ℚ) n]
    field_simp
  have hv_le : v ≤ n + 2 := by
    have := padicValNat_sub_two_lt_half n hn
    omega
  have hv_lt : v < n + 1 + padicValNat 2 (n + 1) := by
    have := padicValNat_sub_two_lt_half n hn
    omega
  have hval : n + 1 + padicValNat 2 (n + 1) - v ≤ padicValNat 2 c.den :=
    le_padicValNat_den_of_repr hA_odd (hw_odd.mul hB_odd) hv_lt hc_repr
  have ha_eq : a n = c.den := by
    unfold a
    simp [c, show n ≠ 0 by omega, Nat.cast_add, Nat.cast_one]
  rw [ha_eq]
  have hpow_le : 2 ^ (n + 2 - v) ≤ 2 ^ (padicValNat 2 c.den + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2v : 2 ^ v ≤ n - 2 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hmul_lt : (n + 3) * 2 ^ v < 2 ^ (n + 2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (n + 3) h2v) (mul_lt_two_pow_add_two n hn)
  have hle_pow : n + 3 ≤ 2 ^ (n + 2 - v) := by
    by_contra hgt
    push Not at hgt
    have h1 : 2 ^ (n + 2 - v) * 2 ^ v < (n + 3) * 2 ^ v :=
      Nat.mul_lt_mul_of_pos_right hgt (by positivity)
    have hsub : n + 2 - v + v = n + 2 := by omega
    rw [← pow_add, hsub] at h1
    omega
  omega

end OMA.Sol_oeis_a332541_R2_H2

theorem OMA.solution : OMA.R_oeis_a332541_R2.H2 := by
  intro n q hn hq _ hdvd
  have hq_le : q ≤ n + 2 := OMA.Sol_oeis_a332541_R2_H2.prime_dvd_a_le hn hq hdvd
  by_cases h1 : n = 1
  · subst h1
    rw [OMA.Sol_oeis_a332541_R2_H2.a_one] at hdvd ⊢
    have hv : padicValNat 2 24 = 3 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
    rw [hv]; omega
  by_cases h2 : n = 2
  · subst h2
    rw [OMA.Sol_oeis_a332541_R2_H2.a_two] at hdvd ⊢
    have hq_le3 : q ≤ 3 := by
      have hdvd' : q ∣ 2 * 3 ^ 3 := by simpa using hdvd
      rcases hq.dvd_mul.mp hdvd' with hq2 | hq3
      · exact (Nat.le_of_dvd (by decide) hq2).trans (by decide)
      · exact Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow hq3)
    have hv : padicValNat 2 54 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show (54 : ℕ) = 2 ^ 1 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
    rw [hv]; omega
  exact hq_le.trans (OMA.Sol_oeis_a332541_R2_H2.bound_ge_three (by omega))
