import OMAStatements.S_mo_380801

/-!
# Disproof of MathOverflow 380801

We refute `OMA.S_mo_380801.main` by choosing `ω = 1`, `p = 2`, and a sequence `c : ℤ → ℂ`
supported on pairwise disjoint positive dyadic blocks `[4^s, 2 * 4^s)` (`s ≥ 1`) whose entries
are `± 1 / s` given by Rudin–Shapiro signs, while `c n = 0` elsewhere.

* The trigonometric polynomials `φ m t = ∑ k ∈ range (m + 1), c k * char (-k) t` lie in
  `L²([0, 1])`, have `coeff (φ m) n = c n` for `0 ≤ n ≤ m` and `0` otherwise, and therefore
  converge uniformly in Fourier coefficients to `c`.
* For `ω = 1`, `cauchyT 1 (φ m) z = ∑ k ∈ range (m + 1), c k * z^k` on `‖z‖ < 1` (converging
  compactly to `∑' k, c k * z^k`), and `cauchyT 1 (φ m) z = 0` on `1 < ‖z‖`.
* Pairing against the shifted Rudin–Shapiro polynomials gives `4^s / s ≤ 2 * 2^s * ∫ ‖h‖ ∂ν`
  for any representing measure `h dν`, contradicting `2^s / s → ∞`.
-/

namespace OMA.P_mo_380801

open MeasureTheory Filter Topology OMA.S_mo_380801

section Helpers

private lemma char_eq (n : ℤ) (t : ℝ) :
    char n t = Complex.exp ((↑(-(2 * Real.pi * (n : ℝ) * t)) : ℂ) * Complex.I) := by
  simp only [char]
  congr 1
  push_cast
  ring

private lemma norm_char (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  rw [char_eq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma char_add (m n : ℤ) (t : ℝ) : char (m + n) t = char m t * char n t := by
  simp only [char, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma char_pow (n : ℤ) (k : ℕ) (t : ℝ) : (char n t) ^ k = char ((k : ℤ) * n) t := by
  induction k with
  | zero => simp [char]
  | succ k ih =>
    rw [pow_succ, ih, ← char_add]
    congr 1
    push_cast
    ring

private lemma continuous_char (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

private lemma intervalIntegral_char (n : ℤ) :
    ∫ t in (0 : ℝ)..1, char n t = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp [char]
  · set a : ℂ := -(2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I)
    have ha : a ≠ 0 := by
      simp only [a, neg_ne_zero, mul_ne_zero_iff]
      refine ⟨⟨⟨OfNat.ofNat_ne_zero 2, ?_⟩, ?_⟩, Complex.I_ne_zero⟩
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a) (char n t) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      have hexp := (hlin.cexp).div_const a
      have hval : Complex.exp (a * (t : ℂ)) * a / a = char n t := by
        rw [mul_div_cancel_right₀ _ ha]
        simp only [char, a]
        congr 1
        ring
      rw [hval] at hexp
      exact hexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_char n).intervalIntegrable 0 1)]
    have h1 : Complex.exp (a * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : a * ((1 : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [a]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    have h0 : Complex.exp (a * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

/-- Rudin–Shapiro `(P, Q)` sign pair on `[0, 2^r)`. -/
private def rsPQ : ℕ → ℕ → ℤ × ℤ
  | 0, k => if k = 0 then (1, 1) else (0, 0)
  | r + 1, k =>
    let p := (rsPQ r k).1
    let q := if 2 ^ r ≤ k then (rsPQ r (k - 2 ^ r)).2 else 0
    (p + q, p - q)

private def rsP (r k : ℕ) : ℤ := (rsPQ r k).1
private def rsQ (r k : ℕ) : ℤ := (rsPQ r k).2

private lemma rsP_succ (r k : ℕ) :
    rsP (r + 1) k = rsP r k + if 2 ^ r ≤ k then rsQ r (k - 2 ^ r) else 0 := rfl

private lemma rsQ_succ (r k : ℕ) :
    rsQ (r + 1) k = rsP r k - if 2 ^ r ≤ k then rsQ r (k - 2 ^ r) else 0 := rfl

private lemma rs_support_and_sq (r : ℕ) :
    (∀ k ≥ 2 ^ r, rsP r k = 0 ∧ rsQ r k = 0) ∧
    (∀ k < 2 ^ r, rsP r k ^ 2 = 1 ∧ rsQ r k ^ 2 = 1) := by
  induction r with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hne : k ≠ 0 := by omega
      simp [rsP, rsQ, rsPQ, hne]
    · have hk0 : k = 0 := by omega
      simp [rsP, rsQ, rsPQ, hk0]
  | succ r ih =>
    rcases ih with ⟨hzero, hsq⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [pow_succ'] at hk
      have hk1 : 2 ^ r ≤ k := by omega
      have hk2 : 2 ^ r ≤ k - 2 ^ r := by omega
      rw [rsP_succ, rsQ_succ, if_pos hk1, (hzero k hk1).1, (hzero (k - 2 ^ r) hk2).2]
      simp
    · rw [pow_succ'] at hk
      by_cases hlt : k < 2 ^ r
      · have hnot : ¬ (2 ^ r ≤ k) := by omega
        rw [rsP_succ, rsQ_succ, if_neg hnot, add_zero, sub_zero]
        exact ⟨(hsq k hlt).1, (hsq k hlt).1⟩
      · have hk1 : 2 ^ r ≤ k := by omega
        have hk2 : k - 2 ^ r < 2 ^ r := by omega
        rw [rsP_succ, rsQ_succ, if_pos hk1, (hzero k hk1).1, zero_add, zero_sub, neg_sq]
        exact ⟨(hsq (k - 2 ^ r) hk2).2, (hsq (k - 2 ^ r) hk2).2⟩

private noncomputable def polyP (r : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ r), (rsP r k : ℂ) * char (k : ℤ) t

private noncomputable def polyQ (r : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ r), (rsQ r k : ℂ) * char (k : ℤ) t

private lemma poly_step (r : ℕ) (t : ℝ) :
    polyP (r + 1) t = polyP r t + char (2 ^ r : ℤ) t * polyQ r t ∧
    polyQ (r + 1) t = polyP r t - char (2 ^ r : ℤ) t * polyQ r t := by
  have hzero := (rs_support_and_sq r).1
  have hsumP : polyP (r + 1) t = polyP r t + char (2 ^ r : ℤ) t * polyQ r t := by
    unfold polyP polyQ
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range (2 ^ r), (rsP (r + 1) k : ℂ) * char (k : ℤ) t =
        ∑ k ∈ Finset.range (2 ^ r), (rsP r k : ℂ) * char (k : ℤ) t := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hnot : ¬ (2 ^ r ≤ k) := by
        rw [Finset.mem_range] at hk
        omega
      rw [rsP_succ, if_neg hnot, add_zero]
    have h2 : ∑ j ∈ Finset.range (2 ^ r), (rsP (r + 1) (2 ^ r + j) : ℂ) * char ((2 ^ r + j : ℕ) : ℤ) t =
        char (2 ^ r : ℤ) t * ∑ j ∈ Finset.range (2 ^ r), (rsQ r j : ℂ) * char (j : ℤ) t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge : 2 ^ r ≤ 2 ^ r + j := Nat.le_add_right _ _
      rw [rsP_succ, if_pos hge, Nat.add_sub_cancel_left, (hzero (2 ^ r + j) hge).1, zero_add]
      rw [show ((2 ^ r + j : ℕ) : ℤ) = (2 ^ r : ℤ) + (j : ℤ) by push_cast; ring, char_add]
      ring
    rw [h1, h2]
  have hsumQ : polyQ (r + 1) t = polyP r t - char (2 ^ r : ℤ) t * polyQ r t := by
    unfold polyP polyQ
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range (2 ^ r), (rsQ (r + 1) k : ℂ) * char (k : ℤ) t =
        ∑ k ∈ Finset.range (2 ^ r), (rsP r k : ℂ) * char (k : ℤ) t := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hnot : ¬ (2 ^ r ≤ k) := by
        rw [Finset.mem_range] at hk
        omega
      rw [rsQ_succ, if_neg hnot, sub_zero]
    have h2 : ∑ j ∈ Finset.range (2 ^ r), (rsQ (r + 1) (2 ^ r + j) : ℂ) * char ((2 ^ r + j : ℕ) : ℤ) t =
        -(char (2 ^ r : ℤ) t * ∑ j ∈ Finset.range (2 ^ r), (rsQ r j : ℂ) * char (j : ℤ) t) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge : 2 ^ r ≤ 2 ^ r + j := Nat.le_add_right _ _
      rw [rsQ_succ, if_pos hge, Nat.add_sub_cancel_left, (hzero (2 ^ r + j) hge).1, zero_sub]
      rw [show ((2 ^ r + j : ℕ) : ℤ) = (2 ^ r : ℤ) + (j : ℤ) by push_cast; ring, char_add]
      push_cast
      ring
    rw [h1, h2, sub_eq_add_neg]
  exact ⟨hsumP, hsumQ⟩

private lemma poly_norm_sq_sum (r : ℕ) (t : ℝ) :
    ‖polyP r t‖ ^ 2 + ‖polyQ r t‖ ^ 2 = (2 : ℝ) ^ (r + 1) := by
  induction r with
  | zero =>
    simp [polyP, polyQ, rsP, rsQ, rsPQ, char]
    norm_num
  | succ r ih =>
    rcases poly_step r t with ⟨hP, hQ⟩
    rw [hP, hQ]
    have hpar : ‖polyP r t + char (2 ^ r : ℤ) t * polyQ r t‖ ^ 2 +
        ‖polyP r t - char (2 ^ r : ℤ) t * polyQ r t‖ ^ 2 =
        2 * (‖polyP r t‖ ^ 2 + ‖char (2 ^ r : ℤ) t * polyQ r t‖ ^ 2) := by
      have hadd := norm_add_sq_real (polyP r t) (char (2 ^ r : ℤ) t * polyQ r t)
      have hsub := norm_sub_sq_real (polyP r t) (char (2 ^ r : ℤ) t * polyQ r t)
      linarith
    rw [hpar, norm_mul, norm_char, one_mul, ih]
    ring

private lemma norm_polyP_le (s : ℕ) (t : ℝ) :
    ‖polyP (2 * s) t‖ ≤ 2 * (2 : ℝ) ^ s := by
  have hsq : ‖polyP (2 * s) t‖ ^ 2 ≤ (2 * (2 : ℝ) ^ s) ^ 2 := by
    have h1 : ‖polyP (2 * s) t‖ ^ 2 ≤ ‖polyP (2 * s) t‖ ^ 2 + ‖polyQ (2 * s) t‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    rw [poly_norm_sq_sum] at h1
    have hpow : (2 : ℝ) ^ (2 * s + 1) = 2 * ((2 : ℝ) ^ s) ^ 2 := by
      rw [pow_add, pow_one, mul_comm 2 s, pow_mul]
      ring
    nlinarith [sq_nonneg ((2 : ℝ) ^ s)]
  nlinarith [norm_nonneg (polyP (2 * s) t), show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ s by positivity]

/-- Counterexample Fourier sequence `cSeq`: nonzero only on disjoint blocks `[4^s, 2 * 4^s)`
for `s ≥ 1`, where `cSeq (4^s + k) = rsP (2*s) k / s`. -/
private noncomputable def cSeq (n : ℤ) : ℂ :=
  if 0 < n then
    ∑ s ∈ Finset.Icc 1 n.toNat,
      if 4 ^ s ≤ n.toNat ∧ n.toNat < 2 * 4 ^ s then
        (rsP (2 * s) (n.toNat - 4 ^ s) : ℂ) / (s : ℂ)
      else 0
  else 0

private lemma cSeq_nonpos {n : ℤ} (hn : n ≤ 0) : cSeq n = 0 := by
  simp [cSeq, not_lt.mpr hn]

private lemma cSeq_block {s k : ℕ} (hs : 1 ≤ s) (hk : k < 4 ^ s) :
    cSeq ((4 ^ s + k : ℕ) : ℤ) = (rsP (2 * s) k : ℂ) / (s : ℂ) := by
  have hpos : (0 : ℤ) < (4 ^ s + k : ℕ) := by
    have hpow : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by norm_num)
    omega
  rw [cSeq, if_pos hpos, Int.toNat_natCast]
  have hs_mem : s ∈ Finset.Icc 1 (4 ^ s + k) := by
    rw [Finset.mem_Icc]
    have hs4 : s ≤ 4 ^ s := Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
    omega
  rw [Finset.sum_eq_single_of_mem s hs_mem]
  · rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
  · intro s' hs' hne
    rw [Finset.mem_Icc] at hs'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbound : 2 * 4 ^ s' ≤ 4 ^ s := by
        calc
          2 * 4 ^ s' ≤ 4 * 4 ^ s' := by omega
          _ = 4 ^ (s' + 1) := by rw [pow_succ']
          _ ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hlt
      rw [if_neg (by omega)]
    · have hbound : 2 * 4 ^ s ≤ 4 ^ s' := by
        calc
          2 * 4 ^ s ≤ 4 * 4 ^ s := by omega
          _ = 4 ^ (s + 1) := by rw [pow_succ']
          _ ≤ 4 ^ s' := Nat.pow_le_pow_right (by norm_num) hgt
      rw [if_neg (by omega)]

private lemma norm_cSeq_le_of_ge {S : ℕ} (hS : 1 ≤ S) {n : ℤ} (hn : ((4 ^ S : ℕ) : ℤ) ≤ n) :
    ‖cSeq n‖ ≤ 1 / (S : ℝ) := by
  have hpow : 1 ≤ 4 ^ S := Nat.one_le_pow S 4 (by norm_num)
  have hnpos : 0 < n := by omega
  rw [cSeq, if_pos hnpos]
  have hnt : 4 ^ S ≤ n.toNat := by omega
  by_cases hmem : ∃ s ∈ Finset.Icc 1 n.toNat, 4 ^ s ≤ n.toNat ∧ n.toNat < 2 * 4 ^ s
  · rcases hmem with ⟨s, hs_mem, hs_lo, hs_hi⟩
    rw [Finset.sum_eq_single_of_mem s hs_mem]
    · rw [if_pos ⟨hs_lo, hs_hi⟩]
      have hS_le_s : S ≤ s := by
        by_contra hnot
        have hlt : s + 1 ≤ S := by omega
        have hbad : 2 * 4 ^ s < 4 ^ S := by
          calc
            2 * 4 ^ s < 4 * 4 ^ s := by
              have : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by norm_num)
              omega
            _ = 4 ^ (s + 1) := by rw [pow_succ']
            _ ≤ 4 ^ S := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      have hk_lt : n.toNat - 4 ^ s < 2 ^ (2 * s) := by
        rw [pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num]
        omega
      have hsq : rsP (2 * s) (n.toNat - 4 ^ s) ^ 2 = 1 :=
        ((rs_support_and_sq (2 * s)).2 _ hk_lt).1
      have hnormP : ‖(rsP (2 * s) (n.toNat - 4 ^ s) : ℂ)‖ = 1 := by
        have hsqR : ((rsP (2 * s) (n.toNat - 4 ^ s) : ℝ) ^ 2 = 1) := by exact_mod_cast hsq
        have habs : |(rsP (2 * s) (n.toNat - 4 ^ s) : ℝ)| = 1 := by
          nlinarith [sq_abs (rsP (2 * s) (n.toNat - 4 ^ s) : ℝ),
            abs_nonneg (rsP (2 * s) (n.toNat - 4 ^ s) : ℝ)]
        simpa [Complex.norm_real] using habs
      rw [norm_div, hnormP, Complex.norm_natCast]
      have hSR : (0 : ℝ) < (S : ℝ) := by positivity
      have hsR : (S : ℝ) ≤ (s : ℝ) := by exact_mod_cast hS_le_s
      exact one_div_le_one_div_of_le hSR hsR
    · intro s' hs' hne
      rw [Finset.mem_Icc] at hs'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 4 ^ s' ≤ 4 ^ s := by
          calc
            2 * 4 ^ s' ≤ 4 * 4 ^ s' := by omega
            _ = 4 ^ (s' + 1) := by rw [pow_succ']
            _ ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hlt
        rw [if_neg (by omega)]
      · have : 2 * 4 ^ s ≤ 4 ^ s' := by
          calc
            2 * 4 ^ s ≤ 4 * 4 ^ s := by omega
            _ = 4 ^ (s + 1) := by rw [pow_succ']
            _ ≤ 4 ^ s' := Nat.pow_le_pow_right (by norm_num) hgt
        rw [if_neg (by omega)]
  · push Not at hmem
    have hzero : ∑ s ∈ Finset.Icc 1 n.toNat,
        (if 4 ^ s ≤ n.toNat ∧ n.toNat < 2 * 4 ^ s then
          (rsP (2 * s) (n.toNat - 4 ^ s) : ℂ) / (s : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [if_neg]
      intro ⟨h1, h2⟩
      exact absurd h2 (not_lt.mpr (hmem s hs h1))
    rw [hzero, norm_zero]
    positivity

private lemma norm_cSeq_le_one (n : ℤ) : ‖cSeq n‖ ≤ 1 := by
  by_cases h : ((4 ^ 1 : ℕ) : ℤ) ≤ n
  · simpa using norm_cSeq_le_of_ge (S := 1) le_rfl h
  · have hn4 : n < 4 := by norm_num at h; exact h
    by_cases hn0 : n ≤ 0
    · rw [cSeq_nonpos hn0, norm_zero]
      norm_num
    · have hzero : cSeq n = 0 := by
        rw [cSeq, if_pos (by omega)]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have h4 : 4 ≤ 4 ^ s := by
          calc
            4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs1
        rw [if_neg (by omega)]
      rw [hzero, norm_zero]
      norm_num

private noncomputable def phi (m : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * char (-(k : ℤ)) t

private lemma continuous_phi (m : ℕ) : Continuous (phi m) := by
  unfold phi
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.mul (continuous_char _)

private lemma coeff_phi (m : ℕ) (n : ℤ) :
    coeff (phi m) n = if 0 ≤ n ∧ n.toNat ≤ m then cSeq n else 0 := by
  unfold coeff phi
  have hmul : ∀ t, char n t * ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * char (-(k : ℤ)) t =
      ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * char (n - (k : ℤ)) t := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n - (k : ℤ) = n + (-(k : ℤ)) by ring, char_add]
    ring
  simp_rw [hmul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_char]
    by_cases hrange : 0 ≤ n ∧ n.toNat ≤ m
    · rw [if_pos hrange]
      have hmem : n.toNat ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem n.toNat hmem]
      · have heq : n - (n.toNat : ℤ) = 0 := by omega
        rw [heq, if_pos rfl, mul_one, show ((n.toNat : ℤ)) = n by omega]
      · intro k _ hne
        have hneZ : n - (k : ℤ) ≠ 0 := by omega
        rw [if_neg hneZ, mul_zero]
    · rw [if_neg hrange]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hneZ : n - (k : ℤ) ≠ 0 := by omega
      rw [if_neg hneZ, mul_zero]
  · intro k _
    exact (continuous_const.mul (continuous_char _)).intervalIntegrable 0 1

private lemma integral_char_neg_inv_one_sub_inside (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z) = z ^ k := by
  have hrem_le : ∀ N : ℕ, k < N →
      ‖(∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)) - z ^ k‖ ≤
        ‖z‖ ^ N / (1 - ‖z‖) := by
    intro N hN
    have hsum : ∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char 1 t * z) ^ j =
        z ^ k := by
      have hrew : ∀ t, char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char 1 t * z) ^ j =
          ∑ j ∈ Finset.range N, z ^ j * char ((j : ℤ) - (k : ℤ)) t := by
        intro t
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, char_pow, mul_one, show (j : ℤ) - (k : ℤ) = -(k : ℤ) + (j : ℤ) by ring,
          char_add]
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_char]
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hN)]
        · simp
        · intro j _ hne
          have hneZ : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          rw [if_neg hneZ, mul_zero]
      · intro j _
        exact (continuous_const.mul (continuous_char _)).intervalIntegrable 0 1
    have hdiff_int : ∀ t : ℝ,
        char (-(k : ℤ)) t / (1 - char 1 t * z) -
          char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char 1 t * z) ^ j =
        char (-(k : ℤ)) t * ((char 1 t * z) ^ N / (1 - char 1 t * z)) := by
      intro t
      set w : ℂ := char 1 t * z
      have hw1 : 1 - w ≠ 0 := by
        intro heq
        have hw : w = 1 := (sub_eq_zero.mp heq).symm
        have hnw : ‖w‖ = 1 := by simp [hw]
        have hnz : ‖w‖ = ‖z‖ := by simp [w, norm_char]
        linarith
      have hw1' : w - 1 ≠ 0 := fun h => hw1 (by linear_combination -h)
      rw [geom_sum_eq (show w ≠ 1 from fun h => hw1 (by rw [h, sub_self]))]
      field_simp [hw1, hw1']
      ring
    have hcont1 : Continuous (fun t : ℝ => char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
      refine (continuous_char _).div ((continuous_const).sub ((continuous_char _).mul continuous_const)) ?_
      intro t heq
      have hw : char 1 t * z = 1 := (sub_eq_zero.mp heq).symm
      have hnz := congrArg norm hw
      simp [norm_char] at hnz
      linarith
    have hcont2 : Continuous (fun t : ℝ => char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char 1 t * z) ^ j) := by
      refine (continuous_char _).mul (continuous_finsetSum _ fun j _ => ?_)
      exact ((continuous_char _).mul continuous_const).pow j
    rw [← hsum, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1)]
    have hfun : (fun t : ℝ => char (-(k : ℤ)) t / (1 - char 1 t * z) -
        char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char 1 t * z) ^ j) =
        (fun t : ℝ => char (-(k : ℤ)) t * ((char 1 t * z) ^ N / (1 - char 1 t * z))) :=
      funext hdiff_int
    rw [hfun]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖char (-(k : ℤ)) t * ((char 1 t * z) ^ N / (1 - char 1 t * z))‖ ≤ ‖z‖ ^ N / (1 - ‖z‖) := by
      intro t _
      rw [norm_mul, norm_char, one_mul, norm_div, norm_pow, norm_mul, norm_char, one_mul]
      have hden : 1 - ‖z‖ ≤ ‖1 - char 1 t * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (char 1 t * z)
        simpa [norm_char] using htri
      exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) N) (sub_pos.mpr hz) hden
    simpa [abs_of_nonneg (zero_le_one' ℝ)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have htend : Tendsto (fun N : ℕ => ‖z‖ ^ N / (1 - ‖z‖)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).div_const (1 - ‖z‖)
  have hzero : ‖(∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)) - z ^ k‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Filter.eventually_gt_atTop k] with N hN
    exact hrem_le N hN
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

private lemma cauchyT_phi_inside (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    cauchyT 1 (phi m) z = ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * z ^ k := by
  unfold cauchyT phi
  have hfun : (fun t : ℝ => (∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * char (-(k : ℤ)) t) /
      (1 - char 1 t * z) ^ ((1 : ℝ) : ℂ)) =
      (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * (char (-(k : ℤ)) t / (1 - char 1 t * z))) := by
    ext t
    rw [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_char_neg_inv_one_sub_inside k hz]
  · intro k _
    refine (continuous_const.mul ((continuous_char _).div
      (continuous_const.sub ((continuous_char _).mul continuous_const)) ?_)).intervalIntegrable 0 1
    intro t heq
    have hw : char 1 t * z = 1 := (sub_eq_zero.mp heq).symm
    have hnz := congrArg norm hw
    simp [norm_char] at hnz
    linarith

private lemma integral_char_neg_inv_one_sub_outside (k : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    ∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z) = 0 := by
  have hz0 : z ≠ 0 := by
    intro heq
    simp [heq] at hz
    linarith
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hrem_le : ∀ N : ℕ,
      ‖∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)‖ ≤
        ‖z⁻¹‖ ^ (N + 1) / (1 - ‖z⁻¹‖) := by
    intro N
    have hsum : ∫ t in (0 : ℝ)..1,
        char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1) = 0 := by
      have hrew : ∀ t, char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1) =
          ∑ j ∈ Finset.range N, (z⁻¹) ^ (j + 1) * char (-((k + j + 1 : ℕ) : ℤ)) t := by
        intro t
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, char_pow, show -((k + j + 1 : ℕ) : ℤ) = -(k : ℤ) + ((j + 1 : ℕ) : ℤ) * (-1)
          by push_cast; ring, char_add]
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_char]
        have hne : -((k + j + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [if_neg hne, mul_zero]
      · intro j _
        exact (continuous_const.mul (continuous_char _)).intervalIntegrable 0 1
    have hdiff_int : ∀ t : ℝ,
        char (-(k : ℤ)) t / (1 - char 1 t * z) +
          char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1) =
        -(char (-(k : ℤ)) t * ((char (-1) t * z⁻¹) ^ (N + 1) / (1 - char (-1) t * z⁻¹))) := by
      intro t
      set u : ℂ := char (-1) t * z⁻¹
      have hchar_inv : char 1 t * char (-1) t = 1 := by
        rw [← char_add]
        simp [char]
      have hw_eq : (char 1 t * z) * u = 1 := by
        calc
          (char 1 t * z) * (char (-1) t * z⁻¹) = (char 1 t * char (-1) t) * (z * z⁻¹) := by ring
          _ = 1 * 1 := by rw [hchar_inv, mul_inv_cancel₀ hz0]
          _ = 1 := one_mul 1
      have hu1 : 1 - u ≠ 0 := by
        intro heq
        have hu : u = 1 := (sub_eq_zero.mp heq).symm
        have hnu : ‖u‖ = 1 := by simp [hu]
        have hnz : ‖u‖ = ‖z⁻¹‖ := by simp [u, norm_char]
        linarith
      have hu1' : u - 1 ≠ 0 := fun h => hu1 (by linear_combination -h)
      have h1w : 1 - char 1 t * z ≠ 0 := by
        intro heq
        have hw : char 1 t * z = 1 := (sub_eq_zero.mp heq).symm
        have hnw : ‖char 1 t * z‖ = 1 := by simp [hw]
        simp [norm_char] at hnw
        linarith
      have hgeom : ∑ j ∈ Finset.range N, u ^ (j + 1) = u * ∑ j ∈ Finset.range N, u ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hgeom, geom_sum_eq (show u ≠ 1 from fun h => hu1 (by rw [h, sub_self]))]
      have hbase : 1 / (1 - char 1 t * z) = -(u / (1 - u)) := by
        have hmul_w : (1 - char 1 t * z) * (-u) = 1 - u := by
          calc
            (1 - char 1 t * z) * (-u) = -u + (char 1 t * z) * u := by ring
            _ = -u + 1 := by rw [hw_eq]
            _ = 1 - u := by ring
        field_simp [h1w, hu1]
        linear_combination -hmul_w
      calc
        char (-(k : ℤ)) t / (1 - char 1 t * z) + char (-(k : ℤ)) t * (u * ((u ^ N - 1) / (u - 1)))
          = char (-(k : ℤ)) t * (1 / (1 - char 1 t * z) + u * ((u ^ N - 1) / (u - 1))) := by ring
        _ = char (-(k : ℤ)) t * (-(u / (1 - u)) + u * ((1 - u ^ N) / (1 - u))) := by
            rw [hbase]
            have hneg : (u ^ N - 1) / (u - 1) = (1 - u ^ N) / (1 - u) := by
              field_simp [hu1, hu1']
              ring
            rw [hneg]
        _ = -(char (-(k : ℤ)) t * (u ^ (N + 1) / (1 - u))) := by
            field_simp [hu1]
            ring
    have hcont1 : Continuous (fun t : ℝ => char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
      refine (continuous_char _).div (continuous_const.sub ((continuous_char _).mul continuous_const)) ?_
      intro t heq
      have hw : char 1 t * z = 1 := (sub_eq_zero.mp heq).symm
      have hnz := congrArg norm hw
      simp [norm_char] at hnz
      linarith
    have hcont2 : Continuous (fun t : ℝ =>
        char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1)) := by
      refine (continuous_char _).mul (continuous_finsetSum _ fun j _ => ?_)
      exact ((continuous_char _).mul continuous_const).pow (j + 1)
    have hadd : (∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)) =
        ∫ t in (0 : ℝ)..1, -(char (-(k : ℤ)) t * ((char (-1) t * z⁻¹) ^ (N + 1) /
          (1 - char (-1) t * z⁻¹))) := by
      calc
        ∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)
          = (∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)) +
              ∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t *
                ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1) := by rw [hsum, add_zero]
        _ = ∫ t in (0 : ℝ)..1,
              (char (-(k : ℤ)) t / (1 - char 1 t * z) +
                char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1)) := by
            rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
              (hcont2.intervalIntegrable 0 1)]
        _ = ∫ t in (0 : ℝ)..1, -(char (-(k : ℤ)) t * ((char (-1) t * z⁻¹) ^ (N + 1) /
              (1 - char (-1) t * z⁻¹))) := by
            rw [show (fun t : ℝ => char (-(k : ℤ)) t / (1 - char 1 t * z) +
                char (-(k : ℤ)) t * ∑ j ∈ Finset.range N, (char (-1) t * z⁻¹) ^ (j + 1)) =
                (fun t : ℝ => -(char (-(k : ℤ)) t * ((char (-1) t * z⁻¹) ^ (N + 1) /
                  (1 - char (-1) t * z⁻¹)))) from funext hdiff_int]
    rw [hadd]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖-(char (-(k : ℤ)) t * ((char (-1) t * z⁻¹) ^ (N + 1) / (1 - char (-1) t * z⁻¹)))‖ ≤
          ‖z⁻¹‖ ^ (N + 1) / (1 - ‖z⁻¹‖) := by
      intro t _
      rw [norm_neg, norm_mul, norm_char, one_mul, norm_div, norm_pow, norm_mul, norm_char, one_mul]
      have hden : 1 - ‖z⁻¹‖ ≤ ‖1 - char (-1) t * z⁻¹‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (char (-1) t * z⁻¹)
        simpa [norm_char] using htri
      exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (sub_pos.mpr hinv_lt) hden
    simpa [abs_of_nonneg (zero_le_one' ℝ)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have htend : Tendsto (fun N : ℕ => ‖z⁻¹‖ ^ (N + 1) / (1 - ‖z⁻¹‖)) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z⁻¹) hinv_lt
    simpa [pow_succ] using ((h.mul_const ‖z⁻¹‖).div_const (1 - ‖z⁻¹‖))
  have hzero : ‖∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hrem_le)
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))

private lemma cauchyT_phi_outside (m : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    cauchyT 1 (phi m) z = 0 := by
  unfold cauchyT phi
  have hfun : (fun t : ℝ => (∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * char (-(k : ℤ)) t) /
      (1 - char 1 t * z) ^ ((1 : ℝ) : ℂ)) =
      (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * (char (-(k : ℤ)) t / (1 - char 1 t * z))) := by
    ext t
    rw [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_char_neg_inv_one_sub_outside k hz, mul_zero]
  · intro k _
    refine (continuous_const.mul ((continuous_char _).div
      (continuous_const.sub ((continuous_char _).mul continuous_const)) ?_)).intervalIntegrable 0 1
    intro t heq
    have hw : char 1 t * z = 1 := (sub_eq_zero.mp heq).symm
    have hnz := congrArg norm hw
    simp [norm_char] at hnz
    linarith

private lemma summable_mul_pow_of_bound (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => a k * z ^ k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
  intro k
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) k) (ha k)

private lemma tsum_sub_range_norm_le_gen (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖(∑' k : ℕ, a k * z ^ k) - ∑ k ∈ Finset.range (m + 1), a k * z ^ k‖ ≤
      ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  have hs := summable_mul_pow_of_bound a ha hz
  have htend : Tendsto
      (fun N : ℕ => ‖(∑ k ∈ Finset.range N, a k * z ^ k) - ∑ k ∈ Finset.range (m + 1), a k * z ^ k‖)
      atTop (nhds ‖(∑' k : ℕ, a k * z ^ k) - ∑ k ∈ Finset.range (m + 1), a k * z ^ k‖) :=
    ((hs.hasSum.tendsto_sum_nat).sub_const _).norm
  refine le_of_tendsto_of_tendsto htend tendsto_const_nhds ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hN
  have hN' : N = m + 1 + (N - (m + 1)) := by omega
  have hsub : (∑ k ∈ Finset.range N, a k * z ^ k) - ∑ k ∈ Finset.range (m + 1), a k * z ^ k =
      ∑ j ∈ Finset.range (N - (m + 1)), a (m + 1 + j) * z ^ (m + 1 + j) := by
    conv_lhs => rw [hN', Finset.sum_range_add, add_sub_cancel_left]
  rw [hsub]
  have hnorm_le : ‖∑ j ∈ Finset.range (N - (m + 1)), a (m + 1 + j) * z ^ (m + 1 + j)‖ ≤
      ‖z‖ ^ (m + 1) * ∑ j ∈ Finset.range (N - (m + 1)), ‖z‖ ^ j := by
    calc
      ‖∑ j ∈ Finset.range (N - (m + 1)), a (m + 1 + j) * z ^ (m + 1 + j)‖
        ≤ ∑ j ∈ Finset.range (N - (m + 1)), ‖a (m + 1 + j) * z ^ (m + 1 + j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (N - (m + 1)), ‖z‖ ^ (m + 1 + j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) _) (ha _)
      _ = ‖z‖ ^ (m + 1) * ∑ j ∈ Finset.range (N - (m + 1)), ‖z‖ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => pow_add ‖z‖ (m + 1) j
  have hgeom : ∑ j ∈ Finset.range (N - (m + 1)), ‖z‖ ^ j ≤ 1 / (1 - ‖z‖) := by
    rw [geom_sum_eq hz.ne]
    have h1 : (‖z‖ ^ (N - (m + 1)) - 1) / (‖z‖ - 1) = (1 - ‖z‖ ^ (N - (m + 1))) / (1 - ‖z‖) := by
      have hne1 : ‖z‖ - 1 ≠ 0 := by linarith
      have hne2 : 1 - ‖z‖ ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (norm_nonneg z) (N - (m + 1))])
      (sub_pos.mpr hz).le
  calc
    ‖∑ j ∈ Finset.range (N - (m + 1)), a (m + 1 + j) * z ^ (m + 1 + j)‖
      ≤ ‖z‖ ^ (m + 1) * ∑ j ∈ Finset.range (N - (m + 1)), ‖z‖ ^ j := hnorm_le
    _ ≤ ‖z‖ ^ (m + 1) * (1 / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg (norm_nonneg z) _)
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by rw [mul_one_div]

private lemma tsum_sub_range_norm_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖(∑' k : ℕ, cSeq (k : ℤ) * z ^ k) - ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * z ^ k‖ ≤
      ‖z‖ ^ (m + 1) / (1 - ‖z‖) :=
  tsum_sub_range_norm_le_gen (fun k => cSeq (k : ℤ)) (fun k => norm_cSeq_le_one _) hz m

end Helpers

end OMA.P_mo_380801

open MeasureTheory Filter Topology OMA.S_mo_380801 OMA.P_mo_380801

/-- `OMA.S_mo_380801.main` is false: uniform Fourier convergence of `L^p` functions together
with compact convergence of `C_1` both inside and outside the unit disc does not force the
limiting sequence to be the Fourier-Stieltjes transform of any finite complex measure. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro hmain
  let f : ℂ → ℂ := fun z => ∑' k : ℕ, cSeq (k : ℤ) * z ^ k
  let g : ℂ → ℂ := fun _ => 0
  have hmem : ∀ m : ℕ, MemLp (phi m) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro m
    refine MemLp.of_bound (continuous_phi m).aestronglyMeasurable ((m + 1 : ℕ) : ℝ) ?_
    filter_upwards with t
    calc
      ‖phi m t‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖cSeq (k : ℤ) * char (-(k : ℤ)) t‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (m + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_char, mul_one]
          exact norm_cSeq_le_one _
      _ = ((m + 1 : ℕ) : ℝ) := by simp
  have hin : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
      TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z) f atTop K := by
    intro K hK hKsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_cases hne : K.Nonempty
    · obtain ⟨z0, hz0K, hz0max⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have hz0ball : ‖z0‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hKsub hz0K
      set r : ℝ := ‖z0‖
      have hr0 : 0 ≤ r := norm_nonneg z0
      have hr1 : r < 1 := hz0ball
      have htend : Tendsto (fun m : ℕ => r ^ (m + 1) / (1 - r)) atTop (nhds 0) := by
        simpa [pow_succ] using
          (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const r).div_const (1 - r))
      filter_upwards [htend.eventually (gt_mem_nhds hε)] with m hm z hzK
      have hz_le : ‖z‖ ≤ r := hz0max hzK
      have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz_le hr1
      rw [cauchyT_phi_inside m hz_lt, dist_eq_norm]
      have h1 : ‖f z - ∑ k ∈ Finset.range (m + 1), cSeq (k : ℤ) * z ^ k‖ ≤
          ‖z‖ ^ (m + 1) / (1 - ‖z‖) := tsum_sub_range_norm_le hz_lt m
      have h2 : ‖z‖ ^ (m + 1) / (1 - ‖z‖) ≤ r ^ (m + 1) / (1 - r) := by
        have hpow_le : ‖z‖ ^ (m + 1) ≤ r ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg z) hz_le _
        have hden_le : 1 - r ≤ 1 - ‖z‖ := by linarith
        have hden_pos : 0 < 1 - r := sub_pos.mpr hr1
        exact (div_le_div_of_nonneg_right hpow_le (sub_pos.mpr hz_lt).le).trans
          (div_le_div_of_nonneg_left (pow_nonneg hr0 _) hden_pos hden_le)
      exact lt_of_le_of_lt (h1.trans h2) hm
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      filter_upwards with m z hz
      exact False.elim hz
  have hout : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
      TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z) g atTop K := by
    intro K _ hKsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards with m z hzK
    rw [cauchyT_phi_outside m (hKsub hzK)]
    simpa [g] using hε
  have hfour : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖cSeq n - coeff (phi m) n‖ ≤ ε := by
    intro ε hε
    obtain ⟨S, hS_gt⟩ := exists_nat_one_div_lt hε
    refine ⟨4 ^ (S + 1), fun m hm n => ?_⟩
    rw [coeff_phi]
    by_cases hrange : 0 ≤ n ∧ n.toNat ≤ m
    · rw [if_pos hrange, sub_self, norm_zero]
      exact hε.le
    · rw [if_neg hrange, sub_zero]
      by_cases hn0 : n ≤ 0
      · rw [cSeq_nonpos hn0, norm_zero]
        exact hε.le
      · have hn_gtN : 4 ^ (S + 1) ≤ n.toNat := by omega
        have hn_gt : ((4 ^ (S + 1) : ℕ) : ℤ) ≤ n := by
          rw [← Int.toNat_of_nonneg (by omega : 0 ≤ n)]
          exact_mod_cast hn_gtN
        exact (norm_cSeq_le_of_ge (by omega : 1 ≤ S + 1) hn_gt).trans (by simpa using hS_gt.le)
  obtain ⟨ν, h, _hfin, hint, hmeas⟩ := hmain 1 2 phi cSeq f g zero_lt_one one_lt_two hmem hin hout hfour
  have hbound : ∀ s : ℕ, 1 ≤ s → (4 : ℝ) ^ s / (s : ℝ) ≤ 2 * (2 : ℝ) ^ s * ∫ t, ‖h t‖ ∂ν := by
    intro s hs
    have hsum_eq : ∑ k ∈ Finset.range (4 ^ s), (rsP (2 * s) k : ℂ) * cSeq ((4 ^ s + k : ℕ) : ℤ) =
        ((4 ^ s : ℕ) : ℂ) / (s : ℂ) := by
      have hterm : ∀ k ∈ Finset.range (4 ^ s),
          (rsP (2 * s) k : ℂ) * cSeq ((4 ^ s + k : ℕ) : ℤ) = 1 / (s : ℂ) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [cSeq_block hs hk]
        have hk2 : k < 2 ^ (2 * s) := by
          rw [pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num]
          exact hk
        have hsq : rsP (2 * s) k ^ 2 = 1 := ((rs_support_and_sq (2 * s)).2 k hk2).1
        have hsqC : (rsP (2 * s) k : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
        calc
          (rsP (2 * s) k : ℂ) * ((rsP (2 * s) k : ℂ) / (s : ℂ))
            = (rsP (2 * s) k : ℂ) ^ 2 / (s : ℂ) := by ring
          _ = 1 / (s : ℂ) := by rw [hsqC]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hint_k : ∀ k : ℕ, Integrable (fun t => char ((4 ^ s + k : ℕ) : ℤ) t * h t) ν := by
      intro k
      refine hint.norm.mono' ?_ ?_
      · exact (continuous_char _).aestronglyMeasurable.mul hint.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul, norm_char, one_mul]
    have hint_sum : ∑ k ∈ Finset.range (4 ^ s), (rsP (2 * s) k : ℂ) * cSeq ((4 ^ s + k : ℕ) : ℤ) =
        ∫ t, (char (4 ^ s : ℤ) t * polyP (2 * s) t) * h t ∂ν := by
      have h1 : ∑ k ∈ Finset.range (4 ^ s), (rsP (2 * s) k : ℂ) * cSeq ((4 ^ s + k : ℕ) : ℤ) =
          ∑ k ∈ Finset.range (4 ^ s),
            ∫ t, (rsP (2 * s) k : ℂ) * (char ((4 ^ s + k : ℕ) : ℤ) t * h t) ∂ν := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hmeas ((4 ^ s + k : ℕ) : ℤ), integral_const_mul]
      rw [h1, ← integral_finsetSum _ fun k _ => (hint_k k).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have h4N : 4 ^ s = 2 ^ (2 * s) := by rw [pow_mul]; norm_num
      have h4Z : (4 ^ s : ℤ) = ((2 ^ (2 * s) : ℕ) : ℤ) := by exact_mod_cast h4N
      calc
        ∑ k ∈ Finset.range (4 ^ s), (rsP (2 * s) k : ℂ) * (char ((4 ^ s + k : ℕ) : ℤ) t * h t)
          = (∑ k ∈ Finset.range (2 ^ (2 * s)),
              ((rsP (2 * s) k : ℂ) * char (((2 ^ (2 * s) : ℕ) : ℤ) + (k : ℤ)) t)) * h t := by
              rw [h4N, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show ((2 ^ (2 * s) + k : ℕ) : ℤ) = ((2 ^ (2 * s) : ℕ) : ℤ) + (k : ℤ) by
                push_cast; ring]
              ring
        _ = (char (4 ^ s : ℤ) t * polyP (2 * s) t) * h t := by
              congr 1
              unfold polyP
              rw [Finset.mul_sum, h4Z]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [char_add]
              ring
    have hnorm_lhs : ‖∑ k ∈ Finset.range (4 ^ s), (rsP (2 * s) k : ℂ) * cSeq ((4 ^ s + k : ℕ) : ℤ)‖ =
        (4 : ℝ) ^ s / (s : ℝ) := by
      rw [hsum_eq, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      push_cast
      rfl
    have hnorm_rhs : ‖∫ t, (char (4 ^ s : ℤ) t * polyP (2 * s) t) * h t ∂ν‖ ≤
        2 * (2 : ℝ) ^ s * ∫ t, ‖h t‖ ∂ν := by
      calc
        ‖∫ t, (char (4 ^ s : ℤ) t * polyP (2 * s) t) * h t ∂ν‖
          ≤ ∫ t, ‖(char (4 ^ s : ℤ) t * polyP (2 * s) t) * h t‖ ∂ν :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t, (2 * (2 : ℝ) ^ s) * ‖h t‖ ∂ν := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
              (hint.norm.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_char, one_mul]
            exact mul_le_mul_of_nonneg_right (norm_polyP_le s t) (norm_nonneg _)
        _ = 2 * (2 : ℝ) ^ s * ∫ t, ‖h t‖ ∂ν := integral_const_mul _ _
    rw [← hnorm_lhs, hint_sum]
    exact hnorm_rhs
  have hbound2 : ∀ s : ℕ, 1 ≤ s → (2 : ℝ) ^ s / (s : ℝ) ≤ 2 * ∫ t, ‖h t‖ ∂ν := by
    intro s hs
    have h1 := hbound s hs
    have h4eq : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
      rw [← mul_pow]
      norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    rw [h4eq] at h1
    have hmul : (2 : ℝ) ^ s * ((2 : ℝ) ^ s / (s : ℝ)) ≤ (2 : ℝ) ^ s * (2 * ∫ t, ‖h t‖ ∂ν) := by
      calc
        (2 : ℝ) ^ s * ((2 : ℝ) ^ s / (s : ℝ)) = ((2 : ℝ) ^ s * (2 : ℝ) ^ s) / (s : ℝ) := by ring
        _ ≤ 2 * (2 : ℝ) ^ s * ∫ t, ‖h t‖ ∂ν := h1
        _ = (2 : ℝ) ^ s * (2 * ∫ t, ‖h t‖ ∂ν) := by ring
    exact le_of_mul_le_mul_left hmul hpos
  have hpow_ge_sq : ∀ s : ℕ, 4 ≤ s → s ^ 2 ≤ 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_le : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc
        (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by omega
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  obtain ⟨S, hS_gt⟩ := exists_nat_gt (2 * ∫ t, ‖h t‖ ∂ν)
  set s : ℕ := max 4 S
  have hs4 : 4 ≤ s := le_max_left 4 S
  have hs1 : 1 ≤ s := by omega
  have hle := hbound2 s hs1
  have hsq : (s : ℝ) ≤ (2 : ℝ) ^ s / (s : ℝ) := by
    have hsqN : ((s ^ 2 : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast hpow_ge_sq s hs4
    push_cast at hsqN
    have hspos : (0 : ℝ) < (s : ℝ) := by positivity
    exact (le_div_iff₀ hspos).mpr (by nlinarith)
  have hsS : (S : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_max_right 4 S
  linarith
