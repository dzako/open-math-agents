import OMAStatements.S_mo_441982

namespace OMA.P_mo_441982

open Finset Polynomial Filter Real
open scoped Topology
open OMA.S_mo_441982

/-! ### Part 1: Exact formula for `coeff d j` -/

private lemma intersection_nonempty_iff (d : ℕ) (s : Finset ℕ) :
    (intersection d s).Nonempty ↔ s.card ≤ d := by
  constructor
  · rintro ⟨p, ⟨hmonic, hdeg⟩, hroots⟩
    have hp0 : p ≠ 0 := hmonic.ne_zero
    have hsub : s.image (Nat.cast : ℕ → ℝ) ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      exact hroots i hi
    calc s.card
        = (s.image (Nat.cast : ℕ → ℝ)).card :=
          (Finset.card_image_of_injective s Nat.cast_injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = d := hdeg
  · intro hle
    let q : ℝ[X] := ∏ i ∈ s, (X - C (i : ℝ))
    have hq_monic : q.Monic :=
      Polynomial.monic_prod_of_monic s _ (fun i _ => Polynomial.monic_X_sub_C (i : ℝ))
    have hq_deg : q.natDegree = s.card := by
      have h := Polynomial.natDegree_prod_of_monic (s := s) (f := fun i => X - C (i : ℝ))
        (fun i _ => Polynomial.monic_X_sub_C (i : ℝ))
      simp only [q, h, Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    let p : ℝ[X] := X ^ (d - s.card) * q
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · exact (Polynomial.monic_X_pow (d - s.card)).mul hq_monic
    · rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq_monic.ne_zero,
        Polynomial.natDegree_X_pow, hq_deg]
      omega
    · intro i hi
      simp only [p, q, Polynomial.eval_mul, Polynomial.eval_prod]
      have hzero : ∏ j ∈ s, (X - C (j : ℝ)).eval (i : ℝ) = 0 := by
        refine Finset.prod_eq_zero hi ?_
        simp
      rw [hzero, mul_zero]

private lemma coeff_eq (d j : ℕ) :
    coeff d j = if j ≤ d then (2 * d).choose (d - j) else 0 := by
  classical
  unfold S_mo_441982.coeff
  by_cases hj : j ≤ d
  · rw [if_pos hj]
    have hfilt : ((range (2 * d)).powerset.filter
        (fun s => (intersection d s).Nonempty ∧ d - s.card = j)) =
        (range (2 * d)).powersetCard (d - j) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        intersection_nonempty_iff]
      constructor
      · rintro ⟨hs, hle, hsub⟩
        exact ⟨hs, by omega⟩
      · rintro ⟨hs, hcard⟩
        exact ⟨hs, by omega, by omega⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_range]
  · rw [if_neg hj]
    have hempty : ((range (2 * d)).powerset.filter
        (fun s => (intersection d s).Nonempty ∧ d - s.card = j)) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ ⟨_, hsub⟩
      omega
    rw [hempty, Finset.card_empty]

/-! ### Part 2: Unique mode at `j = 0` -/

private lemma choose_lt_choose_succ_of_lt_half {d k : ℕ} (hk : k < d) :
    (2 * d).choose k < (2 * d).choose (k + 1) := by
  have hpos : 0 < (2 * d).choose k := Nat.choose_pos (by omega)
  have hrel : (2 * d).choose (k + 1) * (k + 1) = (2 * d).choose k * (2 * d - k) := by
    have h := Nat.choose_succ_right_eq (2 * d) k
    linarith
  have hlt : k + 1 < 2 * d - k := by omega
  have hmul : (2 * d).choose k * (k + 1) < (2 * d).choose k * (2 * d - k) :=
    Nat.mul_lt_mul_of_pos_left hlt hpos
  rw [← hrel] at hmul
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_lt_centralBinom_of_lt {d k : ℕ} (hk : k < d) :
    (2 * d).choose k < (2 * d).choose d := by
  have hstep : ∀ m : ℕ, k + m < d → (2 * d).choose k < (2 * d).choose (k + m + 1) := by
    intro m
    induction m with
    | zero =>
      intro hlt
      exact choose_lt_choose_succ_of_lt_half hlt
    | succ m ih =>
      intro hlt
      have h1 : (2 * d).choose k < (2 * d).choose (k + m + 1) := ih (by omega)
      have h2 : (2 * d).choose (k + m + 1) < (2 * d).choose (k + m + 2) :=
        choose_lt_choose_succ_of_lt_half (by omega)
      exact lt_trans h1 h2
  have h := hstep (d - 1 - k) (by omega)
  rwa [show k + (d - 1 - k) + 1 = d by omega] at h

private lemma coeff_lt_coeff_zero (d j : ℕ) (hj : 0 < j) : coeff d j < coeff d 0 := by
  rw [coeff_eq d j, coeff_eq d 0, if_pos (Nat.zero_le d), Nat.sub_zero]
  by_cases hjd : j ≤ d
  · rw [if_pos hjd]
    exact choose_lt_centralBinom_of_lt (by omega)
  · rw [if_neg hjd]
    exact Nat.choose_pos (by omega)

/-! ### Part 3: Closed form for `arrangementMean d` -/

private lemma two_mul_sum_choose_half (d : ℕ) :
    2 * ∑ j ∈ range (d + 1), (2 * d).choose (d - j) = 4 ^ d + d.centralBinom := by
  have hrev : ∑ j ∈ range (d + 1), (2 * d).choose (d - j) =
      ∑ k ∈ range (d + 1), (2 * d).choose k := by
    refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hrev]
  have hsymm : ∑ k ∈ range (d + 1), (2 * d).choose k =
      ∑ m ∈ Finset.Icc d (2 * d), (2 * d).choose m := by
    refine Finset.sum_bij (fun k _ => 2 * d - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨2 * d - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      exact (Nat.choose_symm (by omega : k ≤ 2 * d)).symm
  have hsplit : ∑ m ∈ range (2 * d + 1), (2 * d).choose m =
      (∑ k ∈ range (d + 1), (2 * d).choose k) + ∑ m ∈ Finset.Icc (d + 1) (2 * d), (2 * d).choose m := by
    have hunion : range (2 * d + 1) = range (d + 1) ∪ Finset.Icc (d + 1) (2 * d) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (range (d + 1)) (Finset.Icc (d + 1) (2 * d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Icc] at hx2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hicc : Finset.Icc d (2 * d) = insert d (Finset.Icc (d + 1) (2 * d)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : d ∉ Finset.Icc (d + 1) (2 * d) := by simp
  have hsum_all : ∑ m ∈ range (2 * d + 1), (2 * d).choose m = 4 ^ d := by
    rw [Nat.sum_range_choose, show (4 : ℕ) ^ d = (2 ^ 2) ^ d by norm_num, ← pow_mul]
  rw [two_mul]
  conv_lhs => rhs; rw [hsymm, hicc, Finset.sum_insert hnotmem]
  rw [Nat.centralBinom_eq_two_mul_choose]
  omega

private lemma two_mul_sum_moment_half (d : ℕ) :
    2 * ∑ j ∈ range (d + 1), j * (2 * d).choose (d - j) = d * d.centralBinom := by
  cases d with
  | zero => simp [Nat.centralBinom]
  | succ m =>
    set d := m + 1
    have hrev : ∑ j ∈ range (d + 1), j * (2 * d).choose (d - j) =
        ∑ k ∈ range (d + 1), (d - k) * (2 * d).choose k := by
      refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        congr 1; omega
    rw [hrev]
    have htele : ∀ r : ℕ, r ≤ d →
        ∑ k ∈ range (r + 1), (d - k) * (2 * d).choose k = d * (2 * d - 1).choose r := by
      intro r
      induction r with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        rw [Finset.sum_range_succ, ih (by omega)]
        have hstep : d * (2 * d - 1).choose r + (d - (r + 1)) * (2 * d).choose (r + 1) =
            d * (2 * d - 1).choose (r + 1) := by
          have h2d : 2 * d = (2 * d - 1) + 1 := by omega
          have hpascal : (2 * d).choose (r + 1) =
              (2 * d - 1).choose r + (2 * d - 1).choose (r + 1) := by
            conv_lhs => rw [h2d]
            exact Nat.choose_succ_succ (2 * d - 1) r
          have habs : (r + 1) * (2 * d).choose (r + 1) = (2 * d) * (2 * d - 1).choose r := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * d by omega)
            have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * d - 1 by omega)
            have hsub : 2 * d - (r + 1) = 2 * d - 1 - r := by omega
            rw [hsub] at h1
            have hfac_n : (2 * d).factorial = (2 * d) * (2 * d - 1).factorial := by
              conv_lhs => rw [h2d]
              rw [Nat.factorial_succ, ← h2d]
            have hfac_r : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
            have hnz : r.factorial * (2 * d - 1 - r).factorial ≠ 0 :=
              mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
            apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hnz)
            calc (r + 1) * (2 * d).choose (r + 1) * (r.factorial * (2 * d - 1 - r).factorial)
                = (2 * d).choose (r + 1) * ((r + 1) * r.factorial) * (2 * d - 1 - r).factorial := by ring
              _ = (2 * d).choose (r + 1) * (r + 1).factorial * (2 * d - 1 - r).factorial := by rw [← hfac_r]
              _ = (2 * d).factorial := h1
              _ = (2 * d) * (2 * d - 1).factorial := hfac_n
              _ = (2 * d) * ((2 * d - 1).choose r * r.factorial * (2 * d - 1 - r).factorial) := by rw [← h2]
              _ = (2 * d) * (2 * d - 1).choose r * (r.factorial * (2 * d - 1 - r).factorial) := by ring
          have hmul : (d - (r + 1)) * (2 * d).choose (r + 1) + (r + 1) * (2 * d).choose (r + 1) =
              d * (2 * d).choose (r + 1) := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          nlinarith
        exact hstep
    have hsum := htele d le_rfl
    rw [hsum]
    have hcb : 2 * (2 * d - 1).choose d = d.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h1 : (2 * d).choose d = (2 * d - 1).choose (d - 1) + (2 * d - 1).choose d := by
        have h := Nat.choose_succ_succ (2 * d - 1) (d - 1)
        simp only [Nat.succ_eq_add_one] at h
        rwa [show 2 * d - 1 + 1 = 2 * d by omega, show d - 1 + 1 = d by omega] at h
      have hsym : (2 * d - 1).choose d = (2 * d - 1).choose (d - 1) := by
        have h := Nat.choose_symm (n := 2 * d - 1) (k := d - 1) (by omega)
        rwa [show 2 * d - 1 - (d - 1) = d by omega] at h
      omega
    calc 2 * (d * (2 * d - 1).choose d)
        = d * (2 * (2 * d - 1).choose d) := by ring
      _ = d * d.centralBinom := by rw [hcb]

private lemma arrangementMean_eq (d : ℕ) :
    arrangementMean d = (d : ℝ) * (d.centralBinom : ℝ) / ((4 : ℝ) ^ d + (d.centralBinom : ℝ)) := by
  unfold arrangementMean
  have hnum_nat : ∑ j ∈ range (d + 1), j * coeff d j =
      ∑ j ∈ range (d + 1), j * (2 * d).choose (d - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_eq d j, if_pos (by rw [Finset.mem_range] at hj; omega)]
  have hden_nat : ∑ j ∈ range (d + 1), coeff d j =
      ∑ j ∈ range (d + 1), (2 * d).choose (d - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_eq d j, if_pos (by rw [Finset.mem_range] at hj; omega)]
  have hnum_eq : 2 * (∑ j ∈ range (d + 1), ((j * coeff d j : ℕ) : ℝ)) =
      (d : ℝ) * (d.centralBinom : ℝ) := by
    rw [← Nat.cast_sum, hnum_nat]
    exact_mod_cast two_mul_sum_moment_half d
  have hden_eq : 2 * (∑ j ∈ range (d + 1), (S_mo_441982.coeff d j : ℝ)) =
      (4 : ℝ) ^ d + (d.centralBinom : ℝ) := by
    rw [← Nat.cast_sum, hden_nat]
    exact_mod_cast two_mul_sum_choose_half d
  have hden_pos : 0 < (4 : ℝ) ^ d + (d.centralBinom : ℝ) := by positivity
  have hs_pos : 0 < ∑ j ∈ range (d + 1), (S_mo_441982.coeff d j : ℝ) := by linarith
  rw [div_eq_div_iff hs_pos.ne' hden_pos.ne']
  rw [← hden_eq, ← hnum_eq]
  ring

/-! ### Part 4 & 5: Asymptotic and divergence of `arrangementMean` -/

private lemma centralBinom_div_four_pow_eq (d : ℕ) (hd : 0 < d) :
    (d.centralBinom : ℝ) / (4 : ℝ) ^ d =
      Stirling.stirlingSeq (2 * d) / ((Stirling.stirlingSeq d) ^ 2 * Real.sqrt (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcb : (d.centralBinom : ℝ) * ((d.factorial : ℝ) ^ 2) = ((2 * d).factorial : ℝ) := by
    have hnat : d.centralBinom * (d.factorial * d.factorial) = (2 * d).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
      rwa [show 2 * d - d = d by omega, mul_assoc] at h
    exact_mod_cast (by simpa [sq] using hnat)
  have hst_d : (d.factorial : ℝ) =
      Stirling.stirlingSeq d * (Real.sqrt (2 * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d) := by
    unfold Stirling.stirlingSeq
    have hne : Real.sqrt (2 * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d ≠ 0 := by positivity
    exact (div_mul_cancel₀ _ hne).symm
  have hst_2d : ((2 * d).factorial : ℝ) =
      Stirling.stirlingSeq (2 * d) *
        (Real.sqrt (2 * ((2 * d : ℕ) : ℝ)) * (((2 * d : ℕ) : ℝ) / Real.exp 1) ^ (2 * d)) := by
    unfold Stirling.stirlingSeq
    have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * d by omega)
    have hne : Real.sqrt (2 * ((2 * d : ℕ) : ℝ)) * (((2 * d : ℕ) : ℝ) / Real.exp 1) ^ (2 * d) ≠ 0 := by
      positivity
    exact (div_mul_cancel₀ _ hne).symm
  have hpow : (((2 * d : ℕ) : ℝ) / Real.exp 1) ^ (2 * d) =
      (4 : ℝ) ^ d * (((d : ℝ) / Real.exp 1) ^ d) ^ 2 := by
    push_cast
    rw [show (2 * (d : ℝ)) / Real.exp 1 = 2 * ((d : ℝ) / Real.exp 1) by ring,
      mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul]
    ring
  have hsqrt2 : Real.sqrt (2 * ((2 * d : ℕ) : ℝ)) = 2 * Real.sqrt (d : ℝ) := by
    push_cast
    rw [show 2 * (2 * (d : ℝ)) = 2 ^ 2 * (d : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt_sq : (Real.sqrt (2 * (d : ℝ))) ^ 2 = 2 * (d : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hst_d_pos : 0 < Stirling.stirlingSeq d := by
    unfold Stirling.stirlingSeq
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    positivity
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos d)).ne'
  have hcb_eq : (d.centralBinom : ℝ) = ((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 hfac_ne) hcb
  rw [hcb_eq, hst_2d, hst_d, hpow, hsqrt2]
  have hden_ne : (Stirling.stirlingSeq d) ^ 2 * Real.sqrt (d : ℝ) ≠ 0 := by positivity
  have hpow_ne : (((d : ℝ) / Real.exp 1) ^ d) ^ 2 ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ d ≠ 0 := by positivity
  have hsqd : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  rw [mul_pow, mul_pow, hsqrt_sq]
  field_simp [hden_ne, hpow_ne, h4_ne, hd_pos.ne']
  rw [hsqd]

private lemma tendsto_arrangementMean_ratio :
    Tendsto (fun d : ℕ => arrangementMean d / Real.sqrt ((d : ℝ) / Real.pi)) atTop (𝓝 1) := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Tendsto (fun d : ℕ => Stirling.stirlingSeq (2 * d)) atTop (𝓝 (Real.sqrt Real.pi)) := by
    refine hst.comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hnum_lim : Tendsto (fun d : ℕ =>
      Stirling.stirlingSeq (2 * d) * Real.sqrt Real.pi / (Stirling.stirlingSeq d) ^ 2)
      atTop (𝓝 1) := by
    have h1 := (hst2.mul_const (Real.sqrt Real.pi)).div (hst.pow 2) (by positivity)
    have hval : Real.sqrt Real.pi * Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 := by
      rw [sq]
      exact div_self (by positivity)
    rwa [hval] at h1
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨(max 0 b) ^ 2, fun x hx =>
        le_trans (le_max_right 0 b)
          ((Real.le_sqrt (le_max_left 0 b) (le_trans (sq_nonneg _) hx)).mpr hx)⟩
  have hinv_sqrt : Tendsto (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hsqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hratio_zero : Tendsto (fun d : ℕ =>
      Stirling.stirlingSeq (2 * d) / ((Stirling.stirlingSeq d) ^ 2 * Real.sqrt (d : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ =>
        (Stirling.stirlingSeq (2 * d) / (Stirling.stirlingSeq d) ^ 2) * (Real.sqrt (d : ℝ))⁻¹)
        atTop (𝓝 ((Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2) * 0)) :=
      (hst2.div (hst.pow 2) (by positivity)).mul hinv_sqrt
    rw [mul_zero] at h1
    refine h1.congr fun d => ?_
    ring
  have hcomb : Tendsto (fun d : ℕ =>
      (Stirling.stirlingSeq (2 * d) * Real.sqrt Real.pi / (Stirling.stirlingSeq d) ^ 2) /
        (1 + Stirling.stirlingSeq (2 * d) / ((Stirling.stirlingSeq d) ^ 2 * Real.sqrt (d : ℝ))))
      atTop (𝓝 1) := by
    have h := hnum_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).add hratio_zero) (by norm_num)
    have h' : Tendsto (fun d =>
        (Stirling.stirlingSeq (2 * d) * Real.sqrt Real.pi / (Stirling.stirlingSeq d) ^ 2) /
          (1 + Stirling.stirlingSeq (2 * d) / ((Stirling.stirlingSeq d) ^ 2 * Real.sqrt (d : ℝ))))
        atTop (𝓝 (1 / (1 + 0))) := h.congr fun _ => rfl
    simpa using h'
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hcb := centralBinom_div_four_pow_eq d hd
  rw [arrangementMean_eq d, Real.sqrt_div hd_pos.le]
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hcb_pos : (0 : ℝ) < (d.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos d)
  have hden1 : (4 : ℝ) ^ d + (d.centralBinom : ℝ) ≠ 0 := by positivity
  have hden2 : 1 + (d.centralBinom : ℝ) / (4 : ℝ) ^ d ≠ 0 := by positivity
  have hsqd_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
  have hsqd_sq2 : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  rw [← hcb]
  have hrew : (d.centralBinom : ℝ) / (4 : ℝ) ^ d * Real.sqrt (d : ℝ) * Real.sqrt Real.pi =
      Stirling.stirlingSeq (2 * d) * Real.sqrt Real.pi / (Stirling.stirlingSeq d) ^ 2 := by
    rw [hcb]
    field_simp [hsqd_pos.ne']
  rw [← hrew]
  field_simp [h4_pos.ne', hsqd_pos.ne', hsqpi_pos.ne', hden1, hden2]
  nlinarith [hsqd_sq, hsqd_sq2]

private lemma tendsto_arrangementMean_atTop :
    Tendsto arrangementMean atTop atTop := by
  have hsqrt : Tendsto (fun d : ℕ => Real.sqrt ((d : ℝ) / Real.pi)) atTop atTop := by
    have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨(max 0 b) ^ 2, fun x hx =>
          le_trans (le_max_right 0 b)
            ((Real.le_sqrt (le_max_left 0 b) (le_trans (sq_nonneg _) hx)).mpr hx)⟩
    have hdiv : Tendsto (fun d : ℕ => (d : ℝ) / Real.pi) atTop atTop :=
      Filter.Tendsto.atTop_div_const Real.pi_pos tendsto_natCast_atTop_atTop
    exact hsqrt_atTop.comp hdiv
  have hprod : Tendsto (fun d : ℕ =>
      (arrangementMean d / Real.sqrt ((d : ℝ) / Real.pi)) * Real.sqrt ((d : ℝ) / Real.pi))
      atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one tendsto_arrangementMean_ratio hsqrt
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hpos : 0 < Real.sqrt ((d : ℝ) / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hd) Real.pi_pos)
  exact div_mul_cancel₀ _ hpos.ne'

/-! ### Part 6: Sharp unimodal lattice variance bound -/

private lemma abel_sum_zero (R : ℕ) (q : ℕ → ℝ) (hq : q (R + 1) = 0) :
    ∑ j ∈ range (R + 1), q j = ∑ k ∈ range (R + 1), ((k + 1 : ℕ) : ℝ) * (q k - q (k + 1)) := by
  induction R generalizing q with
  | zero =>
    simp [hq]
  | succ R ih =>
    let q' : ℕ → ℝ := fun j => if j ≤ R then q j - q (R + 1) else 0
    have hq' : q' (R + 1) = 0 := by simp [q']
    have hih := ih q' hq'
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ range (R + 1), q j =
        (∑ j ∈ range (R + 1), q' j) + ((R + 1 : ℕ) : ℝ) * q (R + 1) := by
      have hcongr : ∑ j ∈ range (R + 1), q' j = ∑ j ∈ range (R + 1), (q j - q (R + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≤ R := by rw [Finset.mem_range] at hj; omega
        simp [q', this]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h2 : ∑ k ∈ range (R + 1), ((k + 1 : ℕ) : ℝ) * (q' k - q' (k + 1)) =
        ∑ k ∈ range (R + 1), ((k + 1 : ℕ) : ℝ) * (q k - q (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkr : k < R
      · simp [q', show k ≤ R by omega, show k + 1 ≤ R by omega]
      · have hkeq : k = R := by omega
        subst hkeq
        simp [q']
    rw [h1, hih, h2, hq]
    push_cast
    ring

private lemma abel_sum_one (R : ℕ) (q : ℕ → ℝ) (hq : q (R + 1) = 0) :
    ∑ j ∈ range (R + 1), (j : ℝ) * q j =
      ∑ k ∈ range (R + 1), ((k : ℝ) * ((k : ℝ) + 1) / 2) * (q k - q (k + 1)) := by
  induction R generalizing q with
  | zero =>
    simp [hq]
  | succ R ih =>
    let q' : ℕ → ℝ := fun j => if j ≤ R then q j - q (R + 1) else 0
    have hq' : q' (R + 1) = 0 := by simp [q']
    have hih := ih q' hq'
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have htri : ∑ j ∈ range (R + 1), (j : ℝ) = (R : ℝ) * ((R : ℝ) + 1) / 2 := by
      have hnat : (∑ j ∈ range (R + 1), j) * 2 = (R + 1) * R := by
        simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (R + 1)
      have hcast : (∑ j ∈ range (R + 1), (j : ℝ)) * 2 = ((R : ℝ) + 1) * (R : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hnat
      linarith
    have h1 : ∑ j ∈ range (R + 1), (j : ℝ) * q j =
        (∑ j ∈ range (R + 1), (j : ℝ) * q' j) + ((R : ℝ) * ((R : ℝ) + 1) / 2) * q (R + 1) := by
      have hcongr : ∑ j ∈ range (R + 1), (j : ℝ) * q' j =
          ∑ j ∈ range (R + 1), ((j : ℝ) * q j - (j : ℝ) * q (R + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≤ R := by rw [Finset.mem_range] at hj; omega
        simp only [q', this, ↓reduceIte]; ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, htri]
      ring
    have h2 : ∑ k ∈ range (R + 1), ((k : ℝ) * ((k : ℝ) + 1) / 2) * (q' k - q' (k + 1)) =
        ∑ k ∈ range (R + 1), ((k : ℝ) * ((k : ℝ) + 1) / 2) * (q k - q (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkr : k < R
      · simp [q', show k ≤ R by omega, show k + 1 ≤ R by omega]
      · have hkeq : k = R := by omega
        subst hkeq
        simp [q']
    rw [h1, hih, h2, hq]
    push_cast
    ring

private lemma abel_sum_two (R : ℕ) (q : ℕ → ℝ) (hq : q (R + 1) = 0) :
    ∑ j ∈ range (R + 1), (j : ℝ) ^ 2 * q j =
      ∑ k ∈ range (R + 1),
        ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6) * (q k - q (k + 1)) := by
  induction R generalizing q with
  | zero =>
    simp [hq]
  | succ R ih =>
    let q' : ℕ → ℝ := fun j => if j ≤ R then q j - q (R + 1) else 0
    have hq' : q' (R + 1) = 0 := by simp [q']
    have hih := ih q' hq'
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsqsum : ∑ j ∈ range (R + 1), (j : ℝ) ^ 2 =
        (R : ℝ) * ((R : ℝ) + 1) * (2 * (R : ℝ) + 1) / 6 := by
      clear ih hih q' hq' hq q
      induction R with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]
        push_cast
        ring
    have h1 : ∑ j ∈ range (R + 1), (j : ℝ) ^ 2 * q j =
        (∑ j ∈ range (R + 1), (j : ℝ) ^ 2 * q' j) +
          ((R : ℝ) * ((R : ℝ) + 1) * (2 * (R : ℝ) + 1) / 6) * q (R + 1) := by
      have hcongr : ∑ j ∈ range (R + 1), (j : ℝ) ^ 2 * q' j =
          ∑ j ∈ range (R + 1), ((j : ℝ) ^ 2 * q j - (j : ℝ) ^ 2 * q (R + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≤ R := by rw [Finset.mem_range] at hj; omega
        simp only [q', this, ↓reduceIte]; ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, hsqsum]
      ring
    have h2 : ∑ k ∈ range (R + 1),
          ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6) * (q' k - q' (k + 1)) =
        ∑ k ∈ range (R + 1),
          ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6) * (q k - q (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkr : k < R
      · simp [q', show k ≤ R by omega, show k + 1 ≤ R by omega]
      · have hkeq : k = R := by omega
        subst hkeq
        simp [q']
    rw [h1, hih, h2, hq]
    push_cast
    ring

private lemma unimodal_right_bound (p : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n)
    (hnonneg : ∀ i ≤ n, 0 ≤ p i)
    (hsum1 : ∑ i ∈ range (n + 1), p i = 1)
    (hdec : ∀ i, m ≤ i → i < n → p (i + 1) ≤ p i)
    (hge : (m : ℝ) ≤ mean p n) :
    (mean p n - m) * ((mean p n - m) + 1) ≤ 3 * variance p n := by
  set R := n - m
  let q : ℕ → ℝ := fun j => if j ≤ R then p (m + j) else 0
  have hq_end : q (R + 1) = 0 := by simp [q]
  have ha_nonneg : ∀ k ∈ range (R + 1), 0 ≤ q k - q (k + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkr : k < R
    · simp only [q, show k ≤ R by omega, show k + 1 ≤ R by omega, ↓reduceIte]
      have h := hdec (m + k) (by omega) (by omega)
      rw [show m + (k + 1) = m + k + 1 by omega]
      linarith
    · have hkeq : k = R := by omega
      subst hkeq
      simp only [q, le_refl, ↓reduceIte, show ¬ (R + 1 ≤ R) by omega, sub_zero]
      exact hnonneg (m + R) (by omega)
  let w : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * (q k - q (k + 1))
  have hw_nonneg : ∀ k ∈ range (R + 1), 0 ≤ w k := fun k hk =>
    mul_nonneg (by positivity) (ha_nonneg k hk)
  have hM_eq : ∑ j ∈ range (R + 1), q j = ∑ k ∈ range (R + 1), w k :=
    abel_sum_zero R q hq_end
  have hS_eq : ∑ j ∈ range (R + 1), (j : ℝ) * q j =
      (1 / 2 : ℝ) * ∑ k ∈ range (R + 1), (k : ℝ) * w k := by
    rw [abel_sum_one R q hq_end, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w]; push_cast; ring
  have hQ_eq : 3 * ∑ j ∈ range (R + 1), (j : ℝ) ^ 2 * q j =
      (∑ k ∈ range (R + 1), (k : ℝ) ^ 2 * w k) + ∑ j ∈ range (R + 1), (j : ℝ) * q j := by
    rw [abel_sum_two R q hq_end, abel_sum_one R q hq_end, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w]; push_cast; ring
  have hM_le1 : ∑ k ∈ range (R + 1), w k ≤ 1 := by
    rw [← hM_eq, ← hsum1]
    have hsplit : ∑ i ∈ range (n + 1), p i =
        (∑ i ∈ range m, p i) + ∑ j ∈ range (R + 1), p (m + j) := by
      have h := Finset.sum_range_add p m (R + 1)
      rwa [show m + (R + 1) = n + 1 by omega] at h
    rw [hsplit]
    have hq_sum : ∑ j ∈ range (R + 1), q j = ∑ j ∈ range (R + 1), p (m + j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [q, show j ≤ R by rw [Finset.mem_range] at hj; omega]
    rw [hq_sum]
    have hleft : 0 ≤ ∑ i ∈ range m, p i :=
      Finset.sum_nonneg fun i hi => hnonneg i (by rw [Finset.mem_range] at hi; omega)
    linarith
  have hcs : (∑ k ∈ range (R + 1), (k : ℝ) * w k) ^ 2 ≤
      (∑ k ∈ range (R + 1), w k) * (∑ k ∈ range (R + 1), (k : ℝ) ^ 2 * w k) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range (R + 1))
      (fun k => Real.sqrt (w k)) (fun k => (k : ℝ) * Real.sqrt (w k))
    have hlhs : ∑ k ∈ range (R + 1), Real.sqrt (w k) * ((k : ℝ) * Real.sqrt (w k)) =
        ∑ k ∈ range (R + 1), (k : ℝ) * w k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k := Real.mul_self_sqrt (hw_nonneg k hk)
      nlinarith
    have hrhs1 : ∑ k ∈ range (R + 1), Real.sqrt (w k) ^ 2 = ∑ k ∈ range (R + 1), w k := by
      refine Finset.sum_congr rfl fun k hk => Real.sq_sqrt (hw_nonneg k hk)
    have hrhs2 : ∑ k ∈ range (R + 1), ((k : ℝ) * Real.sqrt (w k)) ^ 2 =
        ∑ k ∈ range (R + 1), (k : ℝ) ^ 2 * w k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nonneg k hk)]
    rwa [hlhs, hrhs1, hrhs2] at h
  have hkw2_nonneg : 0 ≤ ∑ k ∈ range (R + 1), (k : ℝ) ^ 2 * w k :=
    Finset.sum_nonneg fun k hk => mul_nonneg (sq_nonneg _) (hw_nonneg k hk)
  set S_plus := ∑ j ∈ range (R + 1), (j : ℝ) * q j
  set Q_plus := ∑ j ∈ range (R + 1), (j : ℝ) ^ 2 * q j
  have hS_bound : 4 * S_plus ^ 2 + S_plus ≤ 3 * Q_plus := by
    have h4 : 4 * S_plus ^ 2 ≤ ∑ k ∈ range (R + 1), (k : ℝ) ^ 2 * w k := by
      have h1 : 4 * S_plus ^ 2 = (∑ k ∈ range (R + 1), (k : ℝ) * w k) ^ 2 := by
        rw [hS_eq]; ring
      nlinarith
    linarith [hQ_eq]
  have hD_le_S : mean p n - (m : ℝ) ≤ S_plus := by
    have hmean_sub : mean p n - (m : ℝ) = ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) := by
      unfold mean
      have hsub : ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) =
          (∑ i ∈ range (n + 1), p i * (i : ℝ)) - (∑ i ∈ range (n + 1), p i) * (m : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hsum1, one_mul]
    rw [hmean_sub]
    have hsplit : ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) =
        (∑ i ∈ range m, p i * ((i : ℝ) - m)) +
          ∑ j ∈ range (R + 1), p (m + j) * (((m + j : ℕ) : ℝ) - m) := by
      have h := Finset.sum_range_add (fun i => p i * ((i : ℝ) - m)) m (R + 1)
      rwa [show m + (R + 1) = n + 1 by omega] at h
    rw [hsplit]
    have hleft_le : ∑ i ∈ range m, p i * ((i : ℝ) - m) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hpi : 0 ≤ p i := hnonneg i (by omega)
      have hdiff : (i : ℝ) - (m : ℝ) ≤ 0 := by
        have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hpi hdiff
    have hright_eq : ∑ j ∈ range (R + 1), p (m + j) * (((m + j : ℕ) : ℝ) - m) = S_plus := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjR : j ≤ R := by rw [Finset.mem_range] at hj; omega
      simp only [q, hjR, ↓reduceIte]
      push_cast; ring
    linarith
  have hQ_le_E : Q_plus ≤ ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) ^ 2 := by
    have hsplit : ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) ^ 2 =
        (∑ i ∈ range m, p i * ((i : ℝ) - m) ^ 2) +
          ∑ j ∈ range (R + 1), p (m + j) * (((m + j : ℕ) : ℝ) - m) ^ 2 := by
      have h := Finset.sum_range_add (fun i => p i * ((i : ℝ) - m) ^ 2) m (R + 1)
      rwa [show m + (R + 1) = n + 1 by omega] at h
    rw [hsplit]
    have hleft_ge : 0 ≤ ∑ i ∈ range m, p i * ((i : ℝ) - m) ^ 2 :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (hnonneg i (by rw [Finset.mem_range] at hi; omega)) (sq_nonneg _)
    have hright_eq : ∑ j ∈ range (R + 1), p (m + j) * (((m + j : ℕ) : ℝ) - m) ^ 2 = Q_plus := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjR : j ≤ R := by rw [Finset.mem_range] at hj; omega
      simp only [q, hjR, ↓reduceIte]
      push_cast; ring
    linarith
  have hvar_shift : variance p n + (mean p n - m) ^ 2 =
      ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) ^ 2 := by
    unfold variance
    have hexp : ∑ i ∈ range (n + 1), p i * ((i : ℝ) - m) ^ 2 =
        (∑ i ∈ range (n + 1), p i * ((i : ℝ) - mean p n) ^ 2) +
        2 * (mean p n - m) * (∑ i ∈ range (n + 1), p i * ((i : ℝ) - mean p n)) +
        (mean p n - m) ^ 2 * (∑ i ∈ range (n + 1), p i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcent : ∑ i ∈ range (n + 1), p i * ((i : ℝ) - mean p n) = 0 := by
      have hsub : ∑ i ∈ range (n + 1), p i * ((i : ℝ) - mean p n) =
          (∑ i ∈ range (n + 1), p i * (i : ℝ)) - (∑ i ∈ range (n + 1), p i) * mean p n := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hsum1, one_mul]
      unfold mean
      ring
    rw [hexp, hcent, hsum1]
    ring
  have hD_nonneg : 0 ≤ mean p n - (m : ℝ) := sub_nonneg.mpr hge
  nlinarith

private lemma unimodal_variance_bound (P : ℤ[X]) (hP : P ≠ 0) (m : ℕ) (hm : m ≤ P.natDegree)
    (hinc : ∀ i < m, coeffLaw P i ≤ coeffLaw P (i + 1))
    (hdec : ∀ i, m ≤ i → i < P.natDegree → coeffLaw P (i + 1) ≤ coeffLaw P i) :
    let D := |mean (coeffLaw P) P.natDegree - m|
    D * (D + 1) ≤ 3 * variance (coeffLaw P) P.natDegree := by
  set n := P.natDegree
  set p := coeffLaw P
  have hZ_pos : 0 < ∑ i ∈ range (n + 1), |(P.coeff i : ℝ)| := by
    have hlead : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hmem : n ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hle : |(P.coeff n : ℝ)| ≤ ∑ i ∈ range (n + 1), |(P.coeff i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(P.coeff i : ℝ)|) (fun i _ => abs_nonneg _) hmem
    have hpos : 0 < |(P.coeff n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hlead)
    linarith
  have hnonneg : ∀ i ≤ n, 0 ≤ p i := fun i _ => div_nonneg (abs_nonneg _) hZ_pos.le
  have hsum1 : ∑ i ∈ range (n + 1), p i = 1 := by
    simp only [p, coeffLaw, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  dsimp only
  by_cases hge : (m : ℝ) ≤ mean p n
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact unimodal_right_bound p n m hm hnonneg hsum1 hdec hge
  · push Not at hge
    rw [abs_of_neg (sub_neg.mpr hge)]
    let p' : ℕ → ℝ := fun i => p (n - i)
    set m' := n - m
    have hnonneg' : ∀ i ≤ n, 0 ≤ p' i := fun i hi => hnonneg (n - i) (by omega)
    have hsum1' : ∑ i ∈ range (n + 1), p' i = 1 := by
      have hbij : ∑ i ∈ range (n + 1), p' i = ∑ i ∈ range (n + 1), p i := by
        refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      rw [hbij, hsum1]
    have hdec' : ∀ i, m' ≤ i → i < n → p' (i + 1) ≤ p' i := by
      intro i him hin
      simp only [p']
      have h := hinc (n - (i + 1)) (by omega)
      rwa [show n - (i + 1) + 1 = n - i by omega] at h
    have hmean' : mean p' n = (n : ℝ) - mean p n := by
      unfold mean
      have hbij : ∑ j ∈ range (n + 1), p' j * (j : ℝ) =
          ∑ k ∈ range (n + 1), p k * ((n : ℝ) - (k : ℝ)) := by
        refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          simp only [p']
          have hjle : j ≤ n := by omega
          rw [Nat.cast_sub hjle]
          ring
      rw [hbij]
      have hsub : ∑ k ∈ range (n + 1), p k * ((n : ℝ) - (k : ℝ)) =
          (∑ k ∈ range (n + 1), p k) * (n : ℝ) - ∑ k ∈ range (n + 1), p k * (k : ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub, hsum1, one_mul]
    have hvar' : variance p' n = variance p n := by
      unfold variance
      rw [hmean']
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [p']
        have hjle : j ≤ n := by omega
        rw [Nat.cast_sub hjle]
        ring
    have hm'_cast : (m' : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm
    have hdiff' : mean p' n - (m' : ℝ) = -(mean p n - (m : ℝ)) := by
      rw [hmean', hm'_cast]; ring
    have hge' : (m' : ℝ) ≤ mean p' n := by linarith
    have hres := unimodal_right_bound p' n m' (by omega) hnonneg' hsum1' hdec' hge'
    rwa [hdiff', hvar'] at hres

end OMA.P_mo_441982

theorem OMA.solution : type_of% @OMA.S_mo_441982.main :=
  ⟨OMA.P_mo_441982.coeff_eq,
   OMA.P_mo_441982.coeff_lt_coeff_zero,
   OMA.P_mo_441982.arrangementMean_eq,
   OMA.P_mo_441982.tendsto_arrangementMean_atTop,
   OMA.P_mo_441982.tendsto_arrangementMean_ratio,
   OMA.P_mo_441982.unimodal_variance_bound⟩
